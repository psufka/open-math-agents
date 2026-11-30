import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

import Mathlib.Tactic.Eval

namespace FourthRep
open Finset
theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
    (left : ∀ a ∈ A, w a ≤ cap) (right : ∀ t ∈ T \ A, cap ≤ w t)
    (card : A.card ≤ T.card) : (∑ a ∈ A, w a) ≤ ∑ t ∈ T, w t := by
  have ac := card_sdiff_add_card_inter A T
  have tc := card_sdiff_add_card_inter T A
  rw [inter_comm T A] at tc
  have diff : (A\T).card ≤ (T\A).card := by omega
  have l : (∑ a ∈ A\T, w a) ≤ (A\T).card * cap := by
    calc
      _ ≤ ∑ _a ∈ A\T, cap := sum_le_sum (fun a ha => left a (mem_sdiff.mp ha).1)
      _ = _ := by simp
  have r : (T\A).card * cap ≤ ∑ t ∈ T\A, w t := by
    calc
      _ = ∑ _t ∈ T\A, cap := by simp
      _ ≤ _ := sum_le_sum right
  have a := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=T))
  have t := sum_sdiff (f:=w) (inter_subset_left (s₁:=T) (s₂:=A))
  rw [sdiff_inter_self_left] at a t
  rw [inter_comm T A] at t
  have dc := Nat.mul_le_mul_right cap diff
  omega

end FourthRep

namespace SparseExchangePoints

open Finset

/-- Search only subsets with the requested cardinality and cost within the remaining cap. -/
def scan (hit : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, _, acc => k == 0 && hit acc
  | x::xs, k, cap, acc =>
      if k = 0 then hit acc
      else if cap < k*x then false
      else scan hit xs k cap acc || scan hit xs (k-1) (cap-x) (acc+x)

/-- Every actual subset is detected. The order assumption justifies the cheap product bound. -/
theorem detects (hit : ℕ → Bool) (xs : List ℕ) (s : Finset ℕ) (k cap acc : ℕ)
    (ordered : xs.Pairwise (· ≤ ·)) (contained : s ⊆ xs.toFinset) (card : s.card = k)
    (fits : (∑ i ∈ s, i) ≤ cap) (found : hit (acc + (∑ i ∈ s, i)) = true) :
    scan hit xs k cap acc = true := by
  induction xs generalizing s k cap acc with
  | nil =>
      have empty : s = ∅ := Finset.subset_empty.mp (by simpa using contained)
      subst s
      simp only [Finset.card_empty] at card
      subst k
      simpa [scan] using found
  | cons x xs ih =>
      by_cases zero : k = 0
      · have empty : s = ∅ := Finset.card_eq_zero.mp (card.trans zero)
        subst s
        subst k
        simpa [scan] using found
      have ord := List.pairwise_cons.mp ordered
      have minEvery (t : ℕ) (ht : t ∈ s) : x ≤ t := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp (contained ht)) with same | tail
        · omega
        · exact ord.1 t tail
      have lb : k*x ≤ ∑ t ∈ s, t := by
        calc
          k*x = ∑ _t ∈ s, x := by simp [card, Nat.mul_comm]
          _ ≤ _ := sum_le_sum minEvery
      have enough : ¬cap < k*x := by omega
      rw [scan,if_neg zero,if_neg enough,Bool.or_eq_true]
      by_cases picked : x ∈ s
      · right
        let t := s.erase x
        have tSub : t ⊆ xs.toFinset := by
          intro v hv
          have er := mem_erase.mp hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained er.2)) with eq | tail
          · exact False.elim (er.1 eq)
          · exact List.mem_toFinset.mpr tail
        have tCard : t.card = k-1 := by
          simp [t,card_erase_of_mem picked,card]
        have tSum : (∑ i ∈ t, i) + x = ∑ i ∈ s, i := sum_erase_add s (fun v => v) picked
        have tFit : (∑ i ∈ t, i) ≤ cap-x := by omega
        have tFound : hit (acc+x + (∑ i ∈ t, i))=true := by
          rw [show acc+x + (∑ i ∈ t, i) = acc + (∑ i ∈ s, i) by omega]
          exact found
        exact ih t (k-1) (cap-x) (acc+x) ord.2 tSub tCard tFit tFound
      · left
        have tail : s ⊆ xs.toFinset := by
          intro v hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained hv)) with eq | inside
          · exact False.elim (picked (eq ▸ hv))
          · exact List.mem_toFinset.mpr inside
        exact ih s k cap acc ord.2 tail card fits found

def rejectedDemand (pts : List ℕ) (base small : ℕ) (hit : ℕ → Bool) (u : ℕ) : Bool :=
  pts.any (fun q => decide (base+u+small ≤ q) && !(hit (q-base-u)))

private theorem excludes (base cap jA jB smallA smallB : ℕ)
    (down up qs : List ℕ) (hit : ℕ → Bool)
    (downSorted : down.Pairwise (· ≤ ·)) (upSorted : up.Pairwise (· ≤ ·))
    (upper : ∀ q ∈ qs, q ≤ base+cap)
    (floorA : ∀ a ⊆ down.toFinset, a.card=jA → smallA ≤ ∑ i ∈ a,i)
    (floorB : ∀ b ⊆ up.toFinset, b.card=jB → smallB ≤ ∑ i ∈ b,i)
    (high : scan (rejectedDemand qs base smallA hit) up jB (cap-smallA) 0 = false)
    (low : scan hit down jA (cap-smallB) 0 = false)
    (a b : Finset ℕ) (ha : a ⊆ down.toFinset) (hb : b ⊆ up.toFinset)
    (ca : a.card=jA) (cb : b.card=jB) {q : ℕ} (hq : q∈qs) :
    q ≠ base + (∑ i ∈ a,i) + (∑ i ∈ b,i) := by
  intro equality
  let ca' := ∑ i ∈ a,i
  let cb' := ∑ i ∈ b,i
  have ma : smallA ≤ ca' := floorA a ha ca
  have mb : smallB ≤ cb' := floorB b hb cb
  have qmax := upper q hq
  have eql : q = base+ca'+cb' := equality
  have hbfit : cb' ≤ cap-smallA := by omega
  have hafit : ca' ≤ cap-smallB := by omega
  have valid : hit (q-base-cb')=true := by
    cases bit : hit (q-base-cb') with
    | true => rfl
    | false =>
        have bad : rejectedDemand qs base smallA hit cb'=true := by
          apply List.any_eq_true.mpr
          exact ⟨q,hq,by simp [bit,show base+cb'+smallA≤q by omega]⟩
        have yes := detects (rejectedDemand qs base smallA hit) up b jB (cap-smallA) 0
          upSorted hb cb hbfit (by simpa only [Nat.zero_add] using bad)
        rw [high] at yes
        contradiction
  have hitA : hit ca'=true := by
    rw [show ca'=q-base-cb' by omega]
    exact valid
  have yes := detects hit down a jA (cap-smallB) 0
    downSorted ha ca hafit (by simpa only [Nat.zero_add] using hitA)
  rw [low] at yes
  contradiction

private theorem scan_reassemble (hit : Nat → Bool) (x : Nat) (xs : List Nat) (k cap acc : Nat)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl


private def downCost : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+80762030 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit1 (q : ℕ) : Bool := (if q < 52742711 then (if q < 28690318 then (if q < 14164213 then (if q < 5160946 then (if q < 4535096 then (q == 847905) else (q == 4535096)) else (if q < 8848137 then (q == 5160946) else (if q < 9851172 then (q == 8848137) else (q == 9851172)))) else (if q < 21295199 then (if q < 14916805 then (q == 14164213) else (if q < 19229846 then (q == 14916805) else (q == 19229846))) else (if q < 25608240 then (q == 21295199) else (if q < 25807321 then (q == 25608240) else (q == 25807321))))) else (if q < 40489780 then (if q < 33003359 then (if q < 30095136 then (q == 28690318) else (if q < 30120362 then (q == 30095136) else (q == 30120362))) else (if q < 34408177 then (q == 33003359) else (if q < 36763509 then (q == 34408177) else (q == 36763509)))) else (if q < 48429670 then (if q < 41076550 then (q == 40489780) else (if q < 44802821 then (q == 41076550) else (q == 44802821))) else (if q < 50513479 then (q == 48429670) else (if q < 51525867 then (q == 50513479) else (q == 51525867)))))) else (if q < 68091841 then (if q < 59796288 then (if q < 54826520 then (if q < 53492858 then (q == 52742711) else (q == 53492858)) else (if q < 55838908 then (q == 54826520) else (if q < 57805899 then (q == 55838908) else (q == 57805899)))) else (if q < 64526335 then (if q < 63778800 then (q == 59796288) else (if q < 64109329 then (q == 63778800) else (q == 64109329))) else (if q < 65974252 then (q == 64526335) else (if q < 68031581 then (q == 65974252) else (q == 68031581))))) else (if q < 72344622 then (if q < 70287293 then (if q < 68687690 then (q == 68091841) else (if q < 68839376 then (q == 68687690) else (q == 68839376))) else (if q < 70570039 then (q == 70287293) else (if q < 72327873 then (q == 70570039) else (q == 72327873)))) else (if q < 74883080 then (if q < 73000731 then (q == 72344622) else (if q < 73966808 then (q == 73000731) else (q == 73966808))) else (if q < 76640914 then (q == 74883080) else (if q < 78279849 then (q == 76640914) else (q == 78279849)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up1 : scan (rejectedDemand queries 140121294 0 hit1) (upCost.drop 0) 1 80762030 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down1 : scan hit1 (downCost.drop 0) 1 78279849 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 80762030 1 1 0 2482181 downCost upCost queries hit1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181] : List ℕ).toFinset upCost.toFinset 1 2482181 2482181
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up1
  · simpa only [List.drop_zero] using down1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit2 (q : ℕ) : Bool := (if q < 30015043 then (if q < 15141040 then (if q < 7139005 then (if q < 3689476 then (if q < 2089873 then (if q < 1086838 then (if q < 804300 then (if q < 685118 then (q == 670999) else (q == 685118)) else (if q < 884199 then (q == 804300) else (if q < 1039830 then (q == 884199) else (q == 1039830)))) else (if q < 1494024 then (if q < 1433764 then (q == 1086838) else (q == 1433764)) else (if q < 2052915 then (q == 1494024) else (if q < 2075817 then (q == 2052915) else (q == 2075817))))) else (if q < 2652109 then (if q < 2241559 then (if q < 2101043 then (q == 2089873) else (q == 2101043)) else (if q < 2246616 then (q == 2241559) else (if q < 2577145 then (q == 2246616) else (q == 2577145)))) else (if q < 2851190 then (if q < 2678765 then (q == 2652109) else (if q < 2754808 then (q == 2678765) else (q == 2754808))) else (if q < 2969187 then (q == 2851190) else (if q < 2994151 then (q == 2969187) else (q == 2994151)))))) else (if q < 5172014 then (if q < 4442068 then (if q < 3972222 then (if q < 3767196 then (q == 3689476) else (q == 3767196)) else (if q < 4159626 then (q == 3972222) else (if q < 4184852 then (q == 4159626) else (q == 4184852)))) else (if q < 4727021 then (if q < 4642498 then (q == 4442068) else (q == 4642498)) else (if q < 4984040 then (q == 4727021) else (if q < 5117341 then (q == 4984040) else (q == 5117341))))) else (if q < 6365956 then (if q < 5730056 then (if q < 5197240 then (q == 5172014) else (q == 5197240)) else (if q < 5734187 then (q == 5730056) else (if q < 5746805 then (q == 5734187) else (q == 5746805)))) else (if q < 6499397 then (if q < 6388858 then (q == 6365956) else (if q < 6402914 then (q == 6388858) else (q == 6402914))) else (if q < 6559657 then (q == 6499397) else (if q < 7067849 then (q == 6559657) else (q == 7067849))))))) else (if q < 10827999 then (if q < 8755109 then (if q < 8080237 then (if q < 7164231 then (if q < 7155506 then (q == 7139005) else (q == 7155506)) else (if q < 7307192 then (q == 7164231) else (if q < 7368991 then (q == 7307192) else (q == 7368991)))) else (if q < 8472667 then (if q < 8285263 then (q == 8080237) else (q == 8285263)) else (if q < 8625010 then (q == 8472667) else (if q < 8744190 then (q == 8625010) else (q == 8744190))))) else (if q < 9485055 then (if q < 9037855 then (if q < 8955539 then (q == 8755109) else (q == 8955539)) else (if q < 9154620 then (q == 9037855) else (if q < 9372545 then (q == 9154620) else (q == 9372545)))) else (if q < 10795689 then (if q < 10043097 then (q == 9485055) else (if q < 10047228 then (q == 10043097) else (q == 10047228))) else (if q < 10812438 then (q == 10795689) else (if q < 10820462 then (q == 10812438) else (q == 10820462)))))) else (if q < 13137132 then (if q < 12037617 then (if q < 11468547 then (if q < 11452046 then (q == 10827999) else (q == 11452046)) else (if q < 11682032 then (q == 11468547) else (if q < 11840387 then (q == 11682032) else (q == 11840387)))) else (if q < 12877791 then (if q < 12434624 then (q == 12037617) else (if q < 12470461 then (q == 12434624) else (q == 12470461))) else (if q < 12938051 then (q == 12877791) else (if q < 13057231 then (q == 12938051) else (q == 13057231))))) else (if q < 13685586 then (if q < 13442435 then (if q < 13350896 then (q == 13137132) else (q == 13350896)) else (if q < 13467661 then (q == 13442435) else (if q < 13533900 then (q == 13467661) else (q == 13533900)))) else (if q < 14554270 then (if q < 13807378 then (q == 13685586) else (if q < 13884667 then (q == 13807378) else (q == 13884667))) else (if q < 15108730 then (q == 14554270) else (if q < 15133503 then (q == 15108730) else (q == 15133503)))))))) else (if q < 22485523 then (if q < 18197708 then (if q < 17174083 then (if q < 16153428 then (if q < 15416249 then (if q < 15332584 then (q == 15141040) else (q == 15332584)) else (if q < 15566658 then (q == 15416249) else (if q < 16020129 then (q == 15566658) else (q == 16020129)))) else (if q < 16747665 then (if q < 16350658 then (q == 16153428) else (q == 16350658)) else (if q < 16767664 then (q == 16747665) else (if q < 16783502 then (q == 16767664) else (q == 16783502))))) else (if q < 17533649 then (if q < 17389913 then (if q < 17190832 then (q == 17174083) else (q == 17190832)) else (if q < 17424947 then (q == 17389913) else (if q < 17450173 then (q == 17424947) else (q == 17450173)))) else (if q < 18046022 then (if q < 17755476 then (q == 17533649) else (if q < 17846941 then (q == 17755476) else (q == 17846941))) else (if q < 18120419 then (q == 18046022) else (if q < 18172482 then (q == 18120419) else (q == 18172482)))))) else (if q < 20333170 then (if q < 19645625 then (if q < 18813018 then (if q < 18215581 then (q == 18197708) else (q == 18215581)) else (if q < 18867311 then (q == 18813018) else (if q < 19620399 then (q == 18867311) else (q == 19620399)))) else (if q < 19928371 then (if q < 19729290 then (q == 19645625) else (if q < 19879699 then (q == 19729290) else (q == 19879699))) else (if q < 20110808 then (q == 19928371) else (if q < 20272910 then (q == 20110808) else (q == 20272910))))) else (if q < 21686205 then (if q < 21080705 then (if q < 20929019 then (q == 20333170) else (q == 20929019)) else (if q < 21487124 then (q == 21080705) else (if q < 21677728 then (q == 21487124) else (q == 21677728)))) else (if q < 21846690 then (if q < 21702954 then (q == 21686205) else (if q < 21737988 then (q == 21702954) else (q == 21737988))) else (if q < 22333837 then (q == 21846690) else (if q < 22359063 then (q == 22333837) else (q == 22359063))))))) else (if q < 25999246 then (if q < 24216186 then (if q < 23325140 then (if q < 22528622 then (if q < 22494160 then (q == 22485523) else (q == 22494160)) else (if q < 22811368 then (q == 22528622) else (if q < 23126059 then (q == 22811368) else (q == 23126059)))) else (if q < 23837079 then (if q < 23506548 then (q == 23325140) else (q == 23506548)) else (if q < 23933440 then (q == 23837079) else (if q < 24093320 then (q == 23933440) else (q == 24093320))))) else (if q < 24840855 then (if q < 24423849 then (if q < 24241412 then (q == 24216186) else (q == 24241412)) else (if q < 24569202 then (q == 24423849) else (if q < 24585951 then (q == 24569202) else (q == 24585951)))) else (if q < 25590357 then (if q < 25242060 then (q == 24840855) else (if q < 25473539 then (q == 25242060) else (q == 25473539))) else (if q < 25974020 then (q == 25590357) else (if q < 25990769 then (q == 25974020) else (q == 25990769)))))) else (if q < 28150120 then (if q < 27124409 then (if q < 26288772 then (if q < 26208137 then (q == 25999246) else (q == 26208137)) else (if q < 26646878 then (q == 26288772) else (if q < 26807201 then (q == 26646878) else (q == 26807201)))) else (if q < 27638181 then (if q < 27557348 then (q == 27124409) else (if q < 27612955 then (q == 27557348) else (q == 27612955))) else (if q < 27819589 then (q == 27638181) else (if q < 27819591 then (q == 27819589) else (q == 27819591))))) else (if q < 28569736 then (if q < 28406361 then (if q < 28346101 then (q == 28150120) else (q == 28346101)) else (if q < 28529227 then (q == 28406361) else (if q < 28567126 then (q == 28529227) else (q == 28567126)))) else (if q < 29153896 then (if q < 28882243 then (q == 28569736) else (if q < 29002210 then (q == 28882243) else (q == 29002210))) else (if q < 29786580 then (q == 29153896) else (if q < 29903398 then (q == 29786580) else (q == 29903398))))))))) else (if q < 48621595 then (if q < 40668371 then (if q < 35197600 then (if q < 32642393 then (if q < 31776969 then (if q < 30521178 then (if q < 30287061 then (q == 30015043) else (q == 30287061)) else (if q < 30601813 then (q == 30521178) else (if q < 30884559 then (q == 30601813) else (q == 30884559)))) else (if q < 31925996 then (if q < 31870389 then (q == 31776969) else (q == 31870389)) else (if q < 32072372 then (q == 31925996) else (if q < 32132632 then (q == 32072372) else (q == 32132632))))) else (if q < 33315251 then (if q < 32728481 then (if q < 32659142 then (q == 32642393) else (q == 32659142)) else (if q < 32880167 then (q == 32728481) else (if q < 32882777 then (q == 32880167) else (q == 32882777)))) else (if q < 34328084 then (if q < 33860778 then (q == 33315251) else (if q < 34281328 then (q == 33860778) else (q == 34281328))) else (if q < 34610830 then (q == 34328084) else (if q < 34873166 then (q == 34610830) else (q == 34873166)))))) else (if q < 38007599 then (if q < 36507016 then (if q < 36090010 then (if q < 35759481 then (q == 35197600) else (q == 35759481)) else (if q < 36368664 then (q == 36090010) else (if q < 36385413 then (q == 36368664) else (q == 36385413)))) else (if q < 37041522 then (if q < 36840157 then (q == 36507016) else (if q < 36955434 then (q == 36840157) else (q == 36955434))) else (if q < 37843290 then (q == 37041522) else (if q < 37954933 then (q == 37843290) else (q == 37954933))))) else (if q < 38923871 then (if q < 38590825 then (if q < 38173819 then (q == 38007599) else (q == 38173819)) else (if q < 38594369 then (q == 38590825) else (if q < 38855678 then (q == 38594369) else (q == 38855678)))) else (if q < 40012262 then (if q < 39186207 then (q == 38923871) else (if q < 39603213 then (q == 39186207) else (q == 39603213))) else (if q < 40038742 then (q == 40012262) else (if q < 40072522 then (q == 40038742) else (q == 40072522))))))) else (if q < 44351783 then (if q < 42320640 then (if q < 41153198 then (if q < 40820057 then (if q < 40681705 then (q == 40668371) else (q == 40681705)) else (if q < 40822669 then (q == 40820057) else (if q < 41051130 then (q == 40822669) else (q == 41051130)))) else (if q < 42096071 then (if q < 41570204 then (q == 41153198) else (q == 41570204)) else (if q < 42156331 then (q == 42096071) else (if q < 42267974 then (q == 42156331) else (q == 42267974))))) else (if q < 43108459 then (if q < 42752180 then (if q < 42550720 then (q == 42320640) else (q == 42550720)) else (if q < 42903866 then (q == 42752180) else (if q < 43018121 then (q == 42903866) else (q == 43018121)))) else (if q < 43916254 then (if q < 43168719 then (q == 43108459) else (if q < 43764568 then (q == 43168719) else (q == 43764568))) else (if q < 44308554 then (q == 43916254) else (if q < 44325303 then (q == 44308554) else (q == 44325303)))))) else (if q < 46409112 then (if q < 45364171 then (if q < 44981412 then (if q < 44634529 then (q == 44351783) else (q == 44634529)) else (if q < 45075450 then (q == 44981412) else (if q < 45135710 then (q == 45075450) else (q == 45135710)))) else (if q < 45883245 then (if q < 45646917 then (q == 45364171) else (if q < 45731559 then (q == 45646917) else (q == 45731559))) else (if q < 45947489 then (q == 45883245) else (if q < 46392363 then (q == 45947489) else (q == 46392363))))) else (if q < 47404751 then (if q < 47065221 then (if q < 46863761 then (q == 46409112) else (q == 46863761)) else (if q < 47126099 then (q == 47065221) else (if q < 47331162 then (q == 47126099) else (q == 47331162)))) else (if q < 47873634 then (if q < 47421500 then (q == 47404751) else (if q < 47613908 then (q == 47421500) else (q == 47613908))) else (if q < 48031298 then (q == 47873634) else (if q < 48077609 then (q == 48031298) else (q == 48077609)))))))) else (if q < 59674433 then (if q < 53634592 then (if q < 51010677 then (if q < 49388491 then (if q < 49043686 then (if q < 48947570 then (q == 48621595) else (q == 48947570)) else (if q < 49321551 then (q == 49043686) else (if q < 49371742 then (q == 49321551) else (q == 49371742)))) else (if q < 50044600 then (if q < 49959958 then (q == 49388491) else (q == 49959958)) else (if q < 50260530 then (q == 50044600) else (if q < 50705404 then (q == 50260530) else (q == 50705404))))) else (if q < 51926949 then (if q < 51439140 then (if q < 51378880 then (q == 51010677) else (q == 51378880)) else (if q < 51717792 then (q == 51439140) else (if q < 51856146 then (q == 51717792) else (q == 51856146)))) else (if q < 52344339 then (if q < 52034989 then (q == 51926949) else (if q < 52186675 then (q == 52034989) else (q == 52186675))) else (if q < 53304063 then (q == 52344339) else (if q < 53356727 then (q == 53304063) else (q == 53356727)))))) else (if q < 56348030 then (if q < 55361392 then (if q < 53917338 then (if q < 53684783 then (q == 53634592) else (q == 53684783)) else (if q < 54051598 then (q == 53917338) else (if q < 55323718 then (q == 54051598) else (q == 55323718)))) else (if q < 56017501 then (if q < 55675172 then (q == 55361392) else (if q < 55691921 then (q == 55675172) else (q == 55691921))) else (if q < 56108927 then (q == 56017501) else (if q < 56169187 then (q == 56108927) else (q == 56169187))))) else (if q < 57899850 then (if q < 57314107 then (if q < 56765036 then (q == 56348030) else (q == 56765036)) else (if q < 57556844 then (q == 57314107) else (if q < 57617104 then (q == 57556844) else (q == 57617104)))) else (if q < 58364639 then (if q < 58212953 then (q == 57899850) else (if q < 58230379 then (q == 58212953) else (q == 58230379))) else (if q < 58647385 then (q == 58364639) else (if q < 59657684 then (q == 58647385) else (q == 59657684))))))) else (if q < 64408343 then (if q < 61853136 then (if q < 60405219 then (if q < 60095302 then (if q < 59988213 then (q == 59674433) else (q == 59988213)) else (if q < 60270282 then (q == 60095302) else (if q < 60330542 then (q == 60270282) else (q == 60330542)))) else (if q < 61078077 then (if q < 60421968 then (q == 60405219) else (q == 60421968)) else (if q < 61296619 then (q == 61078077) else (if q < 61627148 then (q == 61296619) else (q == 61627148))))) else (if q < 62525994 then (if q < 62044154 then (if q < 61869885 then (q == 61853136) else (q == 61869885)) else (if q < 62152631 then (q == 62044154) else (if q < 62212891 then (q == 62152631) else (q == 62212891)))) else (if q < 63492071 then (if q < 62808740 then (q == 62525994) else (if q < 62960426 then (q == 62808740) else (q == 62960426))) else (if q < 63910465 then (q == 63492071) else (if q < 63970725 then (q == 63910465) else (q == 63970725)))))) else (if q < 67121781 then (if q < 65609660 then (if q < 64583323 then (if q < 64566574 then (q == 64408343) else (q == 64566574)) else (if q < 64718260 then (q == 64583323) else (if q < 65549400 then (q == 64718260) else (q == 65549400)))) else (if q < 66357195 then (if q < 66166177 then (q == 65609660) else (if q < 66205509 then (q == 66166177) else (q == 66205509))) else (if q < 66448923 then (q == 66357195) else (if q < 66465672 then (q == 66448923) else (q == 66465672))))) else (if q < 69845692 then (if q < 68087858 then (if q < 67805112 then (q == 67121781) else (q == 67805112)) else (if q < 68223506 then (q == 68087858) else (if q < 68879615 then (q == 68223506) else (q == 68879615)))) else (if q < 70761964 then (if q < 69862441 then (q == 69845692) else (if q < 70518550 then (q == 69862441) else (q == 70518550))) else (if q < 72400899 then (q == 70761964) else (if q < 74158733 then (q == 72400899) else (q == 74158733))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up2 : scan (rejectedDemand queries 140121294 460808 hit2) (upCost.drop 0) 2 80301222 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk0 : scan hit2 (downCost.drop 16) 2 74158733 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk1 : scan hit2 (downCost.drop 16) 1 63044188 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk2 : scan hit2 (downCost.drop 15) 2 74158733 0 = false := by
  change scan hit2 (11114545 :: downCost.drop 16) 2 74158733 0 = false
  exact scan_reassemble hit2 11114545 (downCost.drop 16) 2 74158733 0
    (by decide) (by decide) down2Chunk0 down2Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk3 : scan hit2 (downCost.drop 15) 1 63343707 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk4 : scan hit2 (downCost.drop 14) 2 74158733 0 = false := by
  change scan hit2 (10815026 :: downCost.drop 15) 2 74158733 0 = false
  exact scan_reassemble hit2 10815026 (downCost.drop 15) 2 74158733 0
    (by decide) (by decide) down2Chunk2 down2Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk5 : scan hit2 (downCost.drop 14) 1 63835160 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk6 : scan hit2 (downCost.drop 13) 2 74158733 0 = false := by
  change scan hit2 (10323573 :: downCost.drop 14) 2 74158733 0 = false
  exact scan_reassemble hit2 10323573 (downCost.drop 14) 2 74158733 0
    (by decide) (by decide) down2Chunk4 down2Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk7 : scan hit2 (downCost.drop 13) 1 64380496 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk8 : scan hit2 (downCost.drop 12) 2 74158733 0 = false := by
  change scan hit2 (9778237 :: downCost.drop 13) 2 74158733 0 = false
  exact scan_reassemble hit2 9778237 (downCost.drop 13) 2 74158733 0
    (by decide) (by decide) down2Chunk6 down2Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk9 : scan hit2 (downCost.drop 12) 1 64574902 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk10 : scan hit2 (downCost.drop 11) 2 74158733 0 = false := by
  change scan hit2 (9583831 :: downCost.drop 12) 2 74158733 0 = false
  exact scan_reassemble hit2 9583831 (downCost.drop 12) 2 74158733 0
    (by decide) (by decide) down2Chunk8 down2Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk11 : scan hit2 (downCost.drop 11) 1 65648153 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk12 : scan hit2 (downCost.drop 10) 2 74158733 0 = false := by
  change scan hit2 (8510580 :: downCost.drop 11) 2 74158733 0 = false
  exact scan_reassemble hit2 8510580 (downCost.drop 11) 2 74158733 0
    (by decide) (by decide) down2Chunk10 down2Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk13 : scan hit2 (downCost.drop 10) 1 65884089 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk14 : scan hit2 (downCost.drop 9) 2 74158733 0 = false := by
  change scan hit2 (8274644 :: downCost.drop 10) 2 74158733 0 = false
  exact scan_reassemble hit2 8274644 (downCost.drop 10) 2 74158733 0
    (by decide) (by decide) down2Chunk12 down2Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk15 : scan hit2 (downCost.drop 9) 1 66378466 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk16 : scan hit2 (downCost.drop 8) 2 74158733 0 = false := by
  change scan hit2 (7780267 :: downCost.drop 9) 2 74158733 0 = false
  exact scan_reassemble hit2 7780267 (downCost.drop 9) 2 74158733 0
    (by decide) (by decide) down2Chunk14 down2Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk17 : scan hit2 (downCost.drop 8) 1 66637219 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk18 : scan hit2 (downCost.drop 7) 2 74158733 0 = false := by
  change scan hit2 (7521514 :: downCost.drop 8) 2 74158733 0 = false
  exact scan_reassemble hit2 7521514 (downCost.drop 8) 2 74158733 0
    (by decide) (by decide) down2Chunk16 down2Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk19 : scan hit2 (downCost.drop 7) 1 68361720 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk20 : scan hit2 (downCost.drop 6) 2 74158733 0 = false := by
  change scan hit2 (5797013 :: downCost.drop 7) 2 74158733 0 = false
  exact scan_reassemble hit2 5797013 (downCost.drop 7) 2 74158733 0
    (by decide) (by decide) down2Chunk18 down2Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk21 : scan hit2 (downCost.drop 6) 1 70406945 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk22 : scan hit2 (downCost.drop 5) 2 74158733 0 = false := by
  change scan hit2 (3751788 :: downCost.drop 6) 2 74158733 0 = false
  exact scan_reassemble hit2 3751788 (downCost.drop 6) 2 74158733 0
    (by decide) (by decide) down2Chunk20 down2Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk23 : scan hit2 (downCost.drop 5) 1 71166380 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk24 : scan hit2 (downCost.drop 4) 2 74158733 0 = false := by
  change scan hit2 (2992353 :: downCost.drop 5) 2 74158733 0 = false
  exact scan_reassemble hit2 2992353 (downCost.drop 5) 2 74158733 0
    (by decide) (by decide) down2Chunk22 down2Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk25 : scan hit2 (downCost.drop 4) 1 71561466 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk26 : scan hit2 (downCost.drop 3) 2 74158733 0 = false := by
  change scan hit2 (2597267 :: downCost.drop 4) 2 74158733 0 = false
  exact scan_reassemble hit2 2597267 (downCost.drop 4) 2 74158733 0
    (by decide) (by decide) down2Chunk24 down2Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk27 : scan hit2 (downCost.drop 3) 1 72383287 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk28 : scan hit2 (downCost.drop 2) 2 74158733 0 = false := by
  change scan hit2 (1775446 :: downCost.drop 3) 2 74158733 0 = false
  exact scan_reassemble hit2 1775446 (downCost.drop 3) 2 74158733 0
    (by decide) (by decide) down2Chunk26 down2Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk29 : scan hit2 (downCost.drop 2) 1 73697925 460808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk30 : scan hit2 (downCost.drop 1) 2 74158733 0 = false := by
  change scan hit2 (460808 :: downCost.drop 2) 2 74158733 0 = false
  exact scan_reassemble hit2 460808 (downCost.drop 2) 2 74158733 0
    (by decide) (by decide) down2Chunk28 down2Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk31 : scan hit2 (downCost.drop 1) 1 74158733 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2 : scan hit2 (downCost.drop 0) 2 74158733 0 = false := by
  change scan hit2 (0 :: downCost.drop 1) 2 74158733 0 = false
  exact scan_reassemble hit2 0 (downCost.drop 1) 2 74158733 0
    (by decide) (by decide) down2Chunk30 down2Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 80762030 2 2 460808 6603297 downCost upCost queries hit2 downOrder upOrder qBound
  · exact floor ([0,460808] : List ℕ).toFinset downCost.toFinset 2 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116] : List ℕ).toFinset upCost.toFinset 2 4121116 6603297
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up2
  · simpa only [List.drop_zero] using down2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have ranks : y.card=1 ∨ y.card=2 := by omega
  rcases ranks with rank1 | rank2
  · exact row1 x y hx hy (by omega) rank1 hq
  · exact row2 x y hx hy (by omega) rank2 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := SparseExchangePoints.answer
