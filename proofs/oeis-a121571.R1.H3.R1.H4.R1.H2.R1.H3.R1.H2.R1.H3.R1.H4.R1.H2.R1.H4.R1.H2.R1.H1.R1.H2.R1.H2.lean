import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib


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



private def downCost : List ℕ := [3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 144889093+75994231 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 21923434 then (if q < 18868994 then (if q < 17970148 then (if q < 17585907 then (if q < 17350667 then (if q < 17236412 then (if q < 17144986 then (q == 17084726) else (q == 17144986)) else (if q < 17256629 then (q == 17236412) else (q == 17256629))) else (if q < 17501265 then (if q < 17410927 then (q == 17350667) else (q == 17410927)) else (if q < 17518967 then (q == 17501265) else (if q < 17535716 then (q == 17518967) else (q == 17535716))))) else (if q < 17814368 then (if q < 17670653 then (if q < 17610393 then (q == 17585907) else (q == 17610393)) else (if q < 17779130 then (q == 17670653) else (q == 17779130))) else (if q < 17892521 then (if q < 17818462 then (q == 17814368) else (q == 17818462)) else (if q < 17952722 then (q == 17892521) else (if q < 17953399 then (q == 17952722) else (q == 17953399)))))) else (if q < 18283251 then (if q < 18157374 then (if q < 18023525 then (if q < 18006776 then (q == 17970148) else (q == 18006776)) else (if q < 18097114 then (q == 18023525) else (q == 18097114))) else (if q < 18196136 then (if q < 18158462 then (q == 18157374) else (q == 18158462)) else (if q < 18248800 then (q == 18196136) else (if q < 18266502 then (q == 18248800) else (q == 18266502))))) else (if q < 18526665 then (if q < 18374979 then (if q < 18333442 then (q == 18283251) else (q == 18333442)) else (if q < 18435239 then (q == 18374979) else (q == 18435239))) else (if q < 18626257 then (if q < 18565997 then (q == 18526665) else (q == 18565997)) else (if q < 18684329 then (q == 18626257) else (if q < 18852245 then (q == 18684329) else (q == 18852245))))))) else (if q < 20165600 then (if q < 19696717 then (if q < 19340438 then (if q < 19182774 then (if q < 18904909 then (q == 18868994) else (q == 18904909)) else (if q < 19313958 then (q == 19182774) else (q == 19313958))) else (if q < 19418065 then (if q < 19401316 then (q == 19340438) else (q == 19401316)) else (if q < 19468256 then (q == 19418065) else (if q < 19576296 then (q == 19468256) else (q == 19576296))))) else (if q < 20013914 then (if q < 19781359 then (if q < 19727982 then (q == 19696717) else (q == 19727982)) else (if q < 19835071 then (q == 19781359) else (q == 19835071))) else (if q < 20074174 then (if q < 20064105 then (q == 20013914) else (q == 20064105)) else (if q < 20124365 then (q == 20074174) else (if q < 20148851 then (q == 20124365) else (q == 20148851)))))) else (if q < 20871900 then (if q < 20384091 then (if q < 20323831 then (if q < 20215791 then (q == 20165600) else (q == 20215791)) else (if q < 20352826 then (q == 20323831) else (q == 20352826))) else (if q < 20492568 then (if q < 20491180 then (q == 20384091) else (q == 20491180)) else (if q < 20626828 then (q == 20492568) else (if q < 20821709 then (q == 20626828) else (q == 20821709))))) else (if q < 21458645 then (if q < 21175899 then (if q < 20909574 then (q == 20871900) else (q == 20909574)) else (if q < 21240103 then (q == 21175899) else (if q < 21397767 then (q == 21240103) else (q == 21397767)))) else (if q < 21663708 then (if q < 21592905 then (q == 21458645) else (q == 21592905)) else (if q < 21771748 then (q == 21663708) else (if q < 21832008 then (q == 21771748) else (q == 21832008)))))))) else (if q < 26084789 then (if q < 23654097 then (if q < 22410155 then (if q < 22249014 then (if q < 22131503 then (if q < 22114754 then (q == 21923434) else (q == 22114754)) else (if q < 22206180 then (q == 22131503) else (q == 22206180))) else (if q < 22266440 then (if q < 22265763 then (q == 22249014) else (q == 22265763)) else (if q < 22319817 then (q == 22266440) else (if q < 22357491 then (q == 22319817) else (q == 22357491))))) else (if q < 22688020 then (if q < 22548509 then (if q < 22509177 then (q == 22410155) else (q == 22509177)) else (if q < 22579543 then (q == 22548509) else (q == 22579543))) else (if q < 22879038 then (if q < 22862289 then (q == 22688020) else (q == 22862289)) else (if q < 23105026 then (q == 22879038) else (if q < 23165286 then (q == 23105026) else (q == 23165286)))))) else (if q < 24377146 then (if q < 24131363 then (if q < 23889337 then (if q < 23714357 then (q == 23654097) else (q == 23714357)) else (if q < 23996426 then (q == 23889337) else (q == 23996426))) else (if q < 24306343 then (if q < 24148112 then (q == 24131363) else (q == 24148112)) else (if q < 24310206 then (q == 24306343) else (if q < 24326955 then (q == 24310206) else (q == 24326955))))) else (if q < 24804221 then (if q < 24636872 then (if q < 24461892 then (q == 24377146) else (q == 24461892)) else (if q < 24743961 then (q == 24636872) else (q == 24743961))) else (if q < 25754260 then (if q < 25222615 then (q == 24804221) else (q == 25222615)) else (if q < 25771686 then (q == 25754260) else (if q < 25905946 then (q == 25771686) else (q == 25905946))))))) else (if q < 28619384 then (if q < 26861550 then (if q < 26501795 then (if q < 26367535 then (if q < 26188692 then (q == 26084789) else (q == 26188692)) else (if q < 26427795 then (q == 26367535) else (q == 26427795))) else (if q < 26562055 then (if q < 26519221 then (q == 26501795) else (q == 26519221)) else (if q < 26670532 then (q == 26562055) else (if q < 26844801 then (q == 26670532) else (q == 26844801))))) else (if q < 27967138 then (if q < 27418067 then (if q < 27175330 then (q == 26861550) else (q == 27175330)) else (if q < 27636609 then (q == 27418067) else (q == 27636609))) else (if q < 28309467 then (if q < 28292718 then (q == 27967138) else (q == 28292718)) else (if q < 28384144 then (q == 28309467) else (if q < 28444404 then (q == 28384144) else (q == 28444404)))))) else (if q < 31097582 then (if q < 30067301 then (if q < 29040253 then (if q < 28623247 then (q == 28619384) else (q == 28623247)) else (if q < 29057002 then (q == 29040253) else (q == 29057002))) else (if q < 30501733 then (if q < 30350047 then (q == 30067301) else (q == 30350047)) else (if q < 30680576 then (q == 30501733) else (if q < 30814836 then (q == 30680576) else (q == 30814836))))) else (if q < 32697185 then (if q < 31949650 then (if q < 31157842 then (q == 31097582) else (q == 31157842)) else (if q < 32545499 then (q == 31949650) else (if q < 32605759 then (q == 32545499) else (q == 32605759)))) else (if q < 34663088 then (if q < 33353294 then (q == 32697185) else (q == 33353294)) else (if q < 35410623 then (q == 34663088) else (if q < 36858540 then (q == 35410623) else (q == 36858540)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 144889093 17070315 hit6) (upCost.drop 0) 6 58923916 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 8) 3 36858540 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 8) 2 27080303 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 7) 3 36858540 0 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 3 36858540 0 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 3 36858540 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 7) 2 27274709 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 6) 3 36858540 0 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 3 36858540 0 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 3 36858540 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 11) 2 28347960 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 11) 1 17233415 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 10) 2 28347960 8510580 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 28347960 8510580 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 28347960 8510580
    (by decide) (by decide) down6Chunk5 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 10) 1 17532934 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 9) 2 28347960 8510580 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 28347960 8510580 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 28347960 8510580
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 9) 1 18024387 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 8) 2 28347960 8510580 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 28347960 8510580 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 28347960 8510580
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 8) 1 18569723 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 7) 2 28347960 8510580 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 28347960 8510580 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 28347960 8510580
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 7) 1 18764129 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 6) 2 28347960 8510580 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 28347960 8510580 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 28347960 8510580
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 5) 3 36858540 0 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 3 36858540 0 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 3 36858540 0
    (by decide) (by decide) down6Chunk4 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 11) 2 28583896 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 11) 1 17469351 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 10) 2 28583896 8274644 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 28583896 8274644 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 28583896 8274644
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 10) 1 17768870 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 9) 2 28583896 8274644 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 28583896 8274644 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 28583896 8274644
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 9) 1 18260323 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 8) 2 28583896 8274644 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 28583896 8274644 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 28583896 8274644
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 8) 1 18805659 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 7) 2 28583896 8274644 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 28583896 8274644 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 28583896 8274644
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 7) 1 19000065 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 6) 2 28583896 8274644 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 28583896 8274644 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 28583896 8274644
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 6) 1 20073316 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 5) 2 28583896 8274644 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 28583896 8274644 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 28583896 8274644
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 4) 3 36858540 0 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 3 36858540 0 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 3 36858540 0
    (by decide) (by decide) down6Chunk16 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 11) 2 29078273 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 11) 1 17963728 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 10) 2 29078273 7780267 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 29078273 7780267 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 29078273 7780267
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 10) 1 18263247 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 9) 2 29078273 7780267 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 29078273 7780267 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 29078273 7780267
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 9) 1 18754700 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 8) 2 29078273 7780267 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 29078273 7780267 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 29078273 7780267
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 8) 1 19300036 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 7) 2 29078273 7780267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 29078273 7780267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 29078273 7780267
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 7) 1 19494442 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 6) 2 29078273 7780267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 29078273 7780267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 29078273 7780267
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 6) 1 20567693 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 5) 2 29078273 7780267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 29078273 7780267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 29078273 7780267
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 5) 1 20803629 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 4) 2 29078273 7780267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 29078273 7780267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 29078273 7780267
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 3) 3 36858540 0 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 3 36858540 0 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 3 36858540 0
    (by decide) (by decide) down6Chunk30 down6Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 11) 2 29337026 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 11) 1 18222481 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 10) 2 29337026 7521514 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 29337026 7521514
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 10) 1 18522000 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 9) 2 29337026 7521514 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 29337026 7521514
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 9) 1 19013453 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 8) 2 29337026 7521514 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 29337026 7521514
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 8) 1 19558789 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 7) 2 29337026 7521514 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 29337026 7521514
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 7) 1 19753195 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 6) 2 29337026 7521514 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 29337026 7521514
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 6) 1 20826446 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 5) 2 29337026 7521514 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 29337026 7521514
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 5) 1 21062382 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 4) 2 29337026 7521514 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 29337026 7521514
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 4) 1 21556759 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 3) 2 29337026 7521514 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 29337026 7521514 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 29337026 7521514
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 2) 3 36858540 0 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 3 36858540 0 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 3 36858540 0
    (by decide) (by decide) down6Chunk46 down6Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 11) 2 31061527 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 11) 1 19946982 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 10) 2 31061527 5797013 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 31061527 5797013
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 10) 1 20246501 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 9) 2 31061527 5797013 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 31061527 5797013
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 9) 1 20737954 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 8) 2 31061527 5797013 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 31061527 5797013
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 8) 1 21283290 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 7) 2 31061527 5797013 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 31061527 5797013
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 7) 1 21477696 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 6) 2 31061527 5797013 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 31061527 5797013
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 6) 1 22550947 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 5) 2 31061527 5797013 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 31061527 5797013
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 5) 1 22786883 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 4) 2 31061527 5797013 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 31061527 5797013
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 4) 1 23281260 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 3) 2 31061527 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 31061527 5797013
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 3) 1 23540013 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 2) 2 31061527 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 2 31061527 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 2 31061527 5797013
    (by decide) (by decide) down6Chunk81 down6Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 1) 3 36858540 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 3 36858540 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 3 36858540 0
    (by decide) (by decide) down6Chunk64 down6Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 11) 2 33106752 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 11) 1 21992207 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 10) 2 33106752 3751788 = false := by
  change scan (hit6) (11114545 :: downCost.drop 11) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 11) 2 33106752 3751788
    (by decide) (by decide) down6Chunk85 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 10) 1 22291726 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 9) 2 33106752 3751788 = false := by
  change scan (hit6) (10815026 :: downCost.drop 10) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 10) 2 33106752 3751788
    (by decide) (by decide) down6Chunk87 down6Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 9) 1 22783179 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 8) 2 33106752 3751788 = false := by
  change scan (hit6) (10323573 :: downCost.drop 9) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 9) 2 33106752 3751788
    (by decide) (by decide) down6Chunk89 down6Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 8) 1 23328515 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 7) 2 33106752 3751788 = false := by
  change scan (hit6) (9778237 :: downCost.drop 8) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 8) 2 33106752 3751788
    (by decide) (by decide) down6Chunk91 down6Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 7) 1 23522921 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 6) 2 33106752 3751788 = false := by
  change scan (hit6) (9583831 :: downCost.drop 7) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 7) 2 33106752 3751788
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 6) 1 24596172 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 5) 2 33106752 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 6) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 6) 2 33106752 3751788
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 5) 1 24832108 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 4) 2 33106752 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 5) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 5) 2 33106752 3751788
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 4) 1 25326485 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 3) 2 33106752 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 4) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 4) 2 33106752 3751788
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 3) 1 25585238 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 2) 2 33106752 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 3) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 3) 2 33106752 3751788
    (by decide) (by decide) down6Chunk101 down6Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 2) 1 27309739 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 1) 2 33106752 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 2) 2 33106752 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 2) 2 33106752 3751788
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 36858540 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 1) 3 36858540 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 1) 3 36858540 0
    (by decide) (by decide) down6Chunk84 down6Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 144889093 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 144889093 75994231 3 6 17070315 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 3 7521514 17070315
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := SparseExchangePoints.answer
