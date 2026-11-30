import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143873082+77010242 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 29970386 then (if q < 20573232 then (if q < 16550945 then (if q < 14927371 then (if q < 14077270 then (if q < 13645730 then (if q < 13421161 then (if q < 13364603 then (if q < 13330823 then (q == 13327768) else (q == 13330823)) else (if q < 13386430 then (q == 13364603) else (if q < 13411656 then (q == 13386430) else (q == 13411656)))) else (if q < 13495321 then (if q < 13481421 then (q == 13421161) else (q == 13481421)) else (if q < 13593064 then (q == 13495321) else (if q < 13593066 then (q == 13593064) else (q == 13593066))))) else (if q < 13875810 then (if q < 13804824 then (if q < 13694402 then (q == 13645730) else (q == 13694402)) else (if q < 13830050 then (q == 13804824) else (if q < 13865084 then (q == 13830050) else (q == 13865084)))) else (if q < 13960452 then (if q < 13876839 then (q == 13875810) else (if q < 13923595 then (q == 13876839) else (q == 13923595))) else (if q < 13973786 then (q == 13960452) else (if q < 14038941 then (q == 13973786) else (q == 14038941)))))) else (if q < 14462582 then (if q < 14206341 then (if q < 14112138 then (if q < 14099201 then (q == 14077270) else (q == 14099201)) else (if q < 14119576 then (q == 14112138) else (if q < 14179836 then (q == 14119576) else (q == 14179836)))) else (if q < 14340601 then (if q < 14228956 then (q == 14206341) else (if q < 14302702 then (q == 14228956) else (q == 14302702))) else (if q < 14343211 then (q == 14340601) else (if q < 14460933 then (q == 14343211) else (q == 14460933))))) else (if q < 14638005 then (if q < 14486159 then (if q < 14477682 then (q == 14462582) else (q == 14477682)) else (if q < 14612619 then (q == 14486159) else (if q < 14621256 then (q == 14612619) else (q == 14621256)))) else (if q < 14775685 then (if q < 14655718 then (q == 14638005) else (if q < 14695050 then (q == 14655718) else (q == 14695050))) else (if q < 14793111 then (q == 14775685) else (if q < 14846736 then (q == 14793111) else (q == 14846736))))))) else (if q < 15964175 then (if q < 15468985 then (if q < 15294114 then (if q < 14955213 then (if q < 14938464 then (q == 14927371) else (q == 14938464)) else (if q < 15210117 then (q == 14955213) else (if q < 15253155 then (q == 15210117) else (q == 15253155)))) else (if q < 15443759 then (if q < 15354992 then (q == 15294114) else (if q < 15388152 then (q == 15354992) else (q == 15388152))) else (if q < 15448412 then (q == 15443759) else (if q < 15452236 then (q == 15448412) else (q == 15452236))))) else (if q < 15633644 then (if q < 15560055 then (if q < 15504019 then (q == 15468985) else (q == 15504019)) else (if q < 15611322 then (q == 15560055) else (if q < 15612721 then (q == 15611322) else (q == 15612721)))) else (if q < 15676873 then (if q < 15650393 then (q == 15633644) else (if q < 15650395 then (q == 15650393) else (q == 15650395))) else (if q < 15842801 then (q == 15676873) else (if q < 15959619 then (q == 15842801) else (q == 15959619)))))) else (if q < 16260191 then (if q < 16102527 then (if q < 16044261 then (if q < 15980924 then (q == 15964175) else (q == 15980924)) else (if q < 16060536 then (q == 16044261) else (if q < 16099868 then (q == 16060536) else (q == 16099868)))) else (if q < 16220416 then (if q < 16125094 then (q == 16102527) else (if q < 16195947 then (q == 16125094) else (q == 16195947))) else (if q < 16237165 then (q == 16220416) else (if q < 16251554 then (q == 16237165) else (q == 16251554))))) else (if q < 16360031 then (if q < 16306502 then (if q < 16294653 then (q == 16260191) else (q == 16294653)) else (if q < 16306504 then (q == 16306502) else (if q < 16343282 then (q == 16306504) else (q == 16343282)))) else (if q < 16400540 then (if q < 16368508 then (q == 16360031) else (if q < 16397930 then (q == 16368508) else (q == 16397930))) else (if q < 16458190 then (q == 16400540) else (if q < 16460800 then (q == 16458190) else (q == 16460800)))))))) else (if q < 18501956 then (if q < 17643864 then (if q < 17056649 then (if q < 16833014 then (if q < 16637033 then (if q < 16577399 then (q == 16550945) else (q == 16577399)) else (if q < 16658034 then (q == 16637033) else (if q < 16713047 then (q == 16658034) else (q == 16713047)))) else (if q < 16984700 then (if q < 16893274 then (q == 16833014) else (if q < 16967951 then (q == 16893274) else (q == 16967951))) else (if q < 17016140 then (q == 16984700) else (if q < 17054039 then (q == 17016140) else (q == 17054039))))) else (if q < 17438801 then (if q < 17208335 then (if q < 17176463 then (q == 17056649) else (q == 17176463)) else (if q < 17272579 then (q == 17208335) else (if q < 17369156 then (q == 17272579) else (q == 17369156)))) else (if q < 17603110 then (if q < 17550444 then (q == 17438801) else (if q < 17600635 then (q == 17550444) else (q == 17600635))) else (if q < 17617384 then (q == 17603110) else (if q < 17640809 then (q == 17617384) else (q == 17640809)))))) else (if q < 18186336 then (if q < 17859351 then (if q < 17717453 then (if q < 17699471 then (q == 17643864) else (q == 17699471)) else (if q < 17734202 then (q == 17717453) else (if q < 17845847 then (q == 17734202) else (q == 17845847)))) else (if q < 17982217 then (if q < 17906107 then (q == 17859351) else (if q < 17926610 then (q == 17906107) else (q == 17926610))) else (if q < 18007443 then (q == 17982217) else (if q < 18117865 then (q == 18007443) else (q == 18117865))))) else (if q < 18335233 then (if q < 18188853 then (if q < 18188851 then (q == 18186336) else (q == 18188851)) else (if q < 18189880 then (q == 18188853) else (if q < 18273493 then (q == 18189880) else (q == 18273493)))) else (if q < 18415868 then (if q < 18351982 then (q == 18335233) else (if q < 18390311 then (q == 18351982) else (q == 18390311))) else (if q < 18432617 then (q == 18415868) else (if q < 18451189 then (q == 18432617) else (q == 18451189))))))) else (if q < 19684444 then (if q < 19008091 then (if q < 18715363 then (if q < 18606886 then (if q < 18519382 then (q == 18501956) else (q == 18519382)) else (if q < 18653642 then (q == 18606886) else (if q < 18656252 then (q == 18653642) else (q == 18656252)))) else (if q < 18934297 then (if q < 18773974 then (q == 18715363) else (if q < 18775623 then (q == 18773974) else (q == 18775623))) else (if q < 18936388 then (q == 18934297) else (if q < 18938998 then (q == 18936388) else (q == 18938998))))) else (if q < 19356388 then (if q < 19198724 then (if q < 19088726 then (q == 19008091) else (q == 19088726)) else (if q < 19239570 then (q == 19198724) else (if q < 19251505 then (q == 19239570) else (q == 19251505)))) else (if q < 19607773 then (if q < 19371472 then (q == 19356388) else (if q < 19523158 then (q == 19371472) else (q == 19523158))) else (if q < 19634253 then (q == 19607773) else (if q < 19668033 then (q == 19634253) else (q == 19668033)))))) else (if q < 20263882 then (if q < 19946685 then (if q < 19740051 then (if q < 19701193 then (q == 19684444) else (q == 19701193)) else (if q < 19756800 then (q == 19740051) else (if q < 19765277 then (q == 19756800) else (q == 19765277)))) else (if q < 20054803 then (if q < 19946687 then (q == 19946685) else (if q < 19963436 then (q == 19946687) else (q == 19963436))) else (if q < 20085039 then (q == 20054803) else (if q < 20155842 then (q == 20085039) else (q == 20155842))))) else (if q < 20412909 then (if q < 20277216 then (if q < 20272660 then (q == 20263882) else (q == 20272660)) else (if q < 20357302 then (q == 20277216) else (if q < 20384305 then (q == 20357302) else (q == 20384305)))) else (if q < 20473197 then (if q < 20415568 then (q == 20412909) else (if q < 20418180 then (q == 20415568) else (q == 20418180))) else (if q < 20533457 then (q == 20473197) else (if q < 20559285 then (q == 20533457) else (q == 20559285))))))))) else (if q < 25007263 then (if q < 22703970 then (if q < 21751842 then (if q < 21129306 then (if q < 20696832 then (if q < 20646641 then (if q < 20619545 then (q == 20573232) else (q == 20619545)) else (if q < 20656323 then (q == 20646641) else (if q < 20694222 then (q == 20656323) else (q == 20694222)))) else (if q < 20713581 then (if q < 20710971 then (q == 20696832) else (q == 20710971)) else (if q < 20890440 then (q == 20713581) else (if q < 20971075 then (q == 20890440) else (q == 20971075))))) else (if q < 21367080 then (if q < 21165715 then (if q < 21146055 then (q == 21129306) else (q == 21146055)) else (if q < 21280992 then (q == 21165715) else (if q < 21323379 then (q == 21280992) else (q == 21323379)))) else (if q < 21585620 then (if q < 21369690 then (q == 21367080) else (if q < 21532956 then (q == 21369690) else (q == 21532956))) else (if q < 21585622 then (q == 21585620) else (if q < 21691582 then (q == 21585622) else (q == 21691582)))))) else (if q < 22239651 then (if q < 22112132 then (if q < 21913676 then (if q < 21863485 then (q == 21751842) else (q == 21863485)) else (if q < 21916151 then (q == 21913676) else (if q < 22030494 then (q == 21916151) else (q == 22030494)))) else (if q < 22158888 then (if q < 22142139 then (q == 22112132) else (if q < 22146231 then (q == 22142139) else (q == 22146231))) else (if q < 22168848 then (q == 22158888) else (if q < 22172392 then (q == 22168848) else (q == 22172392))))) else (if q < 22347691 then (if q < 22295258 then (if q < 22280491 then (q == 22239651) else (q == 22280491)) else (if q < 22333157 then (q == 22295258) else (if q < 22335767 then (q == 22333157) else (q == 22335767)))) else (if q < 22501894 then (if q < 22441634 then (q == 22347691) else (if q < 22499377 then (q == 22441634) else (q == 22499377))) else (if q < 22613632 then (q == 22501894) else (if q < 22648274 then (q == 22613632) else (q == 22648274))))))) else (if q < 23947294 then (if q < 23252039 then (if q < 22919927 then (if q < 22764230 then (if q < 22728909 then (q == 22703970) else (q == 22728909)) else (if q < 22768241 then (q == 22764230) else (if q < 22814997 then (q == 22768241) else (q == 22814997)))) else (if q < 23097743 then (if q < 23011655 then (q == 22919927) else (if q < 23028404 then (q == 23011655) else (q == 23028404))) else (if q < 23181236 then (q == 23097743) else (if q < 23249429 then (q == 23181236) else (q == 23249429))))) else (if q < 23616765 then (if q < 23511765 then (if q < 23360079 then (q == 23252039) else (q == 23360079)) else (if q < 23552611 then (q == 23511765) else (if q < 23590285 then (q == 23552611) else (q == 23590285)))) else (if q < 23781074 then (if q < 23669429 then (q == 23616765) else (if q < 23684513 then (q == 23669429) else (q == 23684513))) else (if q < 23904065 then (q == 23781074) else (if q < 23920814 then (q == 23904065) else (q == 23920814)))))) else (if q < 24576923 then (if q < 24246394 then (if q < 24053092 then (if q < 23997485 then (q == 23947294) else (q == 23997485)) else (if q < 24199468 then (q == 24053092) else (if q < 24230040 then (q == 24199468) else (q == 24230040)))) else (if q < 24364300 then (if q < 24259728 then (q == 24246394) else (if q < 24337820 then (q == 24259728) else (q == 24337820))) else (if q < 24367844 then (q == 24364300) else (if q < 24398080 then (q == 24367844) else (q == 24398080))))) else (if q < 24731221 then (if q < 24650590 then (if q < 24629153 then (q == 24576923) else (q == 24629153)) else (if q < 24670961 then (q == 24650590) else (if q < 24697346 then (q == 24670961) else (q == 24697346)))) else (if q < 24872326 then (if q < 24786238 then (q == 24731221) else (if q < 24855577 then (q == 24786238) else (q == 24855577))) else (if q < 24959682 then (q == 24872326) else (if q < 24993929 then (q == 24959682) else (q == 24993929)))))))) else (if q < 27343679 then (if q < 26441846 then (if q < 25785737 then (if q < 25376688 then (if q < 25148227 then (if q < 25009873 then (q == 25007263) else (q == 25009873)) else (if q < 25242428 then (q == 25148227) else (if q < 25327070 then (q == 25242428) else (q == 25327070)))) else (if q < 25543000 then (if q < 25442347 then (q == 25376688) else (if q < 25478756 then (q == 25442347) else (q == 25478756))) else (if q < 25636420 then (q == 25543000) else (if q < 25674094 then (q == 25636420) else (q == 25674094))))) else (if q < 26004623 then (if q < 25845997 then (if q < 25838403 then (q == 25785737) else (q == 25838403)) else (if q < 25898663 then (q == 25845997) else (if q < 25987874 then (q == 25898663) else (q == 25987874)))) else (if q < 26408424 then (if q < 26128743 then (q == 26004623) else (if q < 26330203 then (q == 26128743) else (q == 26330203))) else (if q < 26421629 then (q == 26408424) else (if q < 26425173 then (q == 26421629) else (q == 26425173)))))) else (if q < 26737926 then (if q < 26593532 then (if q < 26459272 then (if q < 26455180 then (q == 26441846) else (q == 26455180)) else (if q < 26481889 then (q == 26459272) else (if q < 26494512 then (q == 26481889) else (q == 26494512)))) else (if q < 26648808 then (if q < 26596144 then (q == 26593532) else (if q < 26646198 then (q == 26596144) else (q == 26646198))) else (if q < 26660732 then (q == 26648808) else (if q < 26686482 then (q == 26660732) else (q == 26686482))))) else (if q < 27017011 then (if q < 26876278 then (if q < 26754675 then (q == 26737926) else (q == 26754675)) else (if q < 26926673 then (q == 26876278) else (if q < 27000262 then (q == 26926673) else (q == 27000262)))) else (if q < 27209419 then (if q < 27077738 then (q == 27017011) else (if q < 27081282 then (q == 27077738) else (q == 27081282))) else (if q < 27324696 then (q == 27209419) else (if q < 27342591 then (q == 27324696) else (q == 27342591))))))) else (if q < 28639197 then (if q < 28094115 then (if q < 27673120 then (if q < 27434017 then (if q < 27410784 then (q == 27343679) else (q == 27410784)) else (if q < 27494277 then (q == 27434017) else (if q < 27626809 then (q == 27494277) else (q == 27626809)))) else (if q < 27903326 then (if q < 27869546 then (q == 27673120) else (if q < 27886577 then (q == 27869546) else (q == 27886577))) else (if q < 27929806 then (q == 27903326) else (if q < 28090126 then (q == 27929806) else (q == 28090126))))) else (if q < 28499175 then (if q < 28217106 then (if q < 28212552 then (q == 28094115) else (q == 28212552)) else (if q < 28324195 then (q == 28217106) else (if q < 28376861 then (q == 28324195) else (q == 28376861)))) else (if q < 28543081 then (if q < 28512509 then (q == 28499175) else (if q < 28525655 then (q == 28512509) else (q == 28525655))) else (if q < 28559435 then (q == 28543081) else (if q < 28634112 then (q == 28559435) else (q == 28634112)))))) else (if q < 29224940 then (if q < 28942194 then (if q < 28653473 then (if q < 28650861 then (q == 28639197) else (q == 28650861)) else (if q < 28677341 then (q == 28653473) else (if q < 28881934 then (q == 28677341) else (q == 28881934)))) else (if q < 28967253 then (if q < 28960087 then (q == 28942194) else (if q < 28963631 then (q == 28960087) else (q == 28963631))) else (if q < 28984002 then (q == 28967253) else (if q < 29168618 then (q == 28984002) else (q == 29168618))))) else (if q < 29525512 then (if q < 29309582 then (if q < 29306970 then (q == 29224940) else (q == 29306970)) else (if q < 29401008 then (q == 29309582) else (if q < 29461268 then (q == 29401008) else (q == 29461268)))) else (if q < 29640111 then (if q < 29538043 then (q == 29525512) else (if q < 29555469 then (q == 29538043) else (q == 29555469))) else (if q < 29689729 then (q == 29640111) else (if q < 29856041 then (q == 29689729) else (q == 29856041)))))))))) else (if q < 39865793 then (if q < 34434402 then (if q < 31939850 then (if q < 30848925 then (if q < 30381524 then (if q < 30098778 then (if q < 29987135 then (if q < 29972475 then (q == 29970386) else (q == 29972475)) else (if q < 30057117 then (q == 29987135) else (if q < 30082029 then (q == 30057117) else (q == 30082029)))) else (if q < 30151444 then (if q < 30134695 then (q == 30098778) else (q == 30134695)) else (if q < 30273047 then (q == 30151444) else (if q < 30300915 then (q == 30273047) else (q == 30300915))))) else (if q < 30643244 then (if q < 30441784 then (if q < 30408004 then (q == 30381524) else (q == 30408004)) else (if q < 30582984 then (q == 30441784) else (if q < 30606188 then (q == 30582984) else (q == 30606188)))) else (if q < 30734670 then (if q < 30717921 then (q == 30643244) else (if q < 30721465 then (q == 30717921) else (q == 30721465))) else (if q < 30754887 then (q == 30734670) else (if q < 30807553 then (q == 30754887) else (q == 30807553)))))) else (if q < 31451657 then (if q < 31050967 then (if q < 30982774 then (if q < 30909185 then (q == 30848925) else (q == 30909185)) else (if q < 30999523 then (q == 30982774) else (if q < 31037633 then (q == 30999523) else (q == 31037633)))) else (if q < 31313303 then (if q < 31189319 then (q == 31050967) else (if q < 31191931 then (q == 31189319) else (q == 31191931))) else (if q < 31390779 then (q == 31313303) else (if q < 31420392 then (q == 31390779) else (q == 31420392))))) else (if q < 31655632 then (if q < 31522460 then (if q < 31505034 then (q == 31451657) else (q == 31505034)) else (if q < 31595372 then (q == 31522460) else (if q < 31609321 then (q == 31595372) else (q == 31609321)))) else (if q < 31730309 then (if q < 31656720 then (q == 31655632) else (if q < 31720964 then (q == 31656720) else (q == 31720964))) else (if q < 31747058 then (q == 31730309) else (if q < 31939466 then (q == 31747058) else (q == 31939466))))))) else (if q < 33194975 then (if q < 32689902 then (if q < 32356856 then (if q < 32165838 then (if q < 32139358 then (q == 31939850) else (q == 32139358)) else (if q < 32182587 then (q == 32165838) else (if q < 32199618 then (q == 32182587) else (q == 32199618)))) else (if q < 32525593 then (if q < 32403167 then (q == 32356856) else (if q < 32465333 then (q == 32403167) else (q == 32465333))) else (if q < 32621709 then (q == 32525593) else (if q < 32637236 then (q == 32621709) else (q == 32637236))))) else (if q < 32947153 then (if q < 32812216 then (if q < 32795467 then (q == 32689902) else (q == 32795467)) else (if q < 32838696 then (q == 32812216) else (if q < 32899574 then (q == 32838696) else (q == 32899574)))) else (if q < 32966514 then (if q < 32949765 then (q == 32947153) else (if q < 32952238 then (q == 32949765) else (q == 32952238))) else (if q < 33121442 then (q == 32966514) else (if q < 33178226 then (q == 33121442) else (q == 33178226)))))) else (if q < 33714049 then (if q < 33477721 then (if q < 33280294 then (if q < 33273128 then (q == 33194975) else (q == 33273128)) else (if q < 33369244 then (q == 33280294) else (if q < 33387383 then (q == 33369244) else (q == 33387383)))) else (if q < 33622623 then (if q < 33537981 then (q == 33477721) else (if q < 33562363 then (q == 33537981) else (q == 33562363))) else (if q < 33647109 then (q == 33622623) else (if q < 33697300 then (q == 33647109) else (q == 33697300))))) else (if q < 34133830 then (if q < 33804773 then (if q < 33778293 then (q == 33714049) else (q == 33778293)) else (if q < 33838553 then (q == 33804773) else (if q < 33851084 then (q == 33838553) else (q == 33851084)))) else (if q < 34285516 then (if q < 34223167 then (q == 34133830) else (if q < 34283427 then (q == 34223167) else (q == 34283427))) else (if q < 34370158 then (q == 34285516) else (if q < 34395070 then (q == 34370158) else (q == 34395070)))))))) else (if q < 36934750 then (if q < 35704438 then (if q < 34956903 then (if q < 34694565 then (if q < 34586088 then (if q < 34447736 then (q == 34434402) else (q == 34447736)) else (if q < 34588700 then (q == 34586088) else (if q < 34677816 then (q == 34588700) else (q == 34677816)))) else (if q < 34879276 then (if q < 34721045 then (q == 34694565) else (if q < 34817161 then (q == 34721045) else (q == 34817161))) else (if q < 34896025 then (q == 34879276) else (if q < 34919229 then (q == 34896025) else (q == 34919229))))) else (if q < 35295815 then (if q < 35145217 then (if q < 35030962 then (q == 34956903) else (q == 35030962)) else (if q < 35161966 then (q == 35145217) else (if q < 35235555 then (q == 35161966) else (q == 35235555)))) else (if q < 35444712 then (if q < 35336235 then (q == 35295815) else (if q < 35350674 then (q == 35336235) else (q == 35350674))) else (if q < 35504972 then (q == 35444712) else (if q < 35613012 then (q == 35504972) else (q == 35613012)))))) else (if q < 36252507 then (if q < 35891664 then (if q < 35764698 then (if q < 35733433 then (q == 35704438) else (q == 35733433)) else (if q < 35818075 then (q == 35764698) else (if q < 35862102 then (q == 35818075) else (q == 35862102)))) else (if q < 36034005 then (if q < 35908413 then (q == 35891664) else (if q < 35922362 then (q == 35908413) else (q == 35922362))) else (if q < 36043350 then (q == 36034005) else (if q < 36100821 then (q == 36043350) else (q == 36100821))))) else (if q < 36518211 then (if q < 36360547 then (if q < 36316751 then (q == 36252507) else (q == 36316751)) else (if q < 36452399 then (q == 36360547) else (if q < 36478879 then (q == 36452399) else (q == 36478879)))) else (if q < 36778374 then (if q < 36669897 then (q == 36518211) else (if q < 36761625 then (q == 36669897) else (q == 36761625))) else (if q < 36784152 then (q == 36778374) else (if q < 36874490 then (q == 36784152) else (q == 36874490))))))) else (if q < 38117814 then (if q < 37682285 then (if q < 37262806 then (if q < 37152355 then (if q < 37108508 then (q == 36934750) else (q == 37108508)) else (if q < 37202546 then (q == 37152355) else (if q < 37212615 then (q == 37202546) else (q == 37212615)))) else (if q < 37495361 then (if q < 37434483 then (q == 37262806) else (if q < 37491267 then (q == 37434483) else (q == 37491267))) else (if q < 37530599 then (q == 37495361) else (if q < 37629621 then (q == 37530599) else (q == 37629621))))) else (if q < 37858655 then (if q < 37774013 then (if q < 37700424 then (q == 37682285) else (q == 37700424)) else (if q < 37790762 then (q == 37774013) else (if q < 37808464 then (q == 37790762) else (q == 37808464)))) else (if q < 38010341 then (if q < 37875404 then (q == 37858655) else (if q < 37960150 then (q == 37875404) else (q == 37960150))) else (if q < 38074585 then (q == 38010341) else (if q < 38091334 then (q == 38074585) else (q == 38091334)))))) else (if q < 39253195 then (if q < 38747443 then (if q < 38400560 then (if q < 38242896 then (q == 38117814) else (q == 38242896)) else (if q < 38446871 then (q == 38400560) else (if q < 38536208 then (q == 38446871) else (q == 38536208)))) else (if q < 38990857 then (if q < 38841481 then (q == 38747443) else (if q < 38901741 then (q == 38841481) else (q == 38901741))) else (if q < 39130202 then (q == 38990857) else (if q < 39192317 then (q == 39130202) else (q == 39192317))))) else (if q < 39548596 then (if q < 39412948 then (if q < 39269944 then (q == 39253195) else (q == 39269944)) else (if q < 39458258 then (q == 39412948) else (if q < 39497590 then (q == 39458258) else (q == 39497590)))) else (if q < 39690813 then (if q < 39649276 then (q == 39548596) else (if q < 39686950 then (q == 39649276) else (q == 39686950))) else (if q < 39741004 then (q == 39690813) else (if q < 39757753 then (q == 39741004) else (q == 39757753))))))))) else (if q < 47819017 then (if q < 43673325 then (if q < 41515587 then (if q < 40673588 then (if q < 40175143 then (if q < 40000730 then (if q < 39926053 then (q == 39865793) else (q == 39926053)) else (if q < 40017479 then (q == 40000730) else (if q < 40158394 then (q == 40017479) else (q == 40158394)))) else (if q < 40343059 then (if q < 40204705 then (q == 40175143) else (q == 40204705)) else (if q < 40413862 then (q == 40343059) else (if q < 40629792 then (q == 40413862) else (q == 40629792))))) else (if q < 41134867 then (if q < 40892130 then (if q < 40831252 then (q == 40673588) else (q == 40831252)) else (if q < 41074666 then (q == 40892130) else (if q < 41097193 then (q == 41074666) else (q == 41097193)))) else (if q < 41379939 then (if q < 41170782 then (q == 41134867) else (if q < 41187531 then (q == 41170782) else (q == 41187531))) else (if q < 41448647 then (q == 41379939) else (if q < 41465396 then (q == 41448647) else (q == 41465396)))))) else (if q < 42225408 then (if q < 41843640 then (if q < 41748142 then (if q < 41639665 then (q == 41515587) else (q == 41639665)) else (if q < 41790976 then (q == 41748142) else (if q < 41808402 then (q == 41790976) else (q == 41808402)))) else (if q < 42087054 then (if q < 41882402 then (q == 41843640) else (if q < 41942662 then (q == 41882402) else (q == 41942662))) else (if q < 42121505 then (q == 42087054) else (if q < 42171696 then (q == 42121505) else (q == 42171696))))) else (if q < 42713601 then (if q < 42404251 then (if q < 42387626 then (q == 42225408) else (q == 42387626)) else (if q < 42538511 then (q == 42404251) else (if q < 42555937 then (q == 42538511) else (q == 42555937)))) else (if q < 43154522 then (if q < 43087582 then (q == 42713601) else (if q < 43137773 then (q == 43087582) else (q == 43137773))) else (if q < 43505976 then (q == 43154522) else (if q < 43566236 then (q == 43505976) else (q == 43566236))))))) else (if q < 45730654 then (if q < 44420860 then (if q < 43999991 then (if q < 43810631 then (if q < 43725989 then (q == 43673325) else (q == 43725989)) else (if q < 43848305 then (q == 43810631) else (if q < 43983242 then (q == 43848305) else (q == 43983242)))) else (if q < 44162085 then (if q < 44003854 then (q == 43999991) else (if q < 44054045 then (q == 44003854) else (q == 44054045))) else (if q < 44178834 then (q == 44162085) else (if q < 44313771 then (q == 44178834) else (q == 44313771))))) else (if q < 45205171 then (if q < 44595840 then (if q < 44471435 then (q == 44420860) else (q == 44471435)) else (if q < 44656100 then (q == 44595840) else (if q < 45144911 then (q == 44656100) else (q == 45144911)))) else (if q < 45483823 then (if q < 45431159 then (q == 45205171) else (if q < 45447908 then (q == 45431159) else (q == 45447908))) else (if q < 45622177 then (q == 45483823) else (if q < 45692980 then (q == 45622177) else (q == 45692980)))))) else (if q < 46478189 then (if q < 46044434 then (if q < 45801020 then (if q < 45761688 then (q == 45730654) else (q == 45761688)) else (if q < 45952706 then (q == 45801020) else (if q < 46043757 then (q == 45952706) else (q == 46043757)))) else (if q < 46178694 then (if q < 46061183 then (q == 46044434) else (if q < 46104017 then (q == 46061183) else (q == 46104017))) else (if q < 46195443 then (q == 46178694) else (if q < 46386763 then (q == 46195443) else (q == 46386763))))) else (if q < 47134298 then (if q < 46717292 then (if q < 46538449 then (q == 46478189) else (q == 46538449)) else (if q < 46851552 then (q == 46717292) else (if q < 47070094 then (q == 46851552) else (q == 47070094)))) else (if q < 47488488 then (if q < 47400623 then (q == 47134298) else (if q < 47450814 then (q == 47400623) else (q == 47450814))) else (if q < 47683369 then (q == 47488488) else (if q < 47817629 then (q == 47683369) else (q == 47817629)))))))) else (if q < 52457638 then (if q < 50114061 then (if q < 48908881 then (if q < 48236023 then (if q < 47986366 then (if q < 47926106 then (q == 47819017) else (q == 47926106)) else (if q < 48144597 then (q == 47986366) else (if q < 48161346 then (q == 48144597) else (q == 48161346)))) else (if q < 48582215 then (if q < 48296283 then (q == 48236023) else (if q < 48475126 then (q == 48296283) else (q == 48475126))) else (if q < 48733901 then (q == 48582215) else (if q < 48892132 then (q == 48733901) else (q == 48892132))))) else (if q < 49744200 then (if q < 49441203 then (if q < 49127423 then (q == 48908881) else (q == 49127423)) else (if q < 49457952 then (q == 49441203) else (if q < 49683940 then (q == 49457952) else (q == 49683940)))) else (if q < 49935218 then (if q < 49783532 then (q == 49744200) else (if q < 49874958 then (q == 49783532) else (q == 49874958))) else (if q < 50026946 then (q == 49935218) else (if q < 50043695 then (q == 50026946) else (q == 50043695)))))) else (if q < 51383135 then (if q < 50531067 then (if q < 50356798 then (if q < 50340049 then (q == 50114061) else (q == 50340049)) else (if q < 50357475 then (q == 50356798) else (if q < 50491735 then (q == 50357475) else (q == 50491735)))) else (if q < 50774481 then (if q < 50639544 then (q == 50531067) else (if q < 50699804 then (q == 50639544) else (q == 50699804))) else (if q < 50791230 then (q == 50774481) else (if q < 51322875 then (q == 50791230) else (q == 51322875))))) else (if q < 51996410 then (if q < 51665881 then (if q < 51447339 then (q == 51383135) else (q == 51447339)) else (if q < 51801529 then (q == 51665881) else (if q < 51978984 then (q == 51801529) else (q == 51978984)))) else (if q < 52239147 then (if q < 52130670 then (q == 51996410) else (if q < 52222398 then (q == 52130670) else (q == 52222398))) else (if q < 52397378 then (q == 52239147) else (if q < 52413416 then (q == 52397378) else (q == 52413416))))))) else (if q < 55918662 then (if q < 54171250 then (if q < 53440464 then (if q < 52895256 then (if q < 52549064 then (q == 52457638) else (q == 52549064)) else (if q < 53205173 then (q == 52895256) else (if q < 53423715 then (q == 53205173) else (q == 53423715)))) else (if q < 53996981 then (if q < 53754244 then (q == 53440464) else (if q < 53861333 then (q == 53754244) else (q == 53861333))) else (if q < 54036313 then (q == 53996981) else (if q < 54096573 then (q == 54036313) else (q == 54096573))))) else (if q < 54844108 then (if q < 54279727 then (if q < 54187999 then (q == 54171250) else (q == 54187999)) else (if q < 54339987 then (q == 54279727) else (if q < 54653090 then (q == 54339987) else (q == 54653090)))) else (if q < 55087522 then (if q < 54935836 then (q == 54844108) else (if q < 54952585 then (q == 54935836) else (q == 54952585))) else (if q < 55619167 then (q == 55087522) else (if q < 55635916 then (q == 55619167) else (q == 55635916)))))) else (if q < 58349354 then (if q < 56710419 then (if q < 56292025 then (if q < 55978922 then (q == 55918662) else (q == 55978922)) else (if q < 56535439 then (q == 56292025) else (if q < 56574771 then (q == 56535439) else (q == 56574771)))) else (if q < 57736756 then (if q < 56726457 then (q == 56710419) else (if q < 57676496 then (q == 56726457) else (q == 57676496))) else (if q < 58174374 then (q == 57736756) else (if q < 58332605 then (q == 58174374) else (q == 58332605))))) else (if q < 60214954 then (if q < 58592768 then (if q < 58484291 then (q == 58349354) else (q == 58484291)) else (if q < 59248877 then (q == 58592768) else (if q < 59932208 then (q == 59248877) else (q == 59932208)))) else (if q < 61989537 then (if q < 60231703 then (q == 60214954) else (if q < 60887812 then (q == 60231703) else (q == 60887812))) else (if q < 62645646 then (q == 61989537) else (if q < 64527995 then (q == 62645646) else (q == 64527995)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 143873082 13318527 hit3) (upCost.drop 0) 3 63691715 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 10) 2 64527995 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 10) 1 53413450 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 9) 2 64527995 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 10) 2 64527995 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 10) 2 64527995 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 9) 1 53712969 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 8) 2 64527995 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 9) 2 64527995 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 9) 2 64527995 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 8) 1 54204422 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 7) 2 64527995 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 8) 2 64527995 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 8) 2 64527995 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 7) 1 54749758 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 6) 2 64527995 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 7) 2 64527995 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 7) 2 64527995 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 6) 1 54944164 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 5) 2 64527995 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 6) 2 64527995 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 6) 2 64527995 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 5) 1 56017415 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 4) 2 64527995 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 5) 2 64527995 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 5) 2 64527995 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 4) 1 56253351 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 3) 2 64527995 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 4) 2 64527995 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 4) 2 64527995 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 3) 1 56747728 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 2) 2 64527995 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 3) 2 64527995 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 3) 2 64527995 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 2) 1 57006481 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan hit3 (downCost.drop 1) 2 64527995 0 = false := by
  change scan hit3 (7521514 :: downCost.drop 2) 2 64527995 0 = false
  exact scan_reassemble hit3 7521514 (downCost.drop 2) 2 64527995 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan hit3 (downCost.drop 1) 1 58730982 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 64527995 0 = false := by
  change scan hit3 (5797013 :: downCost.drop 1) 2 64527995 0 = false
  exact scan_reassemble hit3 5797013 (downCost.drop 1) 2 64527995 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143873082 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143873082 77010242 2 3 13318527 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([5797013,7521514] : List ℕ).toFinset downCost.toFinset 2 7521514 13318527
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
