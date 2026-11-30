import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 147693753+73189571 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 28953065 then (if q < 25866213 then (if q < 24737998 then (if q < 23987727 then (if q < 23808884 then (if q < 23673947 then (if q < 23636273 then (q == 23582896) else (q == 23636273)) else (if q < 23709862 then (q == 23673947) else (if q < 23726611 then (q == 23709862) else (q == 23726611)))) else (if q < 23895999 then (if q < 23825633 then (q == 23808884) else (if q < 23861548 then (q == 23825633) else (q == 23861548))) else (if q < 23946190 then (q == 23895999) else (if q < 23983864 then (q == 23946190) else (q == 23983864))))) else (if q < 24297077 then (if q < 24139413 then (if q < 24004476 then (q == 23987727) else (if q < 24054667 then (q == 24004476) else (q == 24054667))) else (if q < 24178745 then (q == 24139413) else (if q < 24270597 then (q == 24178745) else (q == 24270597)))) else (if q < 24472057 then (if q < 24314393 then (q == 24297077) else (if q < 24421482 then (q == 24314393) else (q == 24421482))) else (if q < 24481742 then (q == 24472057) else (if q < 24532935 then (q == 24481742) else (q == 24532935)))))) else (if q < 25431781 then (if q < 25189044 then (if q < 25020744 then (if q < 24926706 then (q == 24737998) else (if q < 24970553 then (q == 24926706) else (q == 24970553))) else (if q < 25030813 then (q == 25020744) else (if q < 25081004 then (q == 25030813) else (q == 25081004)))) else (if q < 25309465 then (if q < 25205793 then (q == 25189044) else (if q < 25280470 then (q == 25205793) else (q == 25280470))) else (if q < 25340730 then (q == 25309465) else (if q < 25394107 then (q == 25340730) else (q == 25394107))))) else (if q < 25626662 then (if q < 25484445 then (if q < 25447819 then (q == 25431781) else (if q < 25449207 then (q == 25447819) else (q == 25449207))) else (if q < 25583467 then (q == 25484445) else (if q < 25622799 then (q == 25583467) else (q == 25622799)))) else (if q < 25762310 then (if q < 25676853 then (q == 25626662) else (if q < 25693602 then (q == 25676853) else (q == 25693602))) else (if q < 25778348 then (q == 25762310) else (if q < 25828539 then (q == 25778348) else (q == 25828539))))))) else (if q < 27384496 then (if q < 26728387 then (if q < 26179316 then (if q < 25953328 then (if q < 25936579 then (q == 25866213) else (q == 25936579)) else (if q < 26045056 then (q == 25953328) else (if q < 26105316 then (q == 26045056) else (q == 26105316)))) else (if q < 26354406 then (if q < 26196742 then (q == 26179316) else (if q < 26239576 then (q == 26196742) else (q == 26239576))) else (if q < 26522322 then (q == 26354406) else (if q < 26539071 then (q == 26522322) else (q == 26539071))))) else (if q < 27088142 then (if q < 27010515 then (if q < 26788647 then (q == 26728387) else (if q < 26852851 then (q == 26788647) else (q == 26852851))) else (if q < 27070716 then (q == 27010515) else (if q < 27071393 then (q == 27070716) else (q == 27071393)))) else (if q < 27276456 then (if q < 27205653 then (q == 27088142) else (if q < 27222402 then (q == 27205653) else (q == 27222402))) else (if q < 27314130 then (q == 27276456) else (if q < 27366794 then (q == 27314130) else (q == 27366794)))))) else (if q < 27970239 then (if q < 27683991 then (if q < 27505148 then (if q < 27401245 then (q == 27384496) else (if q < 27451436 then (q == 27401245) else (q == 27451436))) else (if q < 27536182 then (q == 27505148) else (if q < 27644659 then (q == 27536182) else (q == 27644659)))) else (if q < 27818928 then (if q < 27744251 then (q == 27683991) else (if q < 27818251 then (q == 27744251) else (q == 27818251))) else (if q < 27835677 then (q == 27818928) else (if q < 27878511 then (q == 27835677) else (q == 27878511))))) else (if q < 28296905 then (if q < 28061665 then (if q < 27986988 then (q == 27970239) else (if q < 28022903 then (q == 27986988) else (q == 28022903))) else (if q < 28121925 then (q == 28061665) else (if q < 28161257 then (q == 28121925) else (q == 28161257)))) else (if q < 28717774 then (if q < 28300768 then (q == 28296905) else (if q < 28491786 then (q == 28300768) else (q == 28491786))) else (if q < 28734523 then (q == 28717774) else (if q < 28845976 then (q == 28734523) else (q == 28845976)))))))) else (if q < 33030815 then (if q < 30775103 then (if q < 29760860 then (if q < 29441825 then (if q < 29266845 then (if q < 29262982 then (q == 28953065) else (q == 29262982)) else (if q < 29283594 then (q == 29266845) else (if q < 29333785 then (q == 29283594) else (q == 29333785)))) else (if q < 29609174 then (if q < 29502085 then (q == 29441825) else (if q < 29593511 then (q == 29502085) else (q == 29593511))) else (if q < 29700600 then (q == 29609174) else (if q < 29744822 then (q == 29700600) else (q == 29744822))))) else (if q < 30179254 then (if q < 29939703 then (if q < 29919091 then (q == 29760860) else (if q < 29935840 then (q == 29919091) else (q == 29935840))) else (if q < 29989894 then (q == 29939703) else (if q < 30027568 then (q == 29989894) else (q == 30027568)))) else (if q < 30358097 then (if q < 30249620 then (q == 30179254) else (if q < 30356709 then (q == 30249620) else (q == 30356709))) else (if q < 30492357 then (q == 30358097) else (if q < 30710899 then (q == 30492357) else (q == 30710899)))))) else (if q < 31801440 then (if q < 31384434 then (if q < 31324174 then (if q < 30835363 then (q == 30775103) else (if q < 31041428 then (q == 30835363) else (q == 31041428))) else (if q < 31367008 then (q == 31324174) else (if q < 31383757 then (q == 31367008) else (q == 31383757)))) else (if q < 31627171 then (if q < 31458434 then (q == 31384434) else (if q < 31518694 then (q == 31458434) else (q == 31518694))) else (if q < 31666503 then (q == 31627171) else (if q < 31697537 then (q == 31666503) else (q == 31697537))))) else (if q < 32131969 then (if q < 31997032 then (if q < 31818189 then (q == 31801440) else (if q < 31980283 then (q == 31818189) else (q == 31980283))) else (if q < 32114543 then (q == 31997032) else (if q < 32131292 then (q == 32114543) else (q == 32131292)))) else (if q < 32374706 then (if q < 32223020 then (q == 32131969) else (if q < 32283280 then (q == 32223020) else (q == 32283280))) else (if q < 32414038 then (q == 32374706) else (if q < 32474298 then (q == 32414038) else (q == 32474298))))))) else (if q < 35979544 then (if q < 34171872 then (if q < 33579886 then (if q < 33266106 then (if q < 33249357 then (q == 33030815) else (q == 33249357)) else (if q < 33424337 then (q == 33266106) else (if q < 33576023 then (q == 33424337) else (q == 33576023)))) else (if q < 33922215 then (if q < 33754866 then (q == 33579886) else (if q < 33861955 then (q == 33754866) else (q == 33861955))) else (if q < 33996892 then (q == 33922215) else (if q < 34013641 then (q == 33996892) else (q == 34013641))))) else (if q < 35306686 then (if q < 34669750 then (if q < 34232132 then (q == 34171872) else (if q < 34340609 then (q == 34232132) else (q == 34340609))) else (if q < 35023940 then (q == 34669750) else (if q < 35088144 then (q == 35023940) else (q == 35088144)))) else (if q < 35680049 then (if q < 35619789 then (q == 35306686) else (if q < 35637215 then (q == 35619789) else (q == 35637215))) else (if q < 35771475 then (q == 35680049) else (if q < 35962795 then (q == 35771475) else (q == 35962795)))))) else (if q < 38174996 then (if q < 36710330 then (if q < 36293324 then (if q < 36054221 then (q == 35979544) else (if q < 36114481 then (q == 36054221) else (q == 36114481))) else (if q < 36427584 then (q == 36293324) else (if q < 36536061 then (q == 36427584) else (q == 36536061)))) else (if q < 37562398 then (if q < 36727079 then (q == 36710330) else (if q < 37502138 then (q == 36727079) else (q == 37502138))) else (if q < 37737378 then (q == 37562398) else (if q < 38158247 then (q == 37737378) else (q == 38158247))))) else (if q < 40275836 then (if q < 39619727 then (if q < 38309933 then (q == 38174996) else (if q < 38484913 then (q == 38309933) else (q == 38484913))) else (if q < 39932830 then (q == 39619727) else (if q < 40215576 then (q == 39932830) else (q == 40215576)))) else (if q < 41815179 then (if q < 40367262 then (q == 40275836) else (if q < 41023371 then (q == 40367262) else (q == 41023371))) else (if q < 42471288 then (q == 41815179) else (if q < 44528617 then (q == 42471288) else (q == 44528617)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 147693753 23576425 hit5) (upCost.drop 0) 5 49613146 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 28) 3 44528617 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 28) 2 30556736 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 27) 3 44528617 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 28) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 28) 3 44528617 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 27) 2 30578655 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 26) 3 44528617 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 27) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 27) 3 44528617 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 26) 2 30591099 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 25) 3 44528617 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 26) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 26) 3 44528617 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 25) 2 30635065 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 24) 3 44528617 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 25) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 25) 3 44528617 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 24) 2 30670516 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 23) 3 44528617 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 24) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 24) 3 44528617 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 23) 2 30734199 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 22) 3 44528617 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 23) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 23) 3 44528617 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 22) 2 30841645 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 21) 3 44528617 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 22) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 22) 3 44528617 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 21) 2 30906358 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 20) 3 44528617 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 21) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 21) 3 44528617 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 20) 2 30941735 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 19) 3 44528617 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 20) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 20) 3 44528617 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 19) 2 31018938 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 18) 3 44528617 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 19) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 19) 3 44528617 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 18) 2 31060932 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 17) 3 44528617 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 18) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 18) 3 44528617 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 17) 2 31152137 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 16) 3 44528617 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 17) 3 44528617 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 17) 3 44528617 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 16) 2 31556709 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 15) 3 44528617 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 16) 3 44528617 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 16) 3 44528617 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 31699856 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 3 44528617 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 15) 3 44528617 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 15) 3 44528617 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 31940587 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 3 44528617 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 14) 3 44528617 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 14) 3 44528617 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 32028194 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 3 44528617 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 13) 3 44528617 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 13) 3 44528617 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 32526458 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 11) 3 44528617 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 12) 3 44528617 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 12) 3 44528617 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 32638963 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 10) 3 44528617 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 11) 3 44528617 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 11) 3 44528617 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 33004328 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 3 44528617 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 10) 3 44528617 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 10) 3 44528617 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 33414072 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 3 44528617 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 3 44528617 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 3 44528617 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 33713591 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 22599046 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 33713591 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 33713591 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 33713591 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 3 44528617 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 44528617 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 44528617 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 34205044 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 23090499 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 34205044 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34205044 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34205044 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 23390018 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 34205044 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34205044 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34205044 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 3 44528617 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 44528617 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 44528617 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 34750380 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 23635835 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 34750380 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34750380 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34750380 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 23935354 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 34750380 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34750380 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34750380 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 24426807 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 34750380 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 34750380 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 34750380 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 3 44528617 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 44528617 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 44528617 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 34944786 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 23830241 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 34944786 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34944786 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34944786 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 24129760 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 34944786 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34944786 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34944786 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 24621213 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 34944786 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 34944786 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 34944786 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 25166549 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 34944786 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 34944786 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 34944786 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 3 44528617 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 44528617 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 44528617 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 36018037 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 24903492 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 36018037 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36018037 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36018037 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 25203011 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 36018037 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36018037 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36018037 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 25694464 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 36018037 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36018037 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36018037 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 26239800 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 36018037 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 36018037 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 36018037 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 26434206 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 36018037 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 36018037 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 36018037 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 3 44528617 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 44528617 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 44528617 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 36253973 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 25139428 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 36253973 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36253973 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36253973 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 25438947 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 36253973 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36253973 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36253973 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 25930400 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 36253973 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36253973 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36253973 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 26475736 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 36253973 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 36253973 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 36253973 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 26670142 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 36253973 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 36253973 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 36253973 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 27743393 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 36253973 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 36253973 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 36253973 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 2) 3 44528617 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 44528617 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 44528617 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 9) 2 36748350 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 1 25633805 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 8) 2 36748350 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36748350 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36748350 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 1 25933324 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 7) 2 36748350 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36748350 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36748350 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 1 26424777 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 6) 2 36748350 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36748350 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36748350 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 1 26970113 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 5) 2 36748350 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 36748350 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 36748350 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 1 27164519 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 4) 2 36748350 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 36748350 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 36748350 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 1 28237770 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 3) 2 36748350 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 36748350 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 36748350 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 1 28473706 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 2 36748350 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 36748350 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 36748350 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 1) 3 44528617 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 3 44528617 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 3 44528617 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 2 37007103 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 1 25892558 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 2 37007103 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 37007103 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 1 26192077 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 2 37007103 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 37007103 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 1 26683530 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 2 37007103 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 37007103 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 6) 1 27228866 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 2 37007103 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 37007103 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 5) 1 27423272 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 2 37007103 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 37007103 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 4) 1 28496523 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 2 37007103 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 37007103 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 3) 1 28732459 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 2) 2 37007103 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 37007103 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 2) 1 29226836 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 1) 2 37007103 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 2 37007103 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 2 37007103 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 44528617 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 1) 3 44528617 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 1) 3 44528617 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 147693753 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 147693753 73189571 3 5 23576425 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 3 8274644 23576425
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up5
  · simpa only [List.drop_zero] using down5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := SparseExchangePoints.answer
