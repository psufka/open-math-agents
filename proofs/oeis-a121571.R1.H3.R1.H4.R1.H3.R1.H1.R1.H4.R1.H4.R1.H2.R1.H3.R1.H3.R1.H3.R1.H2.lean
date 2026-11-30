import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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



private def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
private def downCost : List ℕ := [0,2482181,2942989,4257627,5079448,5474534,6233969,8279194,10003695,10262448,10756825,10992761,12066012,12260418,12805754,13297207,13596726,14006470,14371835,14484340,14982604,15070211,15310942,15454089,15858661,15949866,15991860,16069063,16104440,16169153,16276599,16340282,16375733,16419699,16432143,16454062,16480334,16487536,16505148,16517693,16523780,16526251,16530216,16534177,16535078,16536859,16537482,16537677,16537906,16537964,16538015]
private def upCost : List ℕ := [1638935,3396769,5279118,5935227,7992556,9440473,10188008,14170520,20473950,22440941,23453329,25537138,33477028,37203299,43871672,45276490,48159487,52671609,59050003,64115636,69431712,73118903,78870496,86964462,91199315,100057529]
private def queries : List ℕ := [249070791,249422399]
private def downW (i : ℕ) : ℕ := v 50 - v i
private def upW (i : ℕ) : ℕ := v i - v 50

private theorem downEquals : (List.range 51).map downW=downCost.reverse := by decide +kernel
private theorem upEquals : (List.range' 51 26).map upW=upCost := by decide +kernel
private theorem downNodup : ((List.range 51).map downW).Nodup := by decide +kernel
private theorem upNodup : ((List.range' 51 26).map upW).Nodup := by decide +kernel
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
private theorem qBound : ∀ q ∈ queries, q ≤ 156659319+92763080 := by decide +kernel

private theorem sublist_costs
    (f : ℕ → ℕ) (indices pool selected : List ℕ) (r : ℕ)
    (hit : selected∈indices.sublistsLen r)
    (nodup : (indices.map f).Nodup)
    (allowed : ∀ q∈indices.map f, q∈pool) :
    (selected.map f).toFinset ⊆ pool.toFinset ∧
    (selected.map f).toFinset.card=r ∧
    (∑ q ∈ (selected.map f).toFinset, q) = (selected.map f).sum := by
  obtain ⟨sub,card⟩ := List.mem_sublistsLen.mp hit
  have image := sub.map f
  have no := List.Sublist.nodup image nodup
  refine ⟨fun q hq => List.mem_toFinset.mpr (allowed q (image.subset (List.mem_toFinset.mp hq))),?_,?_⟩
  · rw [List.toFinset_card_of_nodup no,List.length_map,card]
  · simpa [Function.comp_def] using (List.sum_toFinset (fun i : ℕ => i) no)

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)



private def hit (q : ℕ) : Bool := (if q < 30995804 then (if q < 28461209 then (if q < 27391380 then (if q < 27000124 then (if q < 26725992 then (if q < 26643845 then (q == 26617365) else (if q < 26648516 then (q == 26643845) else (q == 26648516))) else (if q < 26735271 then (if q < 26733158 then (q == 26725992) else (q == 26733158)) else (if q < 26751625 then (q == 26735271) else (q == 26751625)))) else (if q < 27084766 then (if q < 27039772 then (if q < 27013292 then (q == 27000124) else (q == 27013292)) else (if q < 27077600 then (q == 27039772) else (q == 27077600))) else (if q < 27304625 then (if q < 27167590 then (q == 27084766) else (q == 27167590)) else (if q < 27364900 then (q == 27304625) else (q == 27364900))))) else (if q < 27823699 then (if q < 27519198 then (if q < 27396051 then (q == 27391380) else (if q < 27480693 then (q == 27396051) else (q == 27480693))) else (if q < 27738380 then (if q < 27656233 then (q == 27519198) else (q == 27656233)) else (if q < 27747659 then (q == 27738380) else (q == 27747659)))) else (if q < 28175307 then (if q < 28052160 then (if q < 27832301 then (q == 27823699) else (q == 27832301)) else (if q < 28089988 then (q == 28052160) else (q == 28089988))) else (if q < 28349566 then (if q < 28282366 then (q == 28175307) else (q == 28282366)) else (if q < 28403768 then (q == 28349566) else (q == 28403768)))))) else (if q < 29496214 then (if q < 28938475 then (if q < 28633974 then (if q < 28483826 then (q == 28461209) else (if q < 28615507 then (q == 28483826) else (q == 28615507))) else (if q < 28812817 then (if q < 28701174 then (q == 28633974) else (q == 28701174)) else (if q < 28835434 then (q == 28812817) else (q == 28835434)))) else (if q < 29290083 then (if q < 29097101 then (if q < 28967115 then (q == 28938475) else (q == 28967115)) else (if q < 29271616 then (q == 29097101) else (q == 29271616))) else (if q < 29363042 then (if q < 29361954 then (q == 29290083) else (q == 29361954)) else (if q < 29448709 then (q == 29363042) else (q == 29448709))))) else (if q < 30056979 then (if q < 29713562 then (if q < 29623224 then (q == 29496214) else (if q < 29705371 then (q == 29623224) else (q == 29705371))) else (if q < 29847822 then (if q < 29714650 then (q == 29713562) else (q == 29714650)) else (if q < 30019151 then (q == 29847822) else (q == 30019151)))) else (if q < 30461097 then (if q < 30366175 then (if q < 30109489 then (q == 30056979) else (q == 30109489)) else (if q < 30370759 then (q == 30366175) else (q == 30370759))) else (if q < 30717783 then (if q < 30545018 then (q == 30461097) else (q == 30545018)) else (if q < 30896626 then (q == 30717783) else (q == 30896626))))))) else (if q < 34527530 then (if q < 32428088 then (if q < 31557406 then (if q < 31347412 then (if q < 31022284 then (q == 30995804) else (if q < 31328945 then (q == 31022284) else (q == 31328945))) else (if q < 31378563 then (if q < 31373892 then (q == 31347412) else (q == 31373892)) else (if q < 31463205 then (q == 31378563) else (q == 31463205)))) else (if q < 31909014 then (if q < 31730171 then (if q < 31680553 then (q == 31557406) else (q == 31680553)) else (if q < 31814813 then (q == 31730171) else (q == 31814813))) else (if q < 32076480 then (if q < 32034672 then (q == 31909014) else (q == 32034672)) else (if q < 32386280 then (q == 32076480) else (q == 32386280))))) else (if q < 33524397 then (if q < 33079613 then (if q < 32443721 then (q == 32428088) else (if q < 32795329 then (q == 32443721) else (q == 32795329))) else (if q < 33345554 then (if q < 33191256 then (q == 33079613) else (q == 33191256)) else (if q < 33431221 then (q == 33345554) else (q == 33431221)))) else (if q < 34001663 then (if q < 33697162 then (if q < 33542864 then (q == 33524397) else (q == 33542864)) else (if q < 33876005 then (q == 33697162) else (q == 33876005))) else (if q < 34353271 then (if q < 34092001 then (q == 34001663) else (q == 34092001)) else (if q < 34443609 then (q == 34353271) else (q == 34443609)))))) else (if q < 38118243 then (if q < 36058992 then (if q < 35539918 then (if q < 34879138 then (q == 34527530) else (if q < 35275065 then (q == 34879138) else (q == 35275065))) else (if q < 35891526 then (if q < 35626673 then (q == 35539918) else (q == 35626673)) else (if q < 36008801 then (q == 35891526) else (q == 36008801)))) else (if q < 36639061 then (if q < 36360409 then (if q < 36287453 then (q == 36058992) else (q == 36287453)) else (if q < 36410600 then (q == 36360409) else (q == 36410600))) else (if q < 37766635 then (if q < 37506909 then (q == 36639061) else (q == 37506909)) else (if q < 37858517 then (q == 37766635) else (q == 37858517))))) else (if q < 42362422 then (if q < 39648984 then (if q < 38254444 then (q == 38118243) else (if q < 38606052 then (q == 38254444) else (q == 38606052))) else (if q < 40305093 then (if q < 40000592 then (q == 39648984) else (q == 40000592)) else (if q < 40656701 then (q == 40305093) else (q == 40656701)))) else (if q < 44557874 then (if q < 43810339 then (if q < 42714030 then (q == 42362422) else (q == 42714030)) else (if q < 44161947 then (q == 43810339) else (q == 44161947))) else (if q < 48540386 then (if q < 44909482 then (q == 44557874) else (q == 44909482)) else (if q < 48891994 then (q == 48540386) else (q == 48891994))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def upperCheck : scan (rejectedDemand queries 156659319 26470748 hit) (upCost.drop 0) 7 66292332 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk0 : scan (hit) (downCost.drop 2) 7 48891994 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk1 : scan (hit) (downCost.drop 3) 6 46409813 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk2 : scan (hit) (downCost.drop 4) 5 43466824 5425170 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk3 : scan (hit) (downCost.drop 5) 4 39209197 9682797 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk4 : scan (hit) (downCost.drop 6) 3 34129749 14762245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk5 : scan (hit) (downCost.drop 6) 2 28655215 20236779 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk6 : scan (hit) (downCost.drop 5) 3 34129749 14762245 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 3 34129749 14762245 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 3 34129749 14762245
    (by decide) (by decide) lowerCheckChunk4 lowerCheckChunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk7 : scan (hit) (downCost.drop 4) 4 39209197 9682797 = false := by
  change scan (hit) (5079448 :: downCost.drop 5) 4 39209197 9682797 = false
  exact scan_reassemble (hit) 5079448 (downCost.drop 5) 4 39209197 9682797
    (by decide) (by decide) lowerCheckChunk3 lowerCheckChunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk8 : scan (hit) (downCost.drop 3) 5 43466824 5425170 = false := by
  change scan (hit) (4257627 :: downCost.drop 4) 5 43466824 5425170 = false
  exact scan_reassemble (hit) 4257627 (downCost.drop 4) 5 43466824 5425170
    (by decide) (by decide) lowerCheckChunk2 lowerCheckChunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk9 : scan (hit) (downCost.drop 2) 6 46409813 2482181 = false := by
  change scan (hit) (2942989 :: downCost.drop 3) 6 46409813 2482181 = false
  exact scan_reassemble (hit) 2942989 (downCost.drop 3) 6 46409813 2482181
    (by decide) (by decide) lowerCheckChunk1 lowerCheckChunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk10 : scan (hit) (downCost.drop 1) 7 48891994 0 = false := by
  change scan (hit) (2482181 :: downCost.drop 2) 7 48891994 0 = false
  exact scan_reassemble (hit) 2482181 (downCost.drop 2) 7 48891994 0
    (by decide) (by decide) lowerCheckChunk0 lowerCheckChunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk11 : scan (hit) (downCost.drop 3) 6 48891994 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk12 : scan (hit) (downCost.drop 5) 5 45949005 2942989 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk13 : scan (hit) (downCost.drop 6) 4 40869557 8022437 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk14 : scan (hit) (downCost.drop 6) 3 35395023 13496971 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk15 : scan (hit) (downCost.drop 5) 4 40869557 8022437 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 4 40869557 8022437 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 4 40869557 8022437
    (by decide) (by decide) lowerCheckChunk13 lowerCheckChunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk16 : scan (hit) (downCost.drop 4) 5 45949005 2942989 = false := by
  change scan (hit) (5079448 :: downCost.drop 5) 5 45949005 2942989 = false
  exact scan_reassemble (hit) 5079448 (downCost.drop 5) 5 45949005 2942989
    (by decide) (by decide) lowerCheckChunk12 lowerCheckChunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk17 : scan (hit) (downCost.drop 6) 4 41691378 7200616 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk18 : scan (hit) (downCost.drop 7) 3 36216844 12675150 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk19 : scan (hit) (downCost.drop 7) 2 29982875 18909119 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk20 : scan (hit) (downCost.drop 6) 3 36216844 12675150 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 36216844 12675150 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 36216844 12675150
    (by decide) (by decide) lowerCheckChunk18 lowerCheckChunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk21 : scan (hit) (downCost.drop 5) 4 41691378 7200616 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 4 41691378 7200616 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 4 41691378 7200616
    (by decide) (by decide) lowerCheckChunk17 lowerCheckChunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk22 : scan (hit) (downCost.drop 7) 3 36611930 12280064 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk23 : scan (hit) (downCost.drop 7) 2 30377961 18514033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk24 : scan (hit) (downCost.drop 6) 3 36611930 12280064 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 36611930 12280064 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 36611930 12280064
    (by decide) (by decide) lowerCheckChunk22 lowerCheckChunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk25 : scan (hit) (downCost.drop 6) 2 31137396 17754598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk26 : scan (hit) (downCost.drop 5) 3 36611930 12280064 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 3 36611930 12280064 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 3 36611930 12280064
    (by decide) (by decide) lowerCheckChunk24 lowerCheckChunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk27 : scan (hit) (downCost.drop 4) 4 41691378 7200616 = false := by
  change scan (hit) (5079448 :: downCost.drop 5) 4 41691378 7200616 = false
  exact scan_reassemble (hit) 5079448 (downCost.drop 5) 4 41691378 7200616
    (by decide) (by decide) lowerCheckChunk21 lowerCheckChunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk28 : scan (hit) (downCost.drop 3) 5 45949005 2942989 = false := by
  change scan (hit) (4257627 :: downCost.drop 4) 5 45949005 2942989 = false
  exact scan_reassemble (hit) 4257627 (downCost.drop 4) 5 45949005 2942989
    (by decide) (by decide) lowerCheckChunk16 lowerCheckChunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk29 : scan (hit) (downCost.drop 2) 6 48891994 0 = false := by
  change scan (hit) (2942989 :: downCost.drop 3) 6 48891994 0 = false
  exact scan_reassemble (hit) 2942989 (downCost.drop 3) 6 48891994 0
    (by decide) (by decide) lowerCheckChunk11 lowerCheckChunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk30 : scan (hit) (downCost.drop 5) 5 46409813 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk31 : scan (hit) (downCost.drop 6) 4 41330365 7561629 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk32 : scan (hit) (downCost.drop 7) 3 35855831 13036163 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk33 : scan (hit) (downCost.drop 7) 2 29621862 19270132 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk34 : scan (hit) (downCost.drop 6) 3 35855831 13036163 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 35855831 13036163 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 35855831 13036163
    (by decide) (by decide) lowerCheckChunk32 lowerCheckChunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk35 : scan (hit) (downCost.drop 5) 4 41330365 7561629 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 4 41330365 7561629 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 4 41330365 7561629
    (by decide) (by decide) lowerCheckChunk31 lowerCheckChunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk36 : scan (hit) (downCost.drop 4) 5 46409813 2482181 = false := by
  change scan (hit) (5079448 :: downCost.drop 5) 5 46409813 2482181 = false
  exact scan_reassemble (hit) 5079448 (downCost.drop 5) 5 46409813 2482181
    (by decide) (by decide) lowerCheckChunk30 lowerCheckChunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk37 : scan (hit) (downCost.drop 6) 4 42152186 6739808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk38 : scan (hit) (downCost.drop 7) 3 36677652 12214342 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk39 : scan (hit) (downCost.drop 7) 2 30443683 18448311 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk40 : scan (hit) (downCost.drop 6) 3 36677652 12214342 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 36677652 12214342 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 36677652 12214342
    (by decide) (by decide) lowerCheckChunk38 lowerCheckChunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk41 : scan (hit) (downCost.drop 5) 4 42152186 6739808 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 4 42152186 6739808 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 4 42152186 6739808
    (by decide) (by decide) lowerCheckChunk37 lowerCheckChunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk42 : scan (hit) (downCost.drop 7) 3 37072738 11819256 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk43 : scan (hit) (downCost.drop 7) 2 30838769 18053225 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk44 : scan (hit) (downCost.drop 6) 3 37072738 11819256 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 37072738 11819256 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 37072738 11819256
    (by decide) (by decide) lowerCheckChunk42 lowerCheckChunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk45 : scan (hit) (downCost.drop 6) 2 31598204 17293790 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk46 : scan (hit) (downCost.drop 5) 3 37072738 11819256 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 3 37072738 11819256 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 3 37072738 11819256
    (by decide) (by decide) lowerCheckChunk44 lowerCheckChunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk47 : scan (hit) (downCost.drop 4) 4 42152186 6739808 = false := by
  change scan (hit) (5079448 :: downCost.drop 5) 4 42152186 6739808 = false
  exact scan_reassemble (hit) 5079448 (downCost.drop 5) 4 42152186 6739808
    (by decide) (by decide) lowerCheckChunk41 lowerCheckChunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk48 : scan (hit) (downCost.drop 3) 5 46409813 2482181 = false := by
  change scan (hit) (4257627 :: downCost.drop 4) 5 46409813 2482181 = false
  exact scan_reassemble (hit) 4257627 (downCost.drop 4) 5 46409813 2482181
    (by decide) (by decide) lowerCheckChunk36 lowerCheckChunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk49 : scan (hit) (downCost.drop 6) 4 43466824 5425170 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk50 : scan (hit) (downCost.drop 8) 3 37992290 10899704 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk51 : scan (hit) (downCost.drop 8) 2 29713096 19178898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk52 : scan (hit) (downCost.drop 7) 3 37992290 10899704 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 3 37992290 10899704 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 3 37992290 10899704
    (by decide) (by decide) lowerCheckChunk50 lowerCheckChunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk53 : scan (hit) (downCost.drop 7) 2 31758321 17133673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk54 : scan (hit) (downCost.drop 6) 3 37992290 10899704 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 37992290 10899704 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 37992290 10899704
    (by decide) (by decide) lowerCheckChunk52 lowerCheckChunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk55 : scan (hit) (downCost.drop 5) 4 43466824 5425170 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 4 43466824 5425170 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 4 43466824 5425170
    (by decide) (by decide) lowerCheckChunk49 lowerCheckChunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk56 : scan (hit) (downCost.drop 8) 3 38387376 10504618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk57 : scan (hit) (downCost.drop 8) 2 30108182 18783812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk58 : scan (hit) (downCost.drop 7) 3 38387376 10504618 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 3 38387376 10504618 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 3 38387376 10504618
    (by decide) (by decide) lowerCheckChunk56 lowerCheckChunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk59 : scan (hit) (downCost.drop 8) 2 32153407 16738587 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk60 : scan (hit) (downCost.drop 8) 1 23874213 25017781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk61 : scan (hit) (downCost.drop 7) 2 32153407 16738587 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 2 32153407 16738587 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 2 32153407 16738587
    (by decide) (by decide) lowerCheckChunk59 lowerCheckChunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk62 : scan (hit) (downCost.drop 6) 3 38387376 10504618 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 38387376 10504618 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 38387376 10504618
    (by decide) (by decide) lowerCheckChunk58 lowerCheckChunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk63 : scan (hit) (downCost.drop 12) 2 32912842 15979152 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk64 : scan (hit) (downCost.drop 12) 1 21920081 26971913 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk65 : scan (hit) (downCost.drop 11) 2 32912842 15979152 = false := by
  change scan (hit) (10992761 :: downCost.drop 12) 2 32912842 15979152 = false
  exact scan_reassemble (hit) 10992761 (downCost.drop 12) 2 32912842 15979152
    (by decide) (by decide) lowerCheckChunk63 lowerCheckChunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk66 : scan (hit) (downCost.drop 11) 1 22156017 26735977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk67 : scan (hit) (downCost.drop 10) 2 32912842 15979152 = false := by
  change scan (hit) (10756825 :: downCost.drop 11) 2 32912842 15979152 = false
  exact scan_reassemble (hit) 10756825 (downCost.drop 11) 2 32912842 15979152
    (by decide) (by decide) lowerCheckChunk65 lowerCheckChunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk68 : scan (hit) (downCost.drop 10) 1 22650394 26241600 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk69 : scan (hit) (downCost.drop 9) 2 32912842 15979152 = false := by
  change scan (hit) (10262448 :: downCost.drop 10) 2 32912842 15979152 = false
  exact scan_reassemble (hit) 10262448 (downCost.drop 10) 2 32912842 15979152
    (by decide) (by decide) lowerCheckChunk67 lowerCheckChunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk70 : scan (hit) (downCost.drop 9) 1 22909147 25982847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk71 : scan (hit) (downCost.drop 8) 2 32912842 15979152 = false := by
  change scan (hit) (10003695 :: downCost.drop 9) 2 32912842 15979152 = false
  exact scan_reassemble (hit) 10003695 (downCost.drop 9) 2 32912842 15979152
    (by decide) (by decide) lowerCheckChunk69 lowerCheckChunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk72 : scan (hit) (downCost.drop 8) 1 24633648 24258346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk73 : scan (hit) (downCost.drop 7) 2 32912842 15979152 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 2 32912842 15979152 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 2 32912842 15979152
    (by decide) (by decide) lowerCheckChunk71 lowerCheckChunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk74 : scan (hit) (downCost.drop 7) 1 26678873 22213121 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk75 : scan (hit) (downCost.drop 6) 2 32912842 15979152 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 2 32912842 15979152 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 2 32912842 15979152
    (by decide) (by decide) lowerCheckChunk73 lowerCheckChunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk76 : scan (hit) (downCost.drop 5) 3 38387376 10504618 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 3 38387376 10504618 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 3 38387376 10504618
    (by decide) (by decide) lowerCheckChunk62 lowerCheckChunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk77 : scan (hit) (downCost.drop 4) 4 43466824 5425170 = false := by
  change scan (hit) (5079448 :: downCost.drop 5) 4 43466824 5425170 = false
  exact scan_reassemble (hit) 5079448 (downCost.drop 5) 4 43466824 5425170
    (by decide) (by decide) lowerCheckChunk55 lowerCheckChunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk78 : scan (hit) (downCost.drop 8) 3 39209197 9682797 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk79 : scan (hit) (downCost.drop 8) 2 30930003 17961991 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk80 : scan (hit) (downCost.drop 7) 3 39209197 9682797 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 3 39209197 9682797 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 3 39209197 9682797
    (by decide) (by decide) lowerCheckChunk78 lowerCheckChunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk81 : scan (hit) (downCost.drop 13) 2 32975228 15916766 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk82 : scan (hit) (downCost.drop 13) 1 20909216 27982778 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk83 : scan (hit) (downCost.drop 12) 2 32975228 15916766 = false := by
  change scan (hit) (12066012 :: downCost.drop 13) 2 32975228 15916766 = false
  exact scan_reassemble (hit) 12066012 (downCost.drop 13) 2 32975228 15916766
    (by decide) (by decide) lowerCheckChunk81 lowerCheckChunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk84 : scan (hit) (downCost.drop 12) 1 21982467 26909527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk85 : scan (hit) (downCost.drop 11) 2 32975228 15916766 = false := by
  change scan (hit) (10992761 :: downCost.drop 12) 2 32975228 15916766 = false
  exact scan_reassemble (hit) 10992761 (downCost.drop 12) 2 32975228 15916766
    (by decide) (by decide) lowerCheckChunk83 lowerCheckChunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk86 : scan (hit) (downCost.drop 11) 1 22218403 26673591 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk87 : scan (hit) (downCost.drop 10) 2 32975228 15916766 = false := by
  change scan (hit) (10756825 :: downCost.drop 11) 2 32975228 15916766 = false
  exact scan_reassemble (hit) 10756825 (downCost.drop 11) 2 32975228 15916766
    (by decide) (by decide) lowerCheckChunk85 lowerCheckChunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk88 : scan (hit) (downCost.drop 10) 1 22712780 26179214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk89 : scan (hit) (downCost.drop 9) 2 32975228 15916766 = false := by
  change scan (hit) (10262448 :: downCost.drop 10) 2 32975228 15916766 = false
  exact scan_reassemble (hit) 10262448 (downCost.drop 10) 2 32975228 15916766
    (by decide) (by decide) lowerCheckChunk87 lowerCheckChunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk90 : scan (hit) (downCost.drop 9) 1 22971533 25920461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk91 : scan (hit) (downCost.drop 8) 2 32975228 15916766 = false := by
  change scan (hit) (10003695 :: downCost.drop 9) 2 32975228 15916766 = false
  exact scan_reassemble (hit) 10003695 (downCost.drop 9) 2 32975228 15916766
    (by decide) (by decide) lowerCheckChunk89 lowerCheckChunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk92 : scan (hit) (downCost.drop 8) 1 24696034 24195960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk93 : scan (hit) (downCost.drop 7) 2 32975228 15916766 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 2 32975228 15916766 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 2 32975228 15916766
    (by decide) (by decide) lowerCheckChunk91 lowerCheckChunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk94 : scan (hit) (downCost.drop 6) 3 39209197 9682797 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 3 39209197 9682797 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 3 39209197 9682797
    (by decide) (by decide) lowerCheckChunk80 lowerCheckChunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk95 : scan (hit) (downCost.drop 17) 2 33734663 15157331 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk96 : scan (hit) (downCost.drop 17) 1 20137937 28754057 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk97 : scan (hit) (downCost.drop 16) 2 33734663 15157331 = false := by
  change scan (hit) (13596726 :: downCost.drop 17) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 13596726 (downCost.drop 17) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk95 lowerCheckChunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk98 : scan (hit) (downCost.drop 16) 1 20437456 28454538 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk99 : scan (hit) (downCost.drop 15) 2 33734663 15157331 = false := by
  change scan (hit) (13297207 :: downCost.drop 16) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 13297207 (downCost.drop 16) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk97 lowerCheckChunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk100 : scan (hit) (downCost.drop 15) 1 20928909 27963085 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk101 : scan (hit) (downCost.drop 14) 2 33734663 15157331 = false := by
  change scan (hit) (12805754 :: downCost.drop 15) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 12805754 (downCost.drop 15) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk99 lowerCheckChunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk102 : scan (hit) (downCost.drop 14) 1 21474245 27417749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk103 : scan (hit) (downCost.drop 13) 2 33734663 15157331 = false := by
  change scan (hit) (12260418 :: downCost.drop 14) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 12260418 (downCost.drop 14) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk101 lowerCheckChunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk104 : scan (hit) (downCost.drop 13) 1 21668651 27223343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk105 : scan (hit) (downCost.drop 12) 2 33734663 15157331 = false := by
  change scan (hit) (12066012 :: downCost.drop 13) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 12066012 (downCost.drop 13) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk103 lowerCheckChunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk106 : scan (hit) (downCost.drop 12) 1 22741902 26150092 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk107 : scan (hit) (downCost.drop 11) 2 33734663 15157331 = false := by
  change scan (hit) (10992761 :: downCost.drop 12) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 10992761 (downCost.drop 12) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk105 lowerCheckChunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk108 : scan (hit) (downCost.drop 11) 1 22977838 25914156 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk109 : scan (hit) (downCost.drop 10) 2 33734663 15157331 = false := by
  change scan (hit) (10756825 :: downCost.drop 11) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 10756825 (downCost.drop 11) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk107 lowerCheckChunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk110 : scan (hit) (downCost.drop 10) 1 23472215 25419779 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk111 : scan (hit) (downCost.drop 9) 2 33734663 15157331 = false := by
  change scan (hit) (10262448 :: downCost.drop 10) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 10262448 (downCost.drop 10) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk109 lowerCheckChunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk112 : scan (hit) (downCost.drop 9) 1 23730968 25161026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk113 : scan (hit) (downCost.drop 8) 2 33734663 15157331 = false := by
  change scan (hit) (10003695 :: downCost.drop 9) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 10003695 (downCost.drop 9) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk111 lowerCheckChunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk114 : scan (hit) (downCost.drop 8) 1 25455469 23436525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk115 : scan (hit) (downCost.drop 7) 2 33734663 15157331 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk113 lowerCheckChunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk116 : scan (hit) (downCost.drop 7) 1 27500694 21391300 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk117 : scan (hit) (downCost.drop 6) 2 33734663 15157331 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 2 33734663 15157331 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 2 33734663 15157331
    (by decide) (by decide) lowerCheckChunk115 lowerCheckChunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk118 : scan (hit) (downCost.drop 5) 3 39209197 9682797 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 3 39209197 9682797 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 3 39209197 9682797
    (by decide) (by decide) lowerCheckChunk94 lowerCheckChunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk119 : scan (hit) (downCost.drop 17) 2 34129749 14762245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk120 : scan (hit) (downCost.drop 17) 1 20533023 28358971 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk121 : scan (hit) (downCost.drop 16) 2 34129749 14762245 = false := by
  change scan (hit) (13596726 :: downCost.drop 17) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 13596726 (downCost.drop 17) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk119 lowerCheckChunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk122 : scan (hit) (downCost.drop 16) 1 20832542 28059452 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk123 : scan (hit) (downCost.drop 15) 2 34129749 14762245 = false := by
  change scan (hit) (13297207 :: downCost.drop 16) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 13297207 (downCost.drop 16) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk121 lowerCheckChunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk124 : scan (hit) (downCost.drop 15) 1 21323995 27567999 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk125 : scan (hit) (downCost.drop 14) 2 34129749 14762245 = false := by
  change scan (hit) (12805754 :: downCost.drop 15) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 12805754 (downCost.drop 15) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk123 lowerCheckChunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk126 : scan (hit) (downCost.drop 14) 1 21869331 27022663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk127 : scan (hit) (downCost.drop 13) 2 34129749 14762245 = false := by
  change scan (hit) (12260418 :: downCost.drop 14) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 12260418 (downCost.drop 14) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk125 lowerCheckChunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk128 : scan (hit) (downCost.drop 13) 1 22063737 26828257 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk129 : scan (hit) (downCost.drop 12) 2 34129749 14762245 = false := by
  change scan (hit) (12066012 :: downCost.drop 13) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 12066012 (downCost.drop 13) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk127 lowerCheckChunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk130 : scan (hit) (downCost.drop 12) 1 23136988 25755006 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk131 : scan (hit) (downCost.drop 11) 2 34129749 14762245 = false := by
  change scan (hit) (10992761 :: downCost.drop 12) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 10992761 (downCost.drop 12) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk129 lowerCheckChunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk132 : scan (hit) (downCost.drop 11) 1 23372924 25519070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk133 : scan (hit) (downCost.drop 10) 2 34129749 14762245 = false := by
  change scan (hit) (10756825 :: downCost.drop 11) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 10756825 (downCost.drop 11) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk131 lowerCheckChunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk134 : scan (hit) (downCost.drop 10) 1 23867301 25024693 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk135 : scan (hit) (downCost.drop 9) 2 34129749 14762245 = false := by
  change scan (hit) (10262448 :: downCost.drop 10) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 10262448 (downCost.drop 10) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk133 lowerCheckChunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk136 : scan (hit) (downCost.drop 9) 1 24126054 24765940 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk137 : scan (hit) (downCost.drop 8) 2 34129749 14762245 = false := by
  change scan (hit) (10003695 :: downCost.drop 9) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 10003695 (downCost.drop 9) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk135 lowerCheckChunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk138 : scan (hit) (downCost.drop 8) 1 25850555 23041439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk139 : scan (hit) (downCost.drop 7) 2 34129749 14762245 = false := by
  change scan (hit) (8279194 :: downCost.drop 8) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 8279194 (downCost.drop 8) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk137 lowerCheckChunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk140 : scan (hit) (downCost.drop 7) 1 27895780 20996214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk141 : scan (hit) (downCost.drop 6) 2 34129749 14762245 = false := by
  change scan (hit) (6233969 :: downCost.drop 7) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 6233969 (downCost.drop 7) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk139 lowerCheckChunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk142 : scan (hit) (downCost.drop 6) 1 28655215 20236779 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk143 : scan (hit) (downCost.drop 5) 2 34129749 14762245 = false := by
  change scan (hit) (5474534 :: downCost.drop 6) 2 34129749 14762245 = false
  exact scan_reassemble (hit) 5474534 (downCost.drop 6) 2 34129749 14762245
    (by decide) (by decide) lowerCheckChunk141 lowerCheckChunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk144 : scan (hit) (downCost.drop 4) 3 39209197 9682797 = false := by
  change scan (hit) (5079448 :: downCost.drop 5) 3 39209197 9682797 = false
  exact scan_reassemble (hit) 5079448 (downCost.drop 5) 3 39209197 9682797
    (by decide) (by decide) lowerCheckChunk118 lowerCheckChunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk145 : scan (hit) (downCost.drop 3) 4 43466824 5425170 = false := by
  change scan (hit) (4257627 :: downCost.drop 4) 4 43466824 5425170 = false
  exact scan_reassemble (hit) 4257627 (downCost.drop 4) 4 43466824 5425170
    (by decide) (by decide) lowerCheckChunk77 lowerCheckChunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk146 : scan (hit) (downCost.drop 2) 5 46409813 2482181 = false := by
  change scan (hit) (2942989 :: downCost.drop 3) 5 46409813 2482181 = false
  exact scan_reassemble (hit) 2942989 (downCost.drop 3) 5 46409813 2482181
    (by decide) (by decide) lowerCheckChunk48 lowerCheckChunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheckChunk147 : scan (hit) (downCost.drop 1) 6 48891994 0 = false := by
  change scan (hit) (2482181 :: downCost.drop 2) 6 48891994 0 = false
  exact scan_reassemble (hit) 2482181 (downCost.drop 2) 6 48891994 0
    (by decide) (by decide) lowerCheckChunk29 lowerCheckChunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def lowerCheck : scan (hit) (downCost.drop 0) 7 48891994 0 = false := by
  change scan (hit) (0 :: downCost.drop 1) 7 48891994 0 = false
  exact scan_reassemble (hit) 0 (downCost.drop 1) 7 48891994 0
    (by decide) (by decide) lowerCheckChunk10 lowerCheckChunk147

set_option maxRecDepth 10000 in
private theorem included_down (q : ℕ) (h : q∈(List.range 51).map downW) : q∈downCost := by
  rw [downEquals] at h
  exact List.mem_reverse.mp h

private theorem included_up (q : ℕ) (h : q∈(List.range' 51 26).map upW) : q∈upCost := by
  rwa [upEquals] at h

private theorem rule (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset) (hy : y ⊆ upCost.toFinset)
    (cx : x.card=7) (cy : y.card=7) (q : ℕ) (hq : q∈queries) :
    q ≠ 156659319 + (∑ i ∈ x, i) + (∑ i ∈ y, i) := by
  apply excludes 156659319 92763080 7 7 26470748 43871086 downCost upCost queries hit downOrder upOrder qBound
  · exact floor ([0,2482181,2942989,4257627,5079448,5474534,6233969] : List ℕ).toFinset downCost.toFinset 7 6233969 26470748
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([1638935,3396769,5279118,5935227,7992556,9440473,10188008] : List ℕ).toFinset upCost.toFinset 7 10188008 43871086
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using upperCheck
  · simpa only [List.drop_zero] using lowerCheck
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 8000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro q hq
  rintro ⟨l,hl,h,hh,eq⟩
  obtain ⟨ld,lc,ls⟩ := sublist_costs downW (List.range 51) downCost l 7 hl downNodup included_down
  obtain ⟨hu,hc,hs⟩ := sublist_costs upW (List.range' 51 26) upCost h 7 hh upNodup included_up
  have absent := rule _ _ ld hu lc hc q hq
  rw [ls,hs] at absent
  exact absent eq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := SparseExchangePoints.answer
