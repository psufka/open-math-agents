import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1
open Finset

/-- Every indicated quotient can be represented using exactly 9 through 13 primes of size at least seven. -/
def H1 : Prop := ∀ k q : ℕ, 9 ≤ k → k ≤ 13 →
    ([4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,16610951,19821845,23999699,27732869,33091215,38029187,43852875,28746962,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398,157569653,173773468,193047592,212128782,236760139,260055827] : List ℕ)[k-9]?.getD 0 ≤ q → q ≤ 1417710523 →
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k

/-- Every indicated quotient can be represented using exactly 14 through 19 primes of size at least seven. -/
def H2 : Prop := ∀ k q : ℕ, 14 ≤ k → k ≤ 19 →
    ([4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,16610951,19821845,23999699,27732869,33091215,38029187,43852875,28746962,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398,157569653,173773468,193047592,212128782,236760139,260055827] : List ℕ)[k-9]?.getD 0 ≤ q → q ≤ 1417710523 →
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k

/-- Every indicated quotient can be represented using exactly 20 through 31 primes of size at least seven. -/
def H3 : Prop := ∀ k q : ℕ, 20 ≤ k → k ≤ 31 →
    ([4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,16610951,19821845,23999699,27732869,33091215,38029187,43852875,28746962,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398,157569653,173773468,193047592,212128782,236760139,260055827] : List ℕ)[k-9]?.getD 0 ≤ q → q ≤ 1417710523 →
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k

/-- Every indicated quotient can be represented using exactly 32 through 51 primes of size at least seven. -/
def H4 : Prop := ∀ k q : ℕ, 32 ≤ k → k ≤ 51 →
    ([4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,16610951,19821845,23999699,27732869,33091215,38029187,43852875,28746962,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398,157569653,173773468,193047592,212128782,236760139,260055827] : List ℕ)[k-9]?.getD 0 ≤ q → q ≤ 1417710523 →
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k

theorem addSmall (k q e : ℕ)
    (choice : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ))
    (h : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card = k ∧ (∑ p ∈ s,p^4) = 240*q+k) :
    OMA.S_oeis_a121571.Rep (240*q+k+e) := by
  let opts : List (ℕ × Finset ℕ) := [(0,∅),(16,{2}),(81,{3}),(97,{2,3}),(625,{5}),(641,{2,5}),(706,{3,5}),(722,{2,3,5})]
  have member : e ∈ opts.map Prod.fst := choice
  obtain ⟨⟨v,t⟩,ht,he⟩ := List.mem_map.mp member
  change v=e at he
  subst v
  have table : opts.all (fun z => decide ((∀ p ∈ z.2, p.Prime ∧ p<7) ∧ (∑ p ∈ z.2,p^4)=z.1)) = true := by decide +kernel
  obtain ⟨pr,sm⟩ := of_decide_eq_true (List.all_eq_true.mp table (e,t) ht)
  obtain ⟨s,hs,_,wt⟩ := h
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun p hp hq =>
    (Nat.not_lt_of_ge (hs p hp).2) (pr p hq).2
  refine ⟨s ∪ t,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with left | right
    · exact (hs p left).1
    · exact (pr p right).1
  · rw [Finset.sum_union dis, wt, sm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H1 := by
  intro a b c d
  let starts : List ℕ := [4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,16610951,19821845,23999699,27732869,33091215,38029187,43852875,28746962,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398,157569653,173773468,193047592,212128782,236760139,260055827]
  let widths : List ℕ := [1737924,2020441,2258120,2808389,3348951,4143585,5213109,6888301,8924095,4125174,2094317,1796974,1664574,1625470,1664577,1625473,1737924,2020441,2258120,2808389,3348951,4143585,5213109,6888301,8924095,4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,16610951,19821845,23999699,27732869,33091215,38029187,43852875,28746962,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398,157569653,173773468,193047592,212128782,236760139,260055827,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,4125174,2094317,1796974,1664574,1625470,1737921,2020438,2258117,2808386,3348948,4143582,5213106,6888298,8924092,10988402,13540874,16610951,19821845,23999699,27732869,33091215,38029187,43852875,28746962,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398,157569653,173773468,0,0,0,0,0,0,0,0,0,4125176,2094319,1796976,1664576,1625472,1737923,2020440,2258119,2808388,3348950,4143584,5213108,6888300,8924094,10988404,13540876,4125176,2094319,1796976,1664576,1625472,1737923,2020440,2258119,2808388,3348950,4143584,5213108,6888300,8924094,10988404,13540876,16610953,19821847,23999701,27732871,33091217,38029189,43852877,28746964,32780890,37857620,44290460,49691319,56339090,64391429,71868277,80808450,92653254,101717606,114915154,127645400,143300400,157569655,173773470,193047594,212128784,236760141,260055829,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4125176,2094319,1796976,1664576,1625472]
  let choose (r : ℕ) : ℕ × ℕ :=
    if r<9 then (r+14,706) else if r<14 then (r,0) else if r<25 then (r-2,722)
    else if r<68 then (r-16,16) else if r<106 then (r-81,81) else if r<145 then (r-97,97)
    else if r<170 then (r-145,625) else if r<213 then (r-161,641) else (r-226,706)
  let picks (w r : ℕ) : Prop :=
    let k := (choose r).1
    let e := (choose r).2
    w=0 ∨ (9≤k ∧ k≤51 ∧ e ∈ ([0,16,81,97,625,641,706,722] : List ℕ) ∧
      (k+e)%240=r ∧ w=starts[k-9]?.getD 0+(k+e)/240)
  let dec (x : ℕ × ℕ) : Bool := decide (picks x.1 x.2)
  have schedule : widths.zipIdx.all dec=true := by decide +kernel
  have bank (k q : ℕ) (lower : 9≤k) (upper : k≤51) (beginning : starts[k-9]?.getD 0≤q) (last : q≤1417710523) :
      ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card=k ∧ (∑ p ∈ s,p^4)=240*q+k := by
    by_cases j : k≤13
    · exact a k q lower j beginning last
    by_cases l : k≤19
    · exact b k q (by omega) l beginning last
    by_cases m : k≤31
    · exact c k q (by omega) m beginning last
    · exact d k q (by omega) upper beginning last
  intro r q _
  change 0 < widths[r]?.getD 0 → widths[r]?.getD 0 ≤ q → 240*q+r ≤ 340250525752 → _
  intro positive lower upper
  cases hw : widths[r]? with
  | none => simp [hw] at positive
  | some w =>
    simp only [hw,Option.getD_some] at positive lower
    have mem : (w,r) ∈ widths.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hw
    have ch : picks w r := of_decide_eq_true (List.all_eq_true.mp schedule (w,r) mem)
    let k := (choose r).1
    let e := (choose r).2
    change w=0 ∨ (9≤k ∧ k≤51 ∧ e ∈ ([0,16,81,97,625,641,706,722] : List ℕ) ∧
      (k+e)%240=r ∧ w=starts[k-9]?.getD 0+(k+e)/240) at ch
    obtain ⟨small,big,allowed,modulus,start⟩ := ch.resolve_left (Nat.ne_of_gt positive)
    have base := bank k (q-(k+e)/240) small big (by omega) (by omega)
    have eq : 240*q+r = 240*(q-(k+e)/240)+k+e := by omega
    exact eq.symm ▸ addSmall k (q-(k+e)/240) e allowed base

end OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H1_R1
