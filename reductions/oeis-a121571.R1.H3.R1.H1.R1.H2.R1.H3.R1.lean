import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := (∑ r ∈ Finset.range 240,
  ((Finset.range (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32780888,37857618,44290458,49691317] : List ℕ)[r]?.getD 0)).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card) = 131753781

def H2 : Prop := (∑ r ∈ Finset.range 240,
  ((Finset.range (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56339088,64391427,71868275,80808448] : List ℕ)[r]?.getD 0)).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card) = 225086669

def H3 : Prop := (∑ r ∈ Finset.range 240,
  ((Finset.range (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,92653252,101717604,114915152,127645398] : List ℕ)[r]?.getD 0)).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card) = 367660044

def H4 : Prop := (∑ r ∈ Finset.range 240,
  ((Finset.range (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,143300398] : List ℕ)[r]?.getD 0)).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card) = 121428572

section Proof

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 h4
  let w0 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32780888,37857618,44290458,49691317,56339088,64391427,71868275,80808448,92653252,101717604,114915152,127645398,143300398] : List ℕ)[r]?.getD 0
  let w1 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32780888,37857618,44290458,49691317] : List ℕ)[r]?.getD 0
  let w2 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56339088,64391427,71868275,80808448] : List ℕ)[r]?.getD 0
  let w3 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,92653252,101717604,114915152,127645398] : List ℕ)[r]?.getD 0
  let w4 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,143300398] : List ℕ)[r]?.getD 0
  let C (r n : ℕ) := ((range n).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  have zero (r : ℕ) : C r 0 = 0 := by simp [C]
  have partition : (List.range 240).all (fun r => decide ((w0 r = w1 r ∧ w2 r = 0 ∧ w3 r = 0 ∧ w4 r = 0) ∨ (w1 r = 0 ∧ w0 r = w2 r ∧ w3 r = 0 ∧ w4 r = 0) ∨ (w1 r = 0 ∧ w2 r = 0 ∧ w0 r = w3 r ∧ w4 r = 0) ∨ (w1 r = 0 ∧ w2 r = 0 ∧ w3 r = 0 ∧ w0 r = w4 r))) = true := by
    decide +kernel
  change (∑ r ∈ range 240, C r (w1 r)) = 131753781 at h1
  change (∑ r ∈ range 240, C r (w2 r)) = 225086669 at h2
  change (∑ r ∈ range 240, C r (w3 r)) = 367660044 at h3
  change (∑ r ∈ range 240, C r (w4 r)) = 121428572 at h4
  change (∑ r ∈ range 240, C r (w0 r)) = 845929066
  calc
    _ = ∑ r ∈ range 240, (C r (w1 r) + C r (w2 r) + C r (w3 r) + C r (w4 r)) := by
      apply sum_congr rfl
      intro r hr
      have atRow := of_decide_eq_true (List.all_eq_true.mp partition r
        (List.mem_range.mpr (Finset.mem_range.mp hr)))
      rcases atRow with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · simp only [e1, e2, e3, e4, zero, Nat.add_zero, Nat.zero_add]
      · simp only [e1, e2, e3, e4, zero, Nat.add_zero, Nat.zero_add]
      · simp only [e1, e2, e3, e4, zero, Nat.add_zero, Nat.zero_add]
      · simp only [e1, e2, e3, e4, zero, Nat.add_zero, Nat.zero_add]
    _ = 845929066 := by
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h1, h2, h3, h4]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1_H3_R1
