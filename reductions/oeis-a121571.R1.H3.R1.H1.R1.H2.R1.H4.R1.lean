import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := (∑ r ∈ Finset.range 240,
  ((Finset.range (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,157569653,173773468] : List ℕ)[r]?.getD 0)).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card) = 286362908

def H2 : Prop := (∑ r ∈ Finset.range 240,
  ((Finset.range (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,193047592,212128782] : List ℕ)[r]?.getD 0)).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card) = 353391264

def H3 : Prop := (∑ r ∈ Finset.range 240,
  ((Finset.range (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,236760139,260055827] : List ℕ)[r]?.getD 0)).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card) = 433084961

section Proof

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3
  let w0 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,157569653,173773468,193047592,212128782,236760139,260055827] : List ℕ)[r]?.getD 0
  let w1 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,157569653,173773468] : List ℕ)[r]?.getD 0
  let w2 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,193047592,212128782] : List ℕ)[r]?.getD 0
  let w3 (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,236760139,260055827] : List ℕ)[r]?.getD 0
  let C (r n : ℕ) := ((range n).filter (fun q => 240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  have zero (r : ℕ) : C r 0 = 0 := by simp [C]
  have partition : (List.range 240).all (fun r => decide ((w0 r = w1 r ∧ w2 r = 0 ∧ w3 r = 0) ∨ (w1 r = 0 ∧ w0 r = w2 r ∧ w3 r = 0) ∨ (w1 r = 0 ∧ w2 r = 0 ∧ w0 r = w3 r))) = true := by
    decide +kernel
  change (∑ r ∈ range 240, C r (w1 r)) = 286362908 at h1
  change (∑ r ∈ range 240, C r (w2 r)) = 353391264 at h2
  change (∑ r ∈ range 240, C r (w3 r)) = 433084961 at h3
  change (∑ r ∈ range 240, C r (w0 r)) = 1072839133
  calc
    _ = ∑ r ∈ range 240, (C r (w1 r) + C r (w2 r) + C r (w3 r)) := by
      apply sum_congr rfl
      intro r hr
      have atRow := of_decide_eq_true (List.all_eq_true.mp partition r
        (List.mem_range.mpr (Finset.mem_range.mp hr)))
      rcases atRow with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · simp only [e1, e2, e3, zero, Nat.add_zero, Nat.zero_add]
      · simp only [e1, e2, e3, zero, Nat.add_zero, Nat.zero_add]
      · simp only [e1, e2, e3, zero, Nat.add_zero, Nat.zero_add]
    _ = 1072839133 := by
      rw [sum_add_distrib, sum_add_distrib, h1, h2, h3]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H1_R1_H2_R1_H4_R1
