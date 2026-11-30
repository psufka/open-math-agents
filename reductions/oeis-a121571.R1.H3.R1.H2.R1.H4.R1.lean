import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 634189538).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (60 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 533815160

def H2 : Prop := ((Finset.range 686591391).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (61 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 583362572

def H3 : Prop := ((Finset.range 748523339).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (62 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 636636358

def H4 : Prop := (((Finset.range 813366323).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (63 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 693809638) ∧ (((Finset.range 887161744).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (64 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 755107796)

private theorem five_counts (F : ℕ → ℕ → ℕ)
    (h60 : F 60 634189538 = 533815160)
    (h61 : F 61 686591391 = 583362572)
    (h62 : F 62 748523339 = 636636358)
    (h63 : F 63 813366323 = 693809638)
    (h64 : F 64 887161744 = 755107796) :
    (∑ j ∈ Finset.range 5, F (52+(8+j)) (([285062583,319670158,349593503,388418762,429052610,471967726,515902763,575740684,634189538,686591391,748523339,813366323,887161744] : List ℕ)[8+j]?.getD 0)) =
      3202731524 := by
  calc
    _ = F 60 634189538 + F 61 686591391 + F 62 748523339 + F 63 813366323 + F 64 887161744 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] <;> rfl
    _ = 3202731524 := by rw [h60,h61,h62,h63,h64]

set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H4 := by
  classical
  intro h60 h61 h62 hs
  let F (k n : ℕ) := ((Finset.range n).filter (fun q =>
    ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime),
        s.card = k ∧ (∑ p ∈ s, p^4/240) = q))).card
  exact five_counts F h60 h61 h62 hs.1 hs.2

end OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1
