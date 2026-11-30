import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 634189538).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (60 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 533815160

def H2 : Prop := ((Finset.range 686591391).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (61 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 583362572

def H3 : Prop := ((Finset.range 748523339).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (62 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 636636358

def H4 : Prop := (((Finset.range 813366323).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (63 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 693809638) ∧ (((Finset.range 887161744).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (64 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 755107796)

set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H4 := by
  classical
  intro h60 h61 h62 hs
  obtain ⟨h63,h64⟩ := hs
  unfold OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H4
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  change 0 + ((Finset.range 634189538).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (60 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card + ((Finset.range 686591391).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (61 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card + ((Finset.range 748523339).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (62 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card + ((Finset.range 813366323).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (63 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card + ((Finset.range 887161744).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (64 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 3202731524
  change ((Finset.range 634189538).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (60 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 533815160 at h60
  change ((Finset.range 686591391).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (61 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 583362572 at h61
  change ((Finset.range 748523339).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (62 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 636636358 at h62
  rw [h60,h61,h62,h63,h64]

end OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1
