import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 813366323).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (63 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 693809638

def H2 : Prop := ((Finset.range 887161744).filter (fun q => ¬ (∃ s ⊆ (Finset.range 764).filter (fun p => 7 ≤ p ∧ p.Prime), s.card = (64 : ℕ) ∧ (∑ p ∈ s, p^4/240) = q))).card = 755107796

set_option maxRecDepth 6000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1.H4 := by
  classical
  intro h63 h64
  exact ⟨h63,h64⟩

end OMA.R_oeis_a121571_R1_H3_R1_H2_R1_H4_R1_H4_R1
