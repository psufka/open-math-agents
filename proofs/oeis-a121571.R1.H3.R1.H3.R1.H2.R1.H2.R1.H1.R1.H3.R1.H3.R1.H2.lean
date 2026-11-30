import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

open Finset

private def support : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,149,151,157,163,167,173,179,181,191,193,199,211,223,227,229,233,239,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,349,373,383,421}

set_option maxRecDepth 20000 in
private def valid : ∀ p ∈ support, p < 764 ∧ (7 ≤ p ∧ p.Prime) := by decide +kernel

private theorem covered : ∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 66 ∧ 240*949950439+66 = ∑ p ∈ s, p^4 := by
  refine ⟨support, ?_, by decide +kernel, by decide +kernel⟩
  intro p hp
  obtain ⟨range, prime⟩ := valid p hp
  exact mem_filter.mpr ⟨mem_range.mpr range,prime⟩

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := covered
