import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 1396703232 ≤ q → q < 1396704256 → OMA.S_oeis_a121571.Rep (240*q+85)

def H2 : Prop := ∀ q : ℕ, 1396704256 ≤ q → q < 1400062574 → OMA.S_oeis_a121571.Rep (240*q+85)

section Proof
private theorem zeroWindow (R : ℕ → Prop) [DecidablePred fun q => ¬ R q]
    (first length : ℕ) (filled : ∀ q, first ≤ q → q < first+length → R q) :
    ((range length).filter (fun i => ¬ R (first+i))).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
  exact fun h => h.2 (filled (first+i) (by omega) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro a b
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4
  apply zeroWindow (fun q => OMA.S_oeis_a121571.Rep (240*q+85))
  intro q lo hi
  by_cases h : q < 1396704256
  · exact a q lo h
  · exact b q (by omega) (by omega)
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
