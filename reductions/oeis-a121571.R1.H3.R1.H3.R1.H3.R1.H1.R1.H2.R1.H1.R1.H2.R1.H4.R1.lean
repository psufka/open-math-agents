import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 893386752 ≤ q → q<897581056 → (OMA.S_oeis_a121571.Rep (240*q+85) ↔ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ)) q)

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ)) (893386752+i))).card = 4168603

section Proof
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro classified counted
  unfold H2 at counted
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4
  refine (congrArg Finset.card ?_).trans counted
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases inside : i<4194304
  · simp only [inside,true_and]
    exact (classified (893386752+i) (by omega) (by omega)).not
  · simp only [inside,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
