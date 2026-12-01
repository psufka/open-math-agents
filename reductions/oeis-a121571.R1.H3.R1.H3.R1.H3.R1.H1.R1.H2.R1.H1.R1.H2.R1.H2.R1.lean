import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 884998144 ≤ q → q<889192448 → (OMA.S_oeis_a121571.Rep (240*q+85) ↔ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([885397612,886222543,889105540,885194282,886797022,887284861] : List ℕ)) q)

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([885397612,886222543,889105540,885194282,886797022,887284861] : List ℕ)) (884998144+i))).card = 4168628

section Proof
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro classified counted
  unfold H2 at counted
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
  refine (congrArg Finset.card ?_).trans counted
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases inside : i<4194304
  · simp only [inside,true_and]
    exact (classified (884998144+i) (by omega) (by omega)).not
  · simp only [inside,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
