import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 901775360 ≤ q → q<905969664 → (OMA.S_oeis_a121571.Rep (240*q+85) ↔ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([903478024,903755293,904592193,903528816,905612625,903526371,902039721,904236758,904922718,905061689,903683247,905641576,901954385,905088065,904283871,903557125,902753171,905636168,901967320] : List ℕ)) q)

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([903478024,903755293,904592193,903528816,905612625,903526371,902039721,904236758,904922718,905061689,903683247,905641576,901954385,905088065,904283871,903557125,902753171,905636168,901967320] : List ℕ)) (901775360+i))).card = 4169351

section Proof
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro classified counted
  unfold H2 at counted
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2
  refine (congrArg Finset.card ?_).trans counted
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases inside : i<4194304
  · simp only [inside,true_and]
    exact (classified (901775360+i) (by omega) (by omega)).not
  · simp only [inside,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
