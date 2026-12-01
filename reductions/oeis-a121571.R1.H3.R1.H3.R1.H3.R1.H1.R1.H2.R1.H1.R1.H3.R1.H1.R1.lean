import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 897581056 ≤ q → q<901775360 → (OMA.S_oeis_a121571.Rep (240*q+85) ↔ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([899243171,898544324,899949142,900865922,900905002,898463183,900546992,901559380,901353761,897666570,900549567,899171125,899996056,900575943,901400874,898967795,898241049] : List ℕ)) q)

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([899243171,898544324,899949142,900865922,900905002,898463183,900546992,901559380,901353761,897666570,900549567,899171125,899996056,900575943,901400874,898967795,898241049] : List ℕ)) (897581056+i))).card = 4169524

section Proof
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro classified counted
  unfold H2 at counted
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1
  refine (congrArg Finset.card ?_).trans counted
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases inside : i<4194304
  · simp only [inside,true_and]
    exact (classified (897581056+i) (by omega) (by omega)).not
  · simp only [inside,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
