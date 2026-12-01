import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 905969664 ≤ q → q<910163968 → (OMA.S_oeis_a121571.Rep (240*q+85) ↔ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([907990146,906638290,908043108,906617515,908844892,906625013,908592004,909829801,906669837,907105354,910133687,909552834,909988351,908748880,909434840,906327536,910153698,906466507,909349504,907971062,908622758,907244316,908069247,907040986,907283396,906479442,909362439,909907210] : List ℕ)) q)

def H2 : Prop := ((range 4194304).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ∨ q ∈ ([907990146,906638290,908043108,906617515,908844892,906625013,908592004,909829801,906669837,907105354,910133687,909552834,909988351,908748880,909434840,906327536,910153698,906466507,909349504,907971062,908622758,907244316,908069247,907040986,907283396,906479442,909362439,909907210] : List ℕ)) (905969664+i))).card = 4167226

section Proof
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro classified counted
  unfold H2 at counted
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3
  refine (congrArg Finset.card ?_).trans counted
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases inside : i<4194304
  · simp only [inside,true_and]
    exact (classified (905969664+i) (by omega) (by omega)).not
  · simp only [inside,false_and]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
