import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ∀ q<4194304, OMA.S_oeis_a121571.Rep (240*q+87) ↔ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 179).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) q

def H2 : Prop := ((range 4194304).filter (fun q => ¬ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 179).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=6 ∧ (∑ p ∈ s, p^4/240)=q) (0+q))).card = 3164031

section Proof
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro represent tally
  unfold H2 at tally
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1
  refine (congrArg Finset.card ?_).trans tally
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter,Finset.mem_range,Nat.zero_add]
  by_cases inside : q < 4194304
  · simp only [inside,true_and]
    exact not_congr (represent q inside)
  · simp only [inside,false_and]
end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
