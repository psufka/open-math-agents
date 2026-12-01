import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 866452480 ≤ q → q < 868220928 →
  (OMA.S_oeis_a121571.Rep (240*q+85) ↔ (let v (i : ℕ) := ((#[ 7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673] : Array ℕ)[i]?.getD 0)^4/240; ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 119 ∧ v i+v j+v k+v l = q))

def H2 : Prop := ((range 1768448).filter (fun i => ¬ (fun q : ℕ => (let v (i : ℕ) := ((#[ 7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673] : Array ℕ)[i]?.getD 0)^4/240; ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 119 ∧ v i+v j+v k+v l = q)) (866452480+i))).card = 1758050

set_option maxRecDepth 12000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro physical count
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4
  refine (congrArg Finset.card ?_).trans count
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨inside,notRepresented⟩
    have endI := Finset.mem_range.mp inside
    exact ⟨inside,(physical _ (by omega) (by omega)).not.mp notRepresented⟩
  · rintro ⟨inside,no⟩
    have endI := Finset.mem_range.mp inside
    exact ⟨inside,(physical _ (by omega) (by omega)).not.mpr no⟩

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
