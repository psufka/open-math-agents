import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

/-- The count before the established contiguous coverage band. -/
def H1 : Prop := ((range 1072227193).filter (fun q => ¬ Rep (240*q+82))).card = 890916797

/-- The remaining quotients are represented. -/
def H2 : Prop := ∀ q, 1072227193 ≤ q → q < 1417710524 → Rep (240*q+82)

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1.H2 := by
  classical
  intro count tail
  change ((range (340250525752/240+1)).filter (fun q =>
    240*q+82 ≤ 340250525752 ∧ 0 < 240*q+82 ∧ ¬ Rep (240*q+82))).card = 890916797
  have same :
      ((range (340250525752/240+1)).filter (fun q =>
        240*q+82 ≤ 340250525752 ∧ 0 < 240*q+82 ∧ ¬ Rep (240*q+82))) =
      ((range 1072227193).filter (fun q => ¬ Rep (240*q+82))) := by
    ext q
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨bounded, _, _, missing⟩
      refine ⟨?_, missing⟩
      by_contra high
      exact missing (tail q (by omega) (by omega))
    · rintro ⟨lo, missing⟩
      exact ⟨by omega, by omega, by omega, missing⟩
  rw [same]
  exact count

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1
