import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

/-- Count the missing values in the lower counting window. -/
def H1 : Prop := ((range 716306294).filter (fun q => ¬ Rep (240*q+88))).card = 3034186

/-- The first group of translated seven-prime coverage windows. -/
def H2 : Prop := ∀ q, 716306294 ≤ q → q < 1047656310 → Rep (240*q+88)

/-- The middle group of translated seven-prime coverage windows. -/
def H3 : Prop := ∀ q, 1047656310 ≤ q → q < 1232205686 → Rep (240*q+88)

/-- The last group of translated seven-prime coverage windows. -/
def H4 : Prop := ∀ q, 1232205686 ≤ q → q < 1417710524 → Rep (240*q+88)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1.H4 := by
  classical
  intro tally first second third
  have tail (q : ℕ) (lo : 716306294 ≤ q) (hi : q < 1417710524) : Rep (240*q+88) := by
    by_cases a : q < 1047656310
    · exact first q lo a
    · by_cases b : q < 1232205686
      · exact second q (by omega) b
      · exact third q (by omega) hi
  change ((range (340250525752/240+1)).filter (fun q =>
    240*q+88 ≤ 340250525752 ∧ 0 < 240*q+88 ∧ ¬ Rep (240*q+88))).card = 3034186
  have same :
      ((range (340250525752/240+1)).filter (fun q =>
        240*q+88 ≤ 340250525752 ∧ 0 < 240*q+88 ∧ ¬ Rep (240*q+88))) =
      ((range 716306294).filter (fun q => ¬ Rep (240*q+88))) := by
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
  exact tally

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1
