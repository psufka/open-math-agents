import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop := ∀ q : ℕ, 1233125376 ≤ q → q < 1395654656 → OMA.S_oeis_a121571.Rep (240*q+85)

def H2 : Prop := ∀ q : ℕ, 1395654656 ≤ q → q < 1396703232 → OMA.S_oeis_a121571.Rep (240*q+85)

section Proof
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro left right
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3
  refine (congrArg Finset.card ?_).trans Finset.card_empty
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
  rintro ⟨inside,absent⟩
  by_cases boundary : 1233125376+i < 1395654656
  · exact absent (left _ (by omega) boundary)
  · exact absent (right _ (by omega) (by omega))
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
