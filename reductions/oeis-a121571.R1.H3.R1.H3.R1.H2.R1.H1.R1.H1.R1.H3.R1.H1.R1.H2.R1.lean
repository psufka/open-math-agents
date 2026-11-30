import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop := ∀ q : ℕ, 903533850 ≤ q → q < 904210366 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 904210366 ≤ q → q < 905052207 → OMA.S_oeis_a121571.Rep (240*q+81)

section Proof
set_option maxRecDepth 15000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro p1 p2 q lo hi
  by_cases fence1 : q < 904210366
  · exact p1 q (by omega) fence1
  exact p2 q (by omega) hi
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
