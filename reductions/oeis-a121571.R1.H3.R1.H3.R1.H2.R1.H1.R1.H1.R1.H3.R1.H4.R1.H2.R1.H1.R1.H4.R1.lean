import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := ∀ q : ℕ, 956937415 ≤ q → q < 957983797 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 957983797 ≤ q → q < 959030179 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 q lower upper
  by_cases inside1 : q < 957983797
  · exact h1 q (by omega) inside1
  exact h2 q (by omega) upper

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
