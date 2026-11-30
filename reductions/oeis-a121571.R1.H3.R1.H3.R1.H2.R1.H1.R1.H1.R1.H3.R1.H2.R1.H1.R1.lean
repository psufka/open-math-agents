import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop := ∀ q : ℕ, 919197456 ≤ q → q < 920246032 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 920246032 ≤ q → q < 921294608 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro first rest q lower upper
  by_cases within : q < 920246032
  · exact first q lower within
  · exact rest q (by omega) upper

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
