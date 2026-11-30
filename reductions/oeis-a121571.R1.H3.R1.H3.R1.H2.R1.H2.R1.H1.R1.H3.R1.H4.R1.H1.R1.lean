import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop := ∀ q, 979607153 ≤ q → q < 987995761 → OMA.S_oeis_a121571.Rep (240*q+82)

def H2 : Prop := ∀ q, 987995761 ≤ q → q < 996384369 → OMA.S_oeis_a121571.Rep (240*q+82)

def H3 : Prop := ∀ q, 996384369 ≤ q → q < 1004772977 → OMA.S_oeis_a121571.Rep (240*q+82)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro first second third q lo hi
  by_cases a : q < 987995761
  · exact first q lo a
  by_cases b : q < 996384369
  · exact second q (by omega) b
  exact third q (by omega) hi

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
