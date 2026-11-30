import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop := ∀ q, 979607153 ≤ q → q < 1004772977 → OMA.S_oeis_a121571.Rep (240*q+82)

def H2 : Prop := ∀ q, 1004772977 ≤ q → q < 1029938801 → OMA.S_oeis_a121571.Rep (240*q+82)

def H3 : Prop := ∀ q, 1029938801 ≤ q → q < 1055104625 → OMA.S_oeis_a121571.Rep (240*q+82)

def H4 : Prop := ∀ q, 1055104625 ≤ q → q < 1072227193 → OMA.S_oeis_a121571.Rep (240*q+82)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro a b c d q lo hi
  by_cases first : q < 1004772977
  · exact a q lo first
  by_cases second : q < 1029938801
  · exact b q (by omega) second
  by_cases third : q < 1055104625
  · exact c q (by omega) third
  exact d q (by omega) hi

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
