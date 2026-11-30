import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop := ∀ q : ℕ, 919197456 ≤ q → q < 923391760 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 923391760 ≤ q → q < 927586064 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 927586064 ≤ q → q < 931780368 → OMA.S_oeis_a121571.Rep (240*q+81)

def H4 : Prop := ∀ q : ℕ, 931780368 ≤ q → q < 935974672 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 q lo hi
  by_cases p1 : q < 923391760
  · exact h1 q lo p1
  by_cases p2 : q < 927586064
  · exact h2 q (by omega) p2
  by_cases p3 : q < 931780368
  · exact h3 q (by omega) p3
  exact h4 q (by omega) hi

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
