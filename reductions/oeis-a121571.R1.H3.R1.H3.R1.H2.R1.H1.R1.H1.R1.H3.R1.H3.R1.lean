import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop := ∀ q : ℕ, 935974672 ≤ q → q < 940168976 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 940168976 ≤ q → q < 944363280 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 944363280 ≤ q → q < 948557584 → OMA.S_oeis_a121571.Rep (240*q+81)

def H4 : Prop := ∀ q : ℕ, 948557584 ≤ q → q < 952751888 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 q lo hi
  by_cases p1 : q < 940168976
  · exact h1 q lo p1
  by_cases p2 : q < 944363280
  · exact h2 q (by omega) p2
  by_cases p3 : q < 948557584
  · exact h3 q (by omega) p3
  exact h4 q (by omega) hi

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
