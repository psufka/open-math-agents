import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop := ∀ q : ℕ, 938071824 ≤ q → q < 939120400 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 939120400 ≤ q → q < 940168976 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 940168976 ≤ q → q < 941217552 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 q lower upper
  by_cases inside1 : q < 939120400
  · exact h1 q (by omega) inside1
  by_cases inside2 : q < 940168976
  · exact h2 q (by omega) inside2
  exact h3 q (by omega) upper

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
