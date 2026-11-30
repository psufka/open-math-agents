import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop := ∀ q : ℕ, 954757453 ≤ q → q < 954844651 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 954844651 ≤ q → q < 955891033 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 955891033 ≤ q → q < 956937415 → OMA.S_oeis_a121571.Rep (240*q+81)

def H4 : Prop := ∀ q : ℕ, 956937415 ≤ q → q < 959030179 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 q lower upper
  by_cases inside1 : q < 954844651
  · exact h1 q (by omega) inside1
  by_cases inside2 : q < 955891033
  · exact h2 q (by omega) inside2
  by_cases inside3 : q < 956937415
  · exact h3 q (by omega) inside3
  exact h4 q (by omega) upper

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
