import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop := ∀ q : ℕ, 928634640 ≤ q → q < 929683216 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 929683216 ≤ q → q < 930731792 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 930731792 ≤ q → q < 931780368 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 q lower upper
  by_cases inside1 : q < 929683216
  · exact h1 q (by omega) inside1
  by_cases inside2 : q < 930731792
  · exact h2 q (by omega) inside2
  exact h3 q (by omega) upper

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
