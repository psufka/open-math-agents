import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
def H1 : Prop := ∀ q : ℕ, 906614544 ≤ q → q < 907663120 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 907663120 ≤ q → q < 908711696 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 908711696 ≤ q → q < 909760272 → OMA.S_oeis_a121571.Rep (240*q+81)

def H4 : Prop := ∀ q : ℕ, 909760272 ≤ q → q < 910808848 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 q lo hi
  by_cases p1 : q < 907663120
  · exact h1 q lo p1
  by_cases p2 : q < 908711696
  · exact h2 q (by omega) p2
  by_cases p3 : q < 909760272
  · exact h3 q (by omega) p3
  exact h4 q (by omega) hi
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
