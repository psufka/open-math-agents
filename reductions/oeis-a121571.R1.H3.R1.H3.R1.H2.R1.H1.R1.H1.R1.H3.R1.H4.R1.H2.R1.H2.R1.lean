import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop := ∀ q : ℕ, 959030179 ≤ q → q < 960076561 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 960076561 ≤ q → q < 962169325 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 962169325 ≤ q → q < 963215707 → OMA.S_oeis_a121571.Rep (240*q+81)

def H4 : Prop := ∀ q : ℕ, 963215707 ≤ q → q < 965308470 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 q lower upper
  by_cases inside1 : q < 960076561
  · exact h1 q (by omega) inside1
  by_cases inside2 : q < 962169325
  · exact h2 q (by omega) inside2
  by_cases inside3 : q < 963215707
  · exact h3 q (by omega) inside3
  exact h4 q (by omega) upper

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
