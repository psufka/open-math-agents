import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := ∀ q : ℕ, 902420240 ≤ q → q < 903533850 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 903533850 ≤ q → q < 905052207 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 905052207 ≤ q → q < 907372098 → OMA.S_oeis_a121571.Rep (240*q+81)

def H4 : Prop := ∀ q : ℕ, 907372098 ≤ q → q < 919197456 → OMA.S_oeis_a121571.Rep (240*q+81)

section Proof
set_option maxRecDepth 15000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro p1 p2 p3 p4 q lo hi
  by_cases fence1 : q < 903533850
  · exact p1 q (by omega) fence1
  by_cases fence2 : q < 905052207
  · exact p2 q (by omega) fence2
  by_cases fence3 : q < 907372098
  · exact p3 q (by omega) fence3
  exact p4 q (by omega) hi
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
