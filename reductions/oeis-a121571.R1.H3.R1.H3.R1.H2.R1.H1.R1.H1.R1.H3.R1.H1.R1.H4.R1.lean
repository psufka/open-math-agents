import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

def H1 : Prop := ∀ q : ℕ, 907372098 ≤ q → q < 908629902 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 908629902 ≤ q → q < 912192326 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 912192326 ≤ q → q < 919197456 → OMA.S_oeis_a121571.Rep (240*q+81)

section Proof
set_option maxRecDepth 15000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro p1 p2 p3 q lo hi
  by_cases fence1 : q < 908629902
  · exact p1 q (by omega) fence1
  by_cases fence2 : q < 912192326
  · exact p2 q (by omega) fence2
  exact p3 q (by omega) hi
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
