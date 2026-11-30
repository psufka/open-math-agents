import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 1140850688≤q → q<1174405120 → OMA.S_oeis_a121571.Rep (240*q+84)

def H2 : Prop := ∀ q : ℕ, 1174405120≤q → q<1207959552 → OMA.S_oeis_a121571.Rep (240*q+84)

def H3 : Prop := ∀ q : ℕ, 1207959552≤q → q<1249902592 → OMA.S_oeis_a121571.Rep (240*q+84)

def H4 : Prop := ∀ q : ℕ, 1249902592≤q → q<1283467020 → OMA.S_oeis_a121571.Rep (240*q+84)

section Proof
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 q lo hi
  by_cases p1 : q<1174405120
  · exact h1 q (by omega) p1
  by_cases p2 : q<1207959552
  · exact h2 q (by omega) p2
  by_cases p3 : q<1249902592
  · exact h3 q (by omega) p3
  exact h4 q (by omega) hi
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
