import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1

def H1 : Prop := ∀ q : ℕ, 1249902592≤q → q<1258293699 → OMA.S_oeis_a121571.Rep (240*q+84)

def H2 : Prop := ∀ q : ℕ, 1258293699≤q → q<1266684806 → OMA.S_oeis_a121571.Rep (240*q+84)

def H3 : Prop := ∀ q : ℕ, 1266684806≤q → q<1275075913 → OMA.S_oeis_a121571.Rep (240*q+84)

def H4 : Prop := ∀ q : ℕ, 1275075913≤q → q<1283467020 → OMA.S_oeis_a121571.Rep (240*q+84)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro a b c d q lower upper
  by_cases first : q < 1258293699
  · exact a q lower first
  by_cases second : q < 1266684806
  · exact b q (by omega) second
  by_cases third : q < 1275075913
  · exact c q (by omega) third
  exact d q (by omega) upper

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1
