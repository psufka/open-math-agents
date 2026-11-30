import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop := ∀ q : ℕ, 1257371510 ≤ q → q<1257633654 → OMA.S_oeis_a121571.Rep (240*q+88)

def H2 : Prop := ∀ q : ℕ, 1257633654 ≤ q → q<1257895798 → OMA.S_oeis_a121571.Rep (240*q+88)

def H3 : Prop := ∀ q : ℕ, 1257895798 ≤ q → q<1258157942 → OMA.S_oeis_a121571.Rep (240*q+88)

def H4 : Prop := ∀ q : ℕ, 1258157942 ≤ q → q<1258420086 → OMA.S_oeis_a121571.Rep (240*q+88)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro a b c d q lo hi
  by_cases first : q<1257633654
  · exact a q lo first
  by_cases second : q<1257895798
  · exact b q (by omega) second
  by_cases third : q<1258157942
  · exact c q (by omega) third
  exact d q (by omega) hi
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
