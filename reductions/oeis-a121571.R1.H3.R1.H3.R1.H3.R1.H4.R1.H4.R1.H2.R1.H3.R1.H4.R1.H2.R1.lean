import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1

def H1 : Prop := ∀ q : ℕ, 1350694774 ≤ q → q<1350956918 → OMA.S_oeis_a121571.Rep (240*q+88)

def H2 : Prop := ∀ q : ℕ, 1350956918 ≤ q → q<1351219062 → OMA.S_oeis_a121571.Rep (240*q+88)

def H3 : Prop := ∀ q : ℕ, 1351219062 ≤ q → q<1351481206 → OMA.S_oeis_a121571.Rep (240*q+88)

def H4 : Prop := ∀ q : ℕ, 1351481206 ≤ q → q<1351743350 → OMA.S_oeis_a121571.Rep (240*q+88)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro a b c d q lo hi
  by_cases first : q<1350956918
  · exact a q lo first
  by_cases second : q<1351219062
  · exact b q (by omega) second
  by_cases third : q<1351481206
  · exact c q (by omega) third
  exact d q (by omega) hi
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
