import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop := ∀ q : ℕ, 1396704256≤q → q<1396705280 → OMA.S_oeis_a121571.Rep (240*q+85)

def H2 : Prop := ∀ q : ℕ, 1396705280≤q → q<1396720640 → OMA.S_oeis_a121571.Rep (240*q+85)

section Proof
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro fst snd q lower upper
  by_cases early : q<1396705280
  · exact fst q lower early
  · exact snd q (by omega) upper
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
