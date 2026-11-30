import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop := ∀ q : ℕ, 1181874038 ≤ q → q < 1198651254 → OMA.S_oeis_a121571.Rep (240*q+88)

def H2 : Prop := ∀ q : ℕ, 1198651254 ≤ q → q < 1215428470 → OMA.S_oeis_a121571.Rep (240*q+88)

def H3 : Prop := ∀ q : ℕ, 1215428470 ≤ q → q < 1232205686 → OMA.S_oeis_a121571.Rep (240*q+88)

section Proof
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 q lo hi
  by_cases t1 : q < 1198651254
  · exact h1 q (lo) t1
  by_cases t2 : q < 1215428470
  · exact h2 q (by omega) t2
  exact h3 q (by omega) hi
end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
