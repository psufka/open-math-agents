import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop := ∀ q : ℕ, 1198651254 ≤ q → q < 1202845558 → OMA.S_oeis_a121571.Rep (240*q+88)

def H2 : Prop := ∀ q : ℕ, 1202845558 ≤ q → q < 1207039862 → OMA.S_oeis_a121571.Rep (240*q+88)

def H3 : Prop := ∀ q : ℕ, 1207039862 ≤ q → q < 1211234166 → OMA.S_oeis_a121571.Rep (240*q+88)

def H4 : Prop := ∀ q : ℕ, 1211234166 ≤ q → q < 1215428470 → OMA.S_oeis_a121571.Rep (240*q+88)

section Proof
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 q lo hi
  by_cases t1 : q < 1202845558
  · exact h1 q (lo) t1
  by_cases t2 : q < 1207039862
  · exact h2 q (by omega) t2
  by_cases t3 : q < 1211234166
  · exact h3 q (by omega) t3
  exact h4 q (by omega) hi
end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
