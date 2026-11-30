import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop := ∀ q : ℕ, 1030879094≤q → q<1035073398 → OMA.S_oeis_a121571.Rep (240*q+88)

def H2 : Prop := ∀ q : ℕ, 1035073398≤q → q<1039267702 → OMA.S_oeis_a121571.Rep (240*q+88)

def H3 : Prop := ∀ q : ℕ, 1039267702≤q → q<1043462006 → OMA.S_oeis_a121571.Rep (240*q+88)

def H4 : Prop := ∀ q : ℕ, 1043462006≤q → q<1047656310 → OMA.S_oeis_a121571.Rep (240*q+88)

section Proof
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro a b c d q lo hi
  by_cases h1 : q<1035073398
  · exact a q lo h1
  by_cases h2 : q<1039267702
  · exact b q (by omega) h2
  by_cases h3 : q<1043462006
  · exact c q (by omega) h3
  · exact d q (by omega) hi
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1
