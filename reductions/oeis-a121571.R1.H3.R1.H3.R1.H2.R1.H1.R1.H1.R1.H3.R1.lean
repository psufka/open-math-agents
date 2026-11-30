import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop := ∀ q : ℕ, 902420240 ≤ q → q < 919197456 → OMA.S_oeis_a121571.Rep (240*q+81)

def H2 : Prop := ∀ q : ℕ, 919197456 ≤ q → q < 935974672 → OMA.S_oeis_a121571.Rep (240*q+81)

def H3 : Prop := ∀ q : ℕ, 935974672 ≤ q → q < 952751888 → OMA.S_oeis_a121571.Rep (240*q+81)

def H4 : Prop := ∀ q : ℕ, 952751888 ≤ q → q < 976818672 → OMA.S_oeis_a121571.Rep (240*q+81)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro left mid1 mid2 right q lo hi
  by_cases h1 : q < 919197456
  · exact left q lo h1
  by_cases h2 : q < 935974672
  · exact mid1 q (by omega) h2
  by_cases h3 : q < 952751888
  · exact mid2 q (by omega) h3
  · exact right q (by omega) hi

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
