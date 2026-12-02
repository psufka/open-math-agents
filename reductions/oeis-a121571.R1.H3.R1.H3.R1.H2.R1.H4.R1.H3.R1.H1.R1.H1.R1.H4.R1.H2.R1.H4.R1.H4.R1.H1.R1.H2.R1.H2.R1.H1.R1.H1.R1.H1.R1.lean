import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
open private seeded seedRange0To1 maskRange0To1 upperWeights in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1

def H1 : Prop := ∀ i < 8192, maskRange0To1.testBit i = seeded 252835315 3 seedRange0To1 upperWeights (1048510464+i-795740684)
def H2 : Prop := ∀ i, 8192 ≤ i → i < 65536 → maskRange0To1.testBit i = seeded 252835315 3 seedRange0To1 upperWeights (1048510464+i-795740684)

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro early late i inside
  by_cases small : i < 8192
  · exact early i small
  · exact late i (Nat.le_of_not_gt small) inside

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
