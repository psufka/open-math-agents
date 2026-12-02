import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private inputRows9253To9637 outputRows9253To9637 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2

private def inputRows9381To9637 : List ℕ := inputRows9253To9637.drop 128
private def outputRows9381To9637 : List ℕ := outputRows9253To9637.drop 105

def H1 : Prop := (inputRows9381To9637.take 128).flatMap page36Rank3Emit = outputRows9381To9637.take 4
def H2 : Prop := (inputRows9381To9637.drop 128).flatMap page36Rank3Emit = outputRows9381To9637.drop 4

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows9381To9637.flatMap page36Rank3Emit = outputRows9381To9637
  calc
    _ = (inputRows9381To9637.take 128 ++ inputRows9381To9637.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows9381To9637).symm
    _ = outputRows9381To9637.take 4 ++ outputRows9381To9637.drop 4 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 4 outputRows9381To9637

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
