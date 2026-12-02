import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
open private inputRows8869To10533 outputRows8869To10533 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1

private def inputRows8869To9637 : List ℕ := inputRows8869To10533.take 768
private def outputRows8869To9637 : List ℕ := outputRows8869To10533.take 271

def H1 : Prop := (inputRows8869To9637.take 384).flatMap page36Rank3Emit = outputRows8869To9637.take 109
def H2 : Prop := (inputRows8869To9637.drop 384).flatMap page36Rank3Emit = outputRows8869To9637.drop 109

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows8869To9637.flatMap page36Rank3Emit = outputRows8869To9637
  calc
    _ = (inputRows8869To9637.take 384 ++ inputRows8869To9637.drop 384).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 384 inputRows8869To9637).symm
    _ = outputRows8869To9637.take 109 ++ outputRows8869To9637.drop 109 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 109 outputRows8869To9637

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
