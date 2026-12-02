import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
open private inputRows8869To12197 outputRows8869To12197 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2

private def inputRows10533To12197 : List ℕ := inputRows8869To12197.drop 1664
private def outputRows10533To12197 : List ℕ := outputRows8869To12197.drop 548

def H1 : Prop := (inputRows10533To12197.take 768).flatMap page36Rank3Emit = outputRows10533To12197.take 222
def H2 : Prop := (inputRows10533To12197.drop 768).flatMap page36Rank3Emit = outputRows10533To12197.drop 222

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows10533To12197.flatMap page36Rank3Emit = outputRows10533To12197
  calc
    _ = (inputRows10533To12197.take 768 ++ inputRows10533To12197.drop 768).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 768 inputRows10533To12197).symm
    _ = outputRows10533To12197.take 222 ++ outputRows10533To12197.drop 222 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 222 outputRows10533To12197

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
