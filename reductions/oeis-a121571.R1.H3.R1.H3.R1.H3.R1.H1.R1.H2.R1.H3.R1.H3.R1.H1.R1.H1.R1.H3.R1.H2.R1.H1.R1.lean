import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private inputRows8869To15472 outputRows8869To15472 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1

private def inputRows8869To12197 : List ℕ := inputRows8869To15472.take 3328
private def outputRows8869To12197 : List ℕ := outputRows8869To15472.take 1104

def H1 : Prop := (inputRows8869To12197.take 1664).flatMap page36Rank3Emit = outputRows8869To12197.take 548
def H2 : Prop := (inputRows8869To12197.drop 1664).flatMap page36Rank3Emit = outputRows8869To12197.drop 548

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows8869To12197.flatMap page36Rank3Emit = outputRows8869To12197
  calc
    _ = (inputRows8869To12197.take 1664 ++ inputRows8869To12197.drop 1664).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 1664 inputRows8869To12197).symm
    _ = outputRows8869To12197.take 548 ++ outputRows8869To12197.drop 548 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 548 outputRows8869To12197

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
