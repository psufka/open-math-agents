import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
open private inputRows8869To15472 outputRows8869To15472 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2

private def inputRows12197To15472 : List ℕ := inputRows8869To15472.drop 3328
private def outputRows12197To15472 : List ℕ := outputRows8869To15472.drop 1104

def H1 : Prop := (inputRows12197To15472.take 1664).flatMap page36Rank3Emit = outputRows12197To15472.take 448
def H2 : Prop := (inputRows12197To15472.drop 1664).flatMap page36Rank3Emit = outputRows12197To15472.drop 448

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows12197To15472.flatMap page36Rank3Emit = outputRows12197To15472
  calc
    _ = (inputRows12197To15472.take 1664 ++ inputRows12197To15472.drop 1664).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 1664 inputRows12197To15472).symm
    _ = outputRows12197To15472.take 448 ++ outputRows12197To15472.drop 448 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 448 outputRows12197To15472

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
