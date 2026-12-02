import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
open private inputRows2341To15472 outputRows2341To15472 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2

private def inputRows8869To15472 : List ℕ := inputRows2341To15472.drop 6528
private def outputRows8869To15472 : List ℕ := outputRows2341To15472.drop 3217

def H1 : Prop := (inputRows8869To15472.take 3328).flatMap page36Rank3Emit = outputRows8869To15472.take 1104
def H2 : Prop := (inputRows8869To15472.drop 3328).flatMap page36Rank3Emit = outputRows8869To15472.drop 1104

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows8869To15472.flatMap page36Rank3Emit = outputRows8869To15472
  calc
    _ = (inputRows8869To15472.take 3328 ++ inputRows8869To15472.drop 3328).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 3328 inputRows8869To15472).symm
    _ = outputRows8869To15472.take 1104 ++ outputRows8869To15472.drop 1104 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 1104 outputRows8869To15472

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
