import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private inputRows0To582 outputRows0To582 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1

private def inputRows0To107 : List ℕ := inputRows0To582.take 107
private def outputRows0To107 : List ℕ := outputRows0To582.take 1070

def H1 : Prop := (inputRows0To107.take 37).flatMap page36Rank3Emit = outputRows0To107.take 475
def H2 : Prop := (inputRows0To107.drop 37).flatMap page36Rank3Emit = outputRows0To107.drop 475

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows0To107.flatMap page36Rank3Emit = outputRows0To107
  calc
    _ = (inputRows0To107.take 37 ++ inputRows0To107.drop 37).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 37 inputRows0To107).symm
    _ = outputRows0To107.take 475 ++ outputRows0To107.drop 475 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 475 outputRows0To107

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
