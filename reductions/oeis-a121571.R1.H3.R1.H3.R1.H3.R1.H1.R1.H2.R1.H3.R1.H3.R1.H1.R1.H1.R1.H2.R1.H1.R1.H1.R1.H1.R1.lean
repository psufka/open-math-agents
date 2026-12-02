import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open private inputRows0To107 outputRows0To107 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1

private def inputRows0To37 : List ℕ := inputRows0To107.take 37
private def outputRows0To37 : List ℕ := outputRows0To107.take 475

def H1 : Prop := (inputRows0To37.take 9).flatMap page36Rank3Emit = outputRows0To37.take 142
def H2 : Prop := (inputRows0To37.drop 9).flatMap page36Rank3Emit = outputRows0To37.drop 142

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows0To37.flatMap page36Rank3Emit = outputRows0To37
  calc
    _ = (inputRows0To37.take 9 ++ inputRows0To37.drop 9).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 9 inputRows0To37).symm
    _ = outputRows0To37.take 142 ++ outputRows0To37.drop 142 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 142 outputRows0To37

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
