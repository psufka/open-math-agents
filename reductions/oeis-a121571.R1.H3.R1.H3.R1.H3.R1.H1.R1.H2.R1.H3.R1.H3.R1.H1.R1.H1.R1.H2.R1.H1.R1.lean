import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private inputRows0To2341 outputRows0To2341 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1

private def inputRows0To582 : List ℕ := inputRows0To2341.take 582
private def outputRows0To582 : List ℕ := outputRows0To2341.take 2984

def H1 : Prop := (inputRows0To582.take 107).flatMap page36Rank3Emit = outputRows0To582.take 1070
def H2 : Prop := (inputRows0To582.drop 107).flatMap page36Rank3Emit = outputRows0To582.drop 1070

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows0To582.flatMap page36Rank3Emit = outputRows0To582
  calc
    _ = (inputRows0To582.take 107 ++ inputRows0To582.drop 107).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 107 inputRows0To582).symm
    _ = outputRows0To582.take 1070 ++ outputRows0To582.drop 1070 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 1070 outputRows0To582

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
