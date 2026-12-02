import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private inputRows237To582 outputRows237To582 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2

private def inputRows379To582 : List ℕ := inputRows237To582.drop 142
private def outputRows379To582 : List ℕ := outputRows237To582.drop 569

def H1 : Prop := (inputRows379To582.take 93).flatMap page36Rank3Emit = outputRows379To582.take 302
def H2 : Prop := (inputRows379To582.drop 93).flatMap page36Rank3Emit = outputRows379To582.drop 302

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows379To582.flatMap page36Rank3Emit = outputRows379To582
  calc
    _ = (inputRows379To582.take 93 ++ inputRows379To582.drop 93).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 93 inputRows379To582).symm
    _ = outputRows379To582.take 302 ++ outputRows379To582.drop 302 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 302 outputRows379To582

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
