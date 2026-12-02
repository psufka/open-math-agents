import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows0To582 outputRows0To582 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2

private def inputRows107To582 : List ℕ := inputRows0To582.drop 107
private def outputRows107To582 : List ℕ := outputRows0To582.drop 1070

def H1 : Prop := (inputRows107To582.take 130).flatMap page36Rank3Emit = outputRows107To582.take 736
def H2 : Prop := (inputRows107To582.drop 130).flatMap page36Rank3Emit = outputRows107To582.drop 736

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows107To582.flatMap page36Rank3Emit = outputRows107To582
  calc
    _ = (inputRows107To582.take 130 ++ inputRows107To582.drop 130).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 130 inputRows107To582).symm
    _ = outputRows107To582.take 736 ++ outputRows107To582.drop 736 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 736 outputRows107To582

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
