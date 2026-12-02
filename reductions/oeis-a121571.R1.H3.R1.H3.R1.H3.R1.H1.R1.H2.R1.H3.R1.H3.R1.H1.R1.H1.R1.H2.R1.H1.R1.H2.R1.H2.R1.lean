import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open private inputRows107To582 outputRows107To582 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2

private def inputRows237To582 : List ℕ := inputRows107To582.drop 130
private def outputRows237To582 : List ℕ := outputRows107To582.drop 736

def H1 : Prop := (inputRows237To582.take 142).flatMap page36Rank3Emit = outputRows237To582.take 569
def H2 : Prop := (inputRows237To582.drop 142).flatMap page36Rank3Emit = outputRows237To582.drop 569

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows237To582.flatMap page36Rank3Emit = outputRows237To582
  calc
    _ = (inputRows237To582.take 142 ++ inputRows237To582.drop 142).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 142 inputRows237To582).symm
    _ = outputRows237To582.take 569 ++ outputRows237To582.drop 569 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 569 outputRows237To582

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
