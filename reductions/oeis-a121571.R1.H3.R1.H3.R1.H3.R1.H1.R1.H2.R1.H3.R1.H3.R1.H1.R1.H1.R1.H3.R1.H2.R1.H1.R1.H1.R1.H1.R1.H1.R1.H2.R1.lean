import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private inputRows8869To9253 outputRows8869To9253 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2

private def inputRows8997To9253 : List ℕ := inputRows8869To9253.drop 128
private def outputRows8997To9253 : List ℕ := outputRows8869To9253.drop 57

def H1 : Prop := (inputRows8997To9253.take 128).flatMap page36Rank3Emit = outputRows8997To9253.take 52
def H2 : Prop := (inputRows8997To9253.drop 128).flatMap page36Rank3Emit = outputRows8997To9253.drop 52

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows8997To9253.flatMap page36Rank3Emit = outputRows8997To9253
  calc
    _ = (inputRows8997To9253.take 128 ++ inputRows8997To9253.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows8997To9253).symm
    _ = outputRows8997To9253.take 52 ++ outputRows8997To9253.drop 52 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 52 outputRows8997To9253

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
