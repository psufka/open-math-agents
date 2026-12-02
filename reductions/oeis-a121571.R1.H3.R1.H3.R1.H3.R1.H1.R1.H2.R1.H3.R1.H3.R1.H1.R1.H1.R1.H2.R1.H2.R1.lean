import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private inputRows0To2341 outputRows0To2341 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2

private def inputRows582To2341 : List ℕ := inputRows0To2341.drop 582
private def outputRows582To2341 : List ℕ := outputRows0To2341.drop 2984

def H1 : Prop := (inputRows582To2341.take 896).flatMap page36Rank3Emit = outputRows582To2341.take 1423
def H2 : Prop := (inputRows582To2341.drop 896).flatMap page36Rank3Emit = outputRows582To2341.drop 1423

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows582To2341.flatMap page36Rank3Emit = outputRows582To2341
  calc
    _ = (inputRows582To2341.take 896 ++ inputRows582To2341.drop 896).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 896 inputRows582To2341).symm
    _ = outputRows582To2341.take 1423 ++ outputRows582To2341.drop 1423 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 1423 outputRows582To2341

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
