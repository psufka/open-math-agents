import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private inputRows3877To4261 outputRows3877To4261 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2

private def inputRows4005To4261 : List ℕ := inputRows3877To4261.drop 128
private def outputRows4005To4261 : List ℕ := outputRows3877To4261.drop 117

def H1 : Prop := (inputRows4005To4261.take 128).flatMap page36Rank3Emit = outputRows4005To4261.take 22
def H2 : Prop := (inputRows4005To4261.drop 128).flatMap page36Rank3Emit = outputRows4005To4261.drop 22

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows4005To4261.flatMap page36Rank3Emit = outputRows4005To4261
  calc
    _ = (inputRows4005To4261.take 128 ++ inputRows4005To4261.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows4005To4261).symm
    _ = outputRows4005To4261.take 22 ++ outputRows4005To4261.drop 22 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 22 outputRows4005To4261

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
