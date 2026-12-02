import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
open private inputRows5029To5541 outputRows5029To5541 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1

private def inputRows5029To5285 : List ℕ := inputRows5029To5541.take 256
private def outputRows5029To5285 : List ℕ := outputRows5029To5541.take 120

def H1 : Prop := (inputRows5029To5285.take 128).flatMap page36Rank3Emit = outputRows5029To5285.take 9
def H2 : Prop := (inputRows5029To5285.drop 128).flatMap page36Rank3Emit = outputRows5029To5285.drop 9

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows5029To5285.flatMap page36Rank3Emit = outputRows5029To5285
  calc
    _ = (inputRows5029To5285.take 128 ++ inputRows5029To5285.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows5029To5285).symm
    _ = outputRows5029To5285.take 9 ++ outputRows5029To5285.drop 9 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 9 outputRows5029To5285

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
