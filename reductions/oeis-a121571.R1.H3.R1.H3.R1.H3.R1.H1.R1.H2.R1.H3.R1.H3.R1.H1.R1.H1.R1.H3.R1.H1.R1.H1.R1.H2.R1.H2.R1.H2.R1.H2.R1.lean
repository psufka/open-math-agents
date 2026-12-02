import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open private inputRows5029To5541 outputRows5029To5541 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2

private def inputRows5285To5541 : List ℕ := inputRows5029To5541.drop 256
private def outputRows5285To5541 : List ℕ := outputRows5029To5541.drop 120

def H1 : Prop := (inputRows5285To5541.take 128).flatMap page36Rank3Emit = outputRows5285To5541.take 10
def H2 : Prop := (inputRows5285To5541.drop 128).flatMap page36Rank3Emit = outputRows5285To5541.drop 10

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows5285To5541.flatMap page36Rank3Emit = outputRows5285To5541
  calc
    _ = (inputRows5285To5541.take 128 ++ inputRows5285To5541.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows5285To5541).symm
    _ = outputRows5285To5541.take 10 ++ outputRows5285To5541.drop 10 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 10 outputRows5285To5541

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
