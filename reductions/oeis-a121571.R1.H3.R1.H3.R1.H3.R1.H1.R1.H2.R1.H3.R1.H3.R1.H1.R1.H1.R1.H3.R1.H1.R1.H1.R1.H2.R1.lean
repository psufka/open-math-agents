import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
open private inputRows2341To5541 outputRows2341To5541 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2

private def inputRows3877To5541 : List ℕ := inputRows2341To5541.drop 1536
private def outputRows3877To5541 : List ℕ := outputRows2341To5541.drop 1012

def H1 : Prop := (inputRows3877To5541.take 768).flatMap page36Rank3Emit = outputRows3877To5541.take 409
def H2 : Prop := (inputRows3877To5541.drop 768).flatMap page36Rank3Emit = outputRows3877To5541.drop 409

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows3877To5541.flatMap page36Rank3Emit = outputRows3877To5541
  calc
    _ = (inputRows3877To5541.take 768 ++ inputRows3877To5541.drop 768).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 768 inputRows3877To5541).symm
    _ = outputRows3877To5541.take 409 ++ outputRows3877To5541.drop 409 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 409 outputRows3877To5541

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
