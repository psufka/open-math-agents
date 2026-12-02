import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
open private inputRows2341To5541 outputRows2341To5541 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1

private def inputRows2341To3877 : List ℕ := inputRows2341To5541.take 1536
private def outputRows2341To3877 : List ℕ := outputRows2341To5541.take 1012

def H1 : Prop := (inputRows2341To3877.take 768).flatMap page36Rank3Emit = outputRows2341To3877.take 572
def H2 : Prop := (inputRows2341To3877.drop 768).flatMap page36Rank3Emit = outputRows2341To3877.drop 572

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows2341To3877.flatMap page36Rank3Emit = outputRows2341To3877
  calc
    _ = (inputRows2341To3877.take 768 ++ inputRows2341To3877.drop 768).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 768 inputRows2341To3877).symm
    _ = outputRows2341To3877.take 572 ++ outputRows2341To3877.drop 572 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 572 outputRows2341To3877

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
