import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private inputRows2341To2725 outputRows2341To2725 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2

private def inputRows2469To2725 : List ℕ := inputRows2341To2725.drop 128
private def outputRows2469To2725 : List ℕ := outputRows2341To2725.drop 85

def H1 : Prop := (inputRows2469To2725.take 128).flatMap page36Rank3Emit = outputRows2469To2725.take 139
def H2 : Prop := (inputRows2469To2725.drop 128).flatMap page36Rank3Emit = outputRows2469To2725.drop 139

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows2469To2725.flatMap page36Rank3Emit = outputRows2469To2725
  calc
    _ = (inputRows2469To2725.take 128 ++ inputRows2469To2725.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows2469To2725).symm
    _ = outputRows2469To2725.take 139 ++ outputRows2469To2725.drop 139 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 139 outputRows2469To2725

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
