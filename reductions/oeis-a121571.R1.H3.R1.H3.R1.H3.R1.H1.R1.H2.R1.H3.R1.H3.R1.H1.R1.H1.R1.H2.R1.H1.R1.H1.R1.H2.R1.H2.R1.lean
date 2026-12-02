import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private inputRows37To107 outputRows37To107 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2

private def inputRows58To107 : List ℕ := inputRows37To107.drop 21
private def outputRows58To107 : List ℕ := outputRows37To107.drop 190

def H1 : Prop := (inputRows58To107.take 26).flatMap page36Rank3Emit = outputRows58To107.take 202
def H2 : Prop := (inputRows58To107.drop 26).flatMap page36Rank3Emit = outputRows58To107.drop 202

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows58To107.flatMap page36Rank3Emit = outputRows58To107
  calc
    _ = (inputRows58To107.take 26 ++ inputRows58To107.drop 26).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 26 inputRows58To107).symm
    _ = outputRows58To107.take 202 ++ outputRows58To107.drop 202 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 202 outputRows58To107

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
