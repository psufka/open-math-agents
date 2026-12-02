import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private inputRows0To107 outputRows0To107 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2

private def inputRows37To107 : List ℕ := inputRows0To107.drop 37
private def outputRows37To107 : List ℕ := outputRows0To107.drop 475

def H1 : Prop := (inputRows37To107.take 21).flatMap page36Rank3Emit = outputRows37To107.take 190
def H2 : Prop := (inputRows37To107.drop 21).flatMap page36Rank3Emit = outputRows37To107.drop 190

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows37To107.flatMap page36Rank3Emit = outputRows37To107
  calc
    _ = (inputRows37To107.take 21 ++ inputRows37To107.drop 21).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 21 inputRows37To107).symm
    _ = outputRows37To107.take 190 ++ outputRows37To107.drop 190 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 190 outputRows37To107

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
