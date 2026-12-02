import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
open private inputRows8869To12197 outputRows8869To12197 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1

private def inputRows8869To10533 : List ℕ := inputRows8869To12197.take 1664
private def outputRows8869To10533 : List ℕ := outputRows8869To12197.take 548

def H1 : Prop := (inputRows8869To10533.take 768).flatMap page36Rank3Emit = outputRows8869To10533.take 271
def H2 : Prop := (inputRows8869To10533.drop 768).flatMap page36Rank3Emit = outputRows8869To10533.drop 271

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows8869To10533.flatMap page36Rank3Emit = outputRows8869To10533
  calc
    _ = (inputRows8869To10533.take 768 ++ inputRows8869To10533.drop 768).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 768 inputRows8869To10533).symm
    _ = outputRows8869To10533.take 271 ++ outputRows8869To10533.drop 271 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 271 outputRows8869To10533

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
