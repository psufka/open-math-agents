import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private inputRows3109To3877 outputRows3109To3877 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1

private def inputRows3109To3493 : List ℕ := inputRows3109To3877.take 384
private def outputRows3109To3493 : List ℕ := outputRows3109To3877.take 245

def H1 : Prop := (inputRows3109To3493.take 128).flatMap page36Rank3Emit = outputRows3109To3493.take 13
def H2 : Prop := (inputRows3109To3493.drop 128).flatMap page36Rank3Emit = outputRows3109To3493.drop 13

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows3109To3493.flatMap page36Rank3Emit = outputRows3109To3493
  calc
    _ = (inputRows3109To3493.take 128 ++ inputRows3109To3493.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows3109To3493).symm
    _ = outputRows3109To3493.take 13 ++ outputRows3109To3493.drop 13 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 13 outputRows3109To3493

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
