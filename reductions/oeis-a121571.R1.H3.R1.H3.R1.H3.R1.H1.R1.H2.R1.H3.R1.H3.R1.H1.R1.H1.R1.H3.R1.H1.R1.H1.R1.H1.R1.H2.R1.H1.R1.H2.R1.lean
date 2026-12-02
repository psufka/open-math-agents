import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows3109To3493 outputRows3109To3493 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2

private def inputRows3237To3493 : List ℕ := inputRows3109To3493.drop 128
private def outputRows3237To3493 : List ℕ := outputRows3109To3493.drop 13

def H1 : Prop := (inputRows3237To3493.take 128).flatMap page36Rank3Emit = outputRows3237To3493.take 140
def H2 : Prop := (inputRows3237To3493.drop 128).flatMap page36Rank3Emit = outputRows3237To3493.drop 140

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows3237To3493.flatMap page36Rank3Emit = outputRows3237To3493
  calc
    _ = (inputRows3237To3493.take 128 ++ inputRows3237To3493.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows3237To3493).symm
    _ = outputRows3237To3493.take 140 ++ outputRows3237To3493.drop 140 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 140 outputRows3237To3493

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
