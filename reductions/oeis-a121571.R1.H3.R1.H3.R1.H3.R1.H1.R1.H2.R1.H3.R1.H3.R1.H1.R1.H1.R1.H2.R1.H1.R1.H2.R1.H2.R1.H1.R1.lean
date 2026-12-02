import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
open private inputRows237To582 outputRows237To582 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1

private def inputRows237To379 : List ℕ := inputRows237To582.take 142
private def outputRows237To379 : List ℕ := outputRows237To582.take 569

def H1 : Prop := (inputRows237To379.take 64).flatMap page36Rank3Emit = outputRows237To379.take 271
def H2 : Prop := (inputRows237To379.drop 64).flatMap page36Rank3Emit = outputRows237To379.drop 271

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows237To379.flatMap page36Rank3Emit = outputRows237To379
  calc
    _ = (inputRows237To379.take 64 ++ inputRows237To379.drop 64).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 64 inputRows237To379).symm
    _ = outputRows237To379.take 271 ++ outputRows237To379.drop 271 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 271 outputRows237To379

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
