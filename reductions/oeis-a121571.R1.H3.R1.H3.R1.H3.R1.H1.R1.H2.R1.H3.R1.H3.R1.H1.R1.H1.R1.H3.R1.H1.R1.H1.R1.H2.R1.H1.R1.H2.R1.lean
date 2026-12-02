import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows3877To4645 outputRows3877To4645 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2

private def inputRows4261To4645 : List ℕ := inputRows3877To4645.drop 384
private def outputRows4261To4645 : List ℕ := outputRows3877To4645.drop 259

def H1 : Prop := (inputRows4261To4645.take 128).flatMap page36Rank3Emit = outputRows4261To4645.take 15
def H2 : Prop := (inputRows4261To4645.drop 128).flatMap page36Rank3Emit = outputRows4261To4645.drop 15

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows4261To4645.flatMap page36Rank3Emit = outputRows4261To4645
  calc
    _ = (inputRows4261To4645.take 128 ++ inputRows4261To4645.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows4261To4645).symm
    _ = outputRows4261To4645.take 15 ++ outputRows4261To4645.drop 15 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 15 outputRows4261To4645

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
