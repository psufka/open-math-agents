import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
open private inputRows4645To5029 outputRows4645To5029 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2

private def inputRows4773To5029 : List ℕ := inputRows4645To5029.drop 128
private def outputRows4773To5029 : List ℕ := outputRows4645To5029.drop 124

def H1 : Prop := (inputRows4773To5029.take 128).flatMap page36Rank3Emit = outputRows4773To5029.take 8
def H2 : Prop := (inputRows4773To5029.drop 128).flatMap page36Rank3Emit = outputRows4773To5029.drop 8

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows4773To5029.flatMap page36Rank3Emit = outputRows4773To5029
  calc
    _ = (inputRows4773To5029.take 128 ++ inputRows4773To5029.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows4773To5029).symm
    _ = outputRows4773To5029.take 8 ++ outputRows4773To5029.drop 8 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 8 outputRows4773To5029

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
