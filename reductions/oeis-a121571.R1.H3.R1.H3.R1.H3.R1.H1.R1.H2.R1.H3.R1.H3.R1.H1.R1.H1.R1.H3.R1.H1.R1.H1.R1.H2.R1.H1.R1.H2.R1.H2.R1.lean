import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open private inputRows4261To4645 outputRows4261To4645 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2

private def inputRows4389To4645 : List ℕ := inputRows4261To4645.drop 128
private def outputRows4389To4645 : List ℕ := outputRows4261To4645.drop 15

def H1 : Prop := (inputRows4389To4645.take 128).flatMap page36Rank3Emit = outputRows4389To4645.take 123
def H2 : Prop := (inputRows4389To4645.drop 128).flatMap page36Rank3Emit = outputRows4389To4645.drop 123

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows4389To4645.flatMap page36Rank3Emit = outputRows4389To4645
  calc
    _ = (inputRows4389To4645.take 128 ++ inputRows4389To4645.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows4389To4645).symm
    _ = outputRows4389To4645.take 123 ++ outputRows4389To4645.drop 123 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 123 outputRows4389To4645

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
