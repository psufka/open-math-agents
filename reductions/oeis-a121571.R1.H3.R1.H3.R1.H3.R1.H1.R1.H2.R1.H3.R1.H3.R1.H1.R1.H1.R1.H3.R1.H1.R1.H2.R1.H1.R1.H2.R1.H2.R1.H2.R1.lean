import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private inputRows6693To7205 outputRows6693To7205 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2

private def inputRows6949To7205 : List ℕ := inputRows6693To7205.drop 256
private def outputRows6949To7205 : List ℕ := outputRows6693To7205.drop 115

def H1 : Prop := (inputRows6949To7205.take 128).flatMap page36Rank3Emit = outputRows6949To7205.take 4
def H2 : Prop := (inputRows6949To7205.drop 128).flatMap page36Rank3Emit = outputRows6949To7205.drop 4

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows6949To7205.flatMap page36Rank3Emit = outputRows6949To7205
  calc
    _ = (inputRows6949To7205.take 128 ++ inputRows6949To7205.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows6949To7205).symm
    _ = outputRows6949To7205.take 4 ++ outputRows6949To7205.drop 4 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 4 outputRows6949To7205

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
