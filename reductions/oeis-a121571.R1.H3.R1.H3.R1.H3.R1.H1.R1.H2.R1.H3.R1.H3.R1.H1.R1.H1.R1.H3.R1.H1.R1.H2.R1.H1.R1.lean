import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
open private inputRows5541To8869 outputRows5541To8869 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1

private def inputRows5541To7205 : List ℕ := inputRows5541To8869.take 1664
private def outputRows5541To7205 : List ℕ := outputRows5541To8869.take 716

def H1 : Prop := (inputRows5541To7205.take 768).flatMap page36Rank3Emit = outputRows5541To7205.take 261
def H2 : Prop := (inputRows5541To7205.drop 768).flatMap page36Rank3Emit = outputRows5541To7205.drop 261

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows5541To7205.flatMap page36Rank3Emit = outputRows5541To7205
  calc
    _ = (inputRows5541To7205.take 768 ++ inputRows5541To7205.drop 768).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 768 inputRows5541To7205).symm
    _ = outputRows5541To7205.take 261 ++ outputRows5541To7205.drop 261 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 261 outputRows5541To7205

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
