import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
open private inputRows2341To8869 outputRows2341To8869 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2

private def inputRows5541To8869 : List ℕ := inputRows2341To8869.drop 3200
private def outputRows5541To8869 : List ℕ := outputRows2341To8869.drop 1921

def H1 : Prop := (inputRows5541To8869.take 1664).flatMap page36Rank3Emit = outputRows5541To8869.take 716
def H2 : Prop := (inputRows5541To8869.drop 1664).flatMap page36Rank3Emit = outputRows5541To8869.drop 716

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows5541To8869.flatMap page36Rank3Emit = outputRows5541To8869
  calc
    _ = (inputRows5541To8869.take 1664 ++ inputRows5541To8869.drop 1664).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 1664 inputRows5541To8869).symm
    _ = outputRows5541To8869.take 716 ++ outputRows5541To8869.drop 716 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 716 outputRows5541To8869

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
