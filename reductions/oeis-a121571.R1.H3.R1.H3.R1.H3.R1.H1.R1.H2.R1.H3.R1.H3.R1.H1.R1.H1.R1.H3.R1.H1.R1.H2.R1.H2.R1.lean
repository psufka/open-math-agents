import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
open private inputRows5541To8869 outputRows5541To8869 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2

private def inputRows7205To8869 : List ℕ := inputRows5541To8869.drop 1664
private def outputRows7205To8869 : List ℕ := outputRows5541To8869.drop 716

def H1 : Prop := (inputRows7205To8869.take 768).flatMap page36Rank3Emit = outputRows7205To8869.take 248
def H2 : Prop := (inputRows7205To8869.drop 768).flatMap page36Rank3Emit = outputRows7205To8869.drop 248

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows7205To8869.flatMap page36Rank3Emit = outputRows7205To8869
  calc
    _ = (inputRows7205To8869.take 768 ++ inputRows7205To8869.drop 768).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 768 inputRows7205To8869).symm
    _ = outputRows7205To8869.take 248 ++ outputRows7205To8869.drop 248 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 248 outputRows7205To8869

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
