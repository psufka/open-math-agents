import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open private inputRows7973To8869 outputRows7973To8869 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2

private def inputRows8357To8869 : List ℕ := inputRows7973To8869.drop 384
private def outputRows8357To8869 : List ℕ := outputRows7973To8869.drop 113

def H1 : Prop := (inputRows8357To8869.take 256).flatMap page36Rank3Emit = outputRows8357To8869.take 111
def H2 : Prop := (inputRows8357To8869.drop 256).flatMap page36Rank3Emit = outputRows8357To8869.drop 111

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows8357To8869.flatMap page36Rank3Emit = outputRows8357To8869
  calc
    _ = (inputRows8357To8869.take 256 ++ inputRows8357To8869.drop 256).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 256 inputRows8357To8869).symm
    _ = outputRows8357To8869.take 111 ++ outputRows8357To8869.drop 111 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 111 outputRows8357To8869

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
