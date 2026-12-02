import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
open private inputRows7973To8869 outputRows7973To8869 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1

private def inputRows7973To8357 : List ℕ := inputRows7973To8869.take 384
private def outputRows7973To8357 : List ℕ := outputRows7973To8869.take 113

def H1 : Prop := (inputRows7973To8357.take 128).flatMap page36Rank3Emit = outputRows7973To8357.take 101
def H2 : Prop := (inputRows7973To8357.drop 128).flatMap page36Rank3Emit = outputRows7973To8357.drop 101

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows7973To8357.flatMap page36Rank3Emit = outputRows7973To8357
  calc
    _ = (inputRows7973To8357.take 128 ++ inputRows7973To8357.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows7973To8357).symm
    _ = outputRows7973To8357.take 101 ++ outputRows7973To8357.drop 101 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 101 outputRows7973To8357

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
