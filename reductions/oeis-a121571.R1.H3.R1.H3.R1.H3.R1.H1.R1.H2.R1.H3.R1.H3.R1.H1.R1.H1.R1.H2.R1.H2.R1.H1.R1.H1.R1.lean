import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
open private inputRows582To1478 outputRows582To1478 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1

private def inputRows582To966 : List ℕ := inputRows582To1478.take 384
private def outputRows582To966 : List ℕ := outputRows582To1478.take 714

def H1 : Prop := (inputRows582To966.take 128).flatMap page36Rank3Emit = outputRows582To966.take 311
def H2 : Prop := (inputRows582To966.drop 128).flatMap page36Rank3Emit = outputRows582To966.drop 311

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows582To966.flatMap page36Rank3Emit = outputRows582To966
  calc
    _ = (inputRows582To966.take 128 ++ inputRows582To966.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows582To966).symm
    _ = outputRows582To966.take 311 ++ outputRows582To966.drop 311 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 311 outputRows582To966

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
