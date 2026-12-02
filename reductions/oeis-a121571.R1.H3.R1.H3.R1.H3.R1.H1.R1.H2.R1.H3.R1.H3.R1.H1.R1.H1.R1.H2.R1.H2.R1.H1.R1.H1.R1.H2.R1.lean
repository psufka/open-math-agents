import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private inputRows582To966 outputRows582To966 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2

private def inputRows710To966 : List ℕ := inputRows582To966.drop 128
private def outputRows710To966 : List ℕ := outputRows582To966.drop 311

def H1 : Prop := (inputRows710To966.take 128).flatMap page36Rank3Emit = outputRows710To966.take 252
def H2 : Prop := (inputRows710To966.drop 128).flatMap page36Rank3Emit = outputRows710To966.drop 252

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows710To966.flatMap page36Rank3Emit = outputRows710To966
  calc
    _ = (inputRows710To966.take 128 ++ inputRows710To966.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows710To966).symm
    _ = outputRows710To966.take 252 ++ outputRows710To966.drop 252 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 252 outputRows710To966

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
