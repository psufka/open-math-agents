import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
open private inputRows7205To8869 outputRows7205To8869 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1

private def inputRows7205To7973 : List ℕ := inputRows7205To8869.take 768
private def outputRows7205To7973 : List ℕ := outputRows7205To8869.take 248

def H1 : Prop := (inputRows7205To7973.take 384).flatMap page36Rank3Emit = outputRows7205To7973.take 131
def H2 : Prop := (inputRows7205To7973.drop 384).flatMap page36Rank3Emit = outputRows7205To7973.drop 131

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows7205To7973.flatMap page36Rank3Emit = outputRows7205To7973
  calc
    _ = (inputRows7205To7973.take 384 ++ inputRows7205To7973.drop 384).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 384 inputRows7205To7973).symm
    _ = outputRows7205To7973.take 131 ++ outputRows7205To7973.drop 131 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 131 outputRows7205To7973

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
