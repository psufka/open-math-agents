import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
open private inputRows7205To7973 outputRows7205To7973 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1

private def inputRows7205To7589 : List ℕ := inputRows7205To7973.take 384
private def outputRows7205To7589 : List ℕ := outputRows7205To7973.take 131

def H1 : Prop := (inputRows7205To7589.take 128).flatMap page36Rank3Emit = outputRows7205To7589.take 13
def H2 : Prop := (inputRows7205To7589.drop 128).flatMap page36Rank3Emit = outputRows7205To7589.drop 13

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows7205To7589.flatMap page36Rank3Emit = outputRows7205To7589
  calc
    _ = (inputRows7205To7589.take 128 ++ inputRows7205To7589.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows7205To7589).symm
    _ = outputRows7205To7589.take 13 ++ outputRows7205To7589.drop 13 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 13 outputRows7205To7589

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
