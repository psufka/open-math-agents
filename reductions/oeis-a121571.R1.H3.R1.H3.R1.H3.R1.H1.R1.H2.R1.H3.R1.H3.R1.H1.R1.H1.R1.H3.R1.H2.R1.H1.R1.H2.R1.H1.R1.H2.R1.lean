import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows10533To11301 outputRows10533To11301 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2

private def inputRows10917To11301 : List ℕ := inputRows10533To11301.drop 384
private def outputRows10917To11301 : List ℕ := outputRows10533To11301.drop 111

def H1 : Prop := (inputRows10917To11301.take 128).flatMap page36Rank3Emit = outputRows10917To11301.take 107
def H2 : Prop := (inputRows10917To11301.drop 128).flatMap page36Rank3Emit = outputRows10917To11301.drop 107

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows10917To11301.flatMap page36Rank3Emit = outputRows10917To11301
  calc
    _ = (inputRows10917To11301.take 128 ++ inputRows10917To11301.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows10917To11301).symm
    _ = outputRows10917To11301.take 107 ++ outputRows10917To11301.drop 107 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 107 outputRows10917To11301

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
