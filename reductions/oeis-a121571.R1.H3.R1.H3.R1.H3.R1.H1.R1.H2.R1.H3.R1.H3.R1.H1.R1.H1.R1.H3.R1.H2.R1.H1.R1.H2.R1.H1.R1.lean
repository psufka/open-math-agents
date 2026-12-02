import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
open private inputRows10533To12197 outputRows10533To12197 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1

private def inputRows10533To11301 : List ℕ := inputRows10533To12197.take 768
private def outputRows10533To11301 : List ℕ := outputRows10533To12197.take 222

def H1 : Prop := (inputRows10533To11301.take 384).flatMap page36Rank3Emit = outputRows10533To11301.take 111
def H2 : Prop := (inputRows10533To11301.drop 384).flatMap page36Rank3Emit = outputRows10533To11301.drop 111

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows10533To11301.flatMap page36Rank3Emit = outputRows10533To11301
  calc
    _ = (inputRows10533To11301.take 384 ++ inputRows10533To11301.drop 384).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 384 inputRows10533To11301).symm
    _ = outputRows10533To11301.take 111 ++ outputRows10533To11301.drop 111 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 111 outputRows10533To11301

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
