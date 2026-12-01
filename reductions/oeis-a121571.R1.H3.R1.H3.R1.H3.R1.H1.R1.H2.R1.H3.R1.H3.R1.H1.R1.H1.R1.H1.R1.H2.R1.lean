import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private rank2Input rank2Output rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2

private def inputRows0To2346 : List ℕ := rank2Input
private def outputRows0To2346 : List ℕ := rank2Output

def H1 : Prop := (inputRows0To2346.take 507).flatMap rank2Emit = outputRows0To2346.take 1483
def H2 : Prop := (inputRows0To2346.drop 507).flatMap rank2Emit = outputRows0To2346.drop 1483

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows0To2346.flatMap rank2Emit = outputRows0To2346
  calc
    _ = (inputRows0To2346.take 507 ++ inputRows0To2346.drop 507).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 507 inputRows0To2346).symm
    _ = outputRows0To2346.take 1483 ++ outputRows0To2346.drop 1483 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 1483 outputRows0To2346

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
