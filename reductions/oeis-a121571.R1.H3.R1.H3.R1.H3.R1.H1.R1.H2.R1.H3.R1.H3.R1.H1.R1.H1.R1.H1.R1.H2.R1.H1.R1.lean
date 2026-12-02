import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private inputRows0To2346 outputRows0To2346 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1

private def inputRows0To507 : List ℕ := inputRows0To2346.take 507
private def outputRows0To507 : List ℕ := outputRows0To2346.take 1483

def H1 : Prop := (inputRows0To507.take 115).flatMap rank2Emit = outputRows0To507.take 451
def H2 : Prop := (inputRows0To507.drop 115).flatMap rank2Emit = outputRows0To507.drop 451

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows0To507.flatMap rank2Emit = outputRows0To507
  calc
    _ = (inputRows0To507.take 115 ++ inputRows0To507.drop 115).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 115 inputRows0To507).symm
    _ = outputRows0To507.take 451 ++ outputRows0To507.drop 451 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 451 outputRows0To507

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
