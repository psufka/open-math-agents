import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private inputRows0To507 outputRows0To507 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1

private def inputRows0To115 : List ℕ := inputRows0To507.take 115
private def outputRows0To115 : List ℕ := outputRows0To507.take 451

def H1 : Prop := (inputRows0To115.take 41).flatMap rank2Emit = outputRows0To115.take 186
def H2 : Prop := (inputRows0To115.drop 41).flatMap rank2Emit = outputRows0To115.drop 186

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows0To115.flatMap rank2Emit = outputRows0To115
  calc
    _ = (inputRows0To115.take 41 ++ inputRows0To115.drop 41).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 41 inputRows0To115).symm
    _ = outputRows0To115.take 186 ++ outputRows0To115.drop 186 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 186 outputRows0To115

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
