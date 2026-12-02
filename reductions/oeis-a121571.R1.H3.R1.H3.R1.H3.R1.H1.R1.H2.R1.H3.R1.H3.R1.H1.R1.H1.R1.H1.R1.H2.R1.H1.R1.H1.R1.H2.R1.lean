import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private inputRows0To115 outputRows0To115 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2

private def inputRows41To115 : List ℕ := inputRows0To115.drop 41
private def outputRows41To115 : List ℕ := outputRows0To115.drop 186

def H1 : Prop := (inputRows41To115.take 33).flatMap rank2Emit = outputRows41To115.take 127
def H2 : Prop := (inputRows41To115.drop 33).flatMap rank2Emit = outputRows41To115.drop 127

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows41To115.flatMap rank2Emit = outputRows41To115
  calc
    _ = (inputRows41To115.take 33 ++ inputRows41To115.drop 33).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 33 inputRows41To115).symm
    _ = outputRows41To115.take 127 ++ outputRows41To115.drop 127 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 127 outputRows41To115

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
