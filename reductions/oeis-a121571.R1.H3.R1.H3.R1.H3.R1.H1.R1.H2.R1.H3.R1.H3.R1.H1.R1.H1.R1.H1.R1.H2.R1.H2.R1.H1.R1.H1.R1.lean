import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
open private inputRows507To1186 outputRows507To1186 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1

private def inputRows507To817 : List ℕ := inputRows507To1186.take 310
private def outputRows507To817 : List ℕ := outputRows507To1186.take 563

def H1 : Prop := (inputRows507To817.take 136).flatMap rank2Emit = outputRows507To817.take 262
def H2 : Prop := (inputRows507To817.drop 136).flatMap rank2Emit = outputRows507To817.drop 262

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows507To817.flatMap rank2Emit = outputRows507To817
  calc
    _ = (inputRows507To817.take 136 ++ inputRows507To817.drop 136).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 136 inputRows507To817).symm
    _ = outputRows507To817.take 262 ++ outputRows507To817.drop 262 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 262 outputRows507To817

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
