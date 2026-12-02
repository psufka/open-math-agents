import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private inputRows231To507 outputRows231To507 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2

private def inputRows303To507 : List ℕ := inputRows231To507.drop 72
private def outputRows303To507 : List ℕ := outputRows231To507.drop 199

def H1 : Prop := (inputRows303To507.take 94).flatMap rank2Emit = outputRows303To507.take 232
def H2 : Prop := (inputRows303To507.drop 94).flatMap rank2Emit = outputRows303To507.drop 232

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows303To507.flatMap rank2Emit = outputRows303To507
  calc
    _ = (inputRows303To507.take 94 ++ inputRows303To507.drop 94).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 94 inputRows303To507).symm
    _ = outputRows303To507.take 232 ++ outputRows303To507.drop 232 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 232 outputRows303To507

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
