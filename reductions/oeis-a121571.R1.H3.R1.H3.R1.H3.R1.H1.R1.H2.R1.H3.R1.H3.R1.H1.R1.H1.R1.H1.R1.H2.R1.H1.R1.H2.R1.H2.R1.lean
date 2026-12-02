import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open private inputRows115To507 outputRows115To507 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2

private def inputRows231To507 : List ℕ := inputRows115To507.drop 116
private def outputRows231To507 : List ℕ := outputRows115To507.drop 353

def H1 : Prop := (inputRows231To507.take 72).flatMap rank2Emit = outputRows231To507.take 199
def H2 : Prop := (inputRows231To507.drop 72).flatMap rank2Emit = outputRows231To507.drop 199

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows231To507.flatMap rank2Emit = outputRows231To507
  calc
    _ = (inputRows231To507.take 72 ++ inputRows231To507.drop 72).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 72 inputRows231To507).symm
    _ = outputRows231To507.take 199 ++ outputRows231To507.drop 199 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 199 outputRows231To507

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
