import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows0To507 outputRows0To507 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2

private def inputRows115To507 : List ℕ := inputRows0To507.drop 115
private def outputRows115To507 : List ℕ := outputRows0To507.drop 451

def H1 : Prop := (inputRows115To507.take 116).flatMap rank2Emit = outputRows115To507.take 353
def H2 : Prop := (inputRows115To507.drop 116).flatMap rank2Emit = outputRows115To507.drop 353

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows115To507.flatMap rank2Emit = outputRows115To507
  calc
    _ = (inputRows115To507.take 116 ++ inputRows115To507.drop 116).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 116 inputRows115To507).symm
    _ = outputRows115To507.take 353 ++ outputRows115To507.drop 353 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 353 outputRows115To507

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
