import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open private inputRows115To507 outputRows115To507 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1

private def inputRows115To231 : List ℕ := inputRows115To507.take 116
private def outputRows115To231 : List ℕ := outputRows115To507.take 353

def H1 : Prop := (inputRows115To231.take 50).flatMap rank2Emit = outputRows115To231.take 163
def H2 : Prop := (inputRows115To231.drop 50).flatMap rank2Emit = outputRows115To231.drop 163

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows115To231.flatMap rank2Emit = outputRows115To231
  calc
    _ = (inputRows115To231.take 50 ++ inputRows115To231.drop 50).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 50 inputRows115To231).symm
    _ = outputRows115To231.take 163 ++ outputRows115To231.drop 163 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 163 outputRows115To231

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
