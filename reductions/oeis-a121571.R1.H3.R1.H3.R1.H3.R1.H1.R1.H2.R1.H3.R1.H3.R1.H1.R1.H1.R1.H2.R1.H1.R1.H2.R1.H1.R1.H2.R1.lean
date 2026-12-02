import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows107To237 outputRows107To237 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2

private def inputRows140To237 : List ℕ := inputRows107To237.drop 33
private def outputRows140To237 : List ℕ := outputRows107To237.drop 223

def H1 : Prop := (inputRows140To237.take 43).flatMap page36Rank3Emit = outputRows140To237.take 246
def H2 : Prop := (inputRows140To237.drop 43).flatMap page36Rank3Emit = outputRows140To237.drop 246

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows140To237.flatMap page36Rank3Emit = outputRows140To237
  calc
    _ = (inputRows140To237.take 43 ++ inputRows140To237.drop 43).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 43 inputRows140To237).symm
    _ = outputRows140To237.take 246 ++ outputRows140To237.drop 246 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 246 outputRows140To237

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
