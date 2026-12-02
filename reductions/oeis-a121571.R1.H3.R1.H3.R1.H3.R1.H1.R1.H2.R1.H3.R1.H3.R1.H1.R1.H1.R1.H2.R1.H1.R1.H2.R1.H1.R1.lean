import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open private inputRows107To582 outputRows107To582 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1

private def inputRows107To237 : List ℕ := inputRows107To582.take 130
private def outputRows107To237 : List ℕ := outputRows107To582.take 736

def H1 : Prop := (inputRows107To237.take 33).flatMap page36Rank3Emit = outputRows107To237.take 223
def H2 : Prop := (inputRows107To237.drop 33).flatMap page36Rank3Emit = outputRows107To237.drop 223

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows107To237.flatMap page36Rank3Emit = outputRows107To237
  calc
    _ = (inputRows107To237.take 33 ++ inputRows107To237.drop 33).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 33 inputRows107To237).symm
    _ = outputRows107To237.take 223 ++ outputRows107To237.drop 223 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 223 outputRows107To237

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
