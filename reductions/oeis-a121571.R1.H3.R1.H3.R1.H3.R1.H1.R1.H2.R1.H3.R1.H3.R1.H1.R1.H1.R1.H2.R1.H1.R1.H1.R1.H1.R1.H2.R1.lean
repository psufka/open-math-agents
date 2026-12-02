import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private inputRows0To37 outputRows0To37 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2

private def inputRows9To37 : List ℕ := inputRows0To37.drop 9
private def outputRows9To37 : List ℕ := outputRows0To37.drop 142

def H1 : Prop := (inputRows9To37.take 12).flatMap page36Rank3Emit = outputRows9To37.take 153
def H2 : Prop := (inputRows9To37.drop 12).flatMap page36Rank3Emit = outputRows9To37.drop 153

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows9To37.flatMap page36Rank3Emit = outputRows9To37
  calc
    _ = (inputRows9To37.take 12 ++ inputRows9To37.drop 12).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 12 inputRows9To37).symm
    _ = outputRows9To37.take 153 ++ outputRows9To37.drop 153 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 153 outputRows9To37

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
