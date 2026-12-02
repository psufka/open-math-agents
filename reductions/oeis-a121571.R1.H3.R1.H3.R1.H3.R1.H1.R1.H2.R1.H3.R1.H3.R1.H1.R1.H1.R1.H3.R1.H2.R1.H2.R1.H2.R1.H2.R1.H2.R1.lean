import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open private inputRows14629To15472 outputRows14629To15472 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2

private def inputRows15013To15472 : List ℕ := inputRows14629To15472.drop 384
private def outputRows15013To15472 : List ℕ := outputRows14629To15472.drop 112

def H1 : Prop := (inputRows15013To15472.take 256).flatMap page36Rank3Emit = outputRows15013To15472.take 112
def H2 : Prop := (inputRows15013To15472.drop 256).flatMap page36Rank3Emit = outputRows15013To15472.drop 112

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows15013To15472.flatMap page36Rank3Emit = outputRows15013To15472
  calc
    _ = (inputRows15013To15472.take 256 ++ inputRows15013To15472.drop 256).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 256 inputRows15013To15472).symm
    _ = outputRows15013To15472.take 112 ++ outputRows15013To15472.drop 112 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 112 outputRows15013To15472

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
