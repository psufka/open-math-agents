import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open private inputRows13861To14629 outputRows13861To14629 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2

private def inputRows14245To14629 : List ℕ := inputRows13861To14629.drop 384
private def outputRows14245To14629 : List ℕ := outputRows13861To14629.drop 112

def H1 : Prop := (inputRows14245To14629.take 128).flatMap page36Rank3Emit = outputRows14245To14629.take 110
def H2 : Prop := (inputRows14245To14629.drop 128).flatMap page36Rank3Emit = outputRows14245To14629.drop 110

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows14245To14629.flatMap page36Rank3Emit = outputRows14245To14629
  calc
    _ = (inputRows14245To14629.take 128 ++ inputRows14245To14629.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows14245To14629).symm
    _ = outputRows14245To14629.take 110 ++ outputRows14245To14629.drop 110 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 110 outputRows14245To14629

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
