import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows6309To6693 outputRows6309To6693 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2

private def inputRows6437To6693 : List ℕ := inputRows6309To6693.drop 128
private def outputRows6437To6693 : List ℕ := outputRows6309To6693.drop 116

def H1 : Prop := (inputRows6437To6693.take 128).flatMap page36Rank3Emit = outputRows6437To6693.take 0
def H2 : Prop := (inputRows6437To6693.drop 128).flatMap page36Rank3Emit = outputRows6437To6693.drop 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows6437To6693.flatMap page36Rank3Emit = outputRows6437To6693
  calc
    _ = (inputRows6437To6693.take 128 ++ inputRows6437To6693.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows6437To6693).symm
    _ = outputRows6437To6693.take 0 ++ outputRows6437To6693.drop 0 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 0 outputRows6437To6693

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
