import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open private inputRows6309To7205 outputRows6309To7205 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2

private def inputRows6693To7205 : List ℕ := inputRows6309To7205.drop 384
private def outputRows6693To7205 : List ℕ := outputRows6309To7205.drop 232

def H1 : Prop := (inputRows6693To7205.take 256).flatMap page36Rank3Emit = outputRows6693To7205.take 115
def H2 : Prop := (inputRows6693To7205.drop 256).flatMap page36Rank3Emit = outputRows6693To7205.drop 115

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows6693To7205.flatMap page36Rank3Emit = outputRows6693To7205
  calc
    _ = (inputRows6693To7205.take 256 ++ inputRows6693To7205.drop 256).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 256 inputRows6693To7205).symm
    _ = outputRows6693To7205.take 115 ++ outputRows6693To7205.drop 115 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 115 outputRows6693To7205

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
