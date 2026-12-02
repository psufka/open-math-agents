import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private inputRows5925To6309 outputRows5925To6309 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2

private def inputRows6053To6309 : List ℕ := inputRows5925To6309.drop 128
private def outputRows6053To6309 : List ℕ := outputRows5925To6309.drop 76

def H1 : Prop := (inputRows6053To6309.take 128).flatMap page36Rank3Emit = outputRows6053To6309.take 47
def H2 : Prop := (inputRows6053To6309.drop 128).flatMap page36Rank3Emit = outputRows6053To6309.drop 47

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows6053To6309.flatMap page36Rank3Emit = outputRows6053To6309
  calc
    _ = (inputRows6053To6309.take 128 ++ inputRows6053To6309.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows6053To6309).symm
    _ = outputRows6053To6309.take 47 ++ outputRows6053To6309.drop 47 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 47 outputRows6053To6309

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
