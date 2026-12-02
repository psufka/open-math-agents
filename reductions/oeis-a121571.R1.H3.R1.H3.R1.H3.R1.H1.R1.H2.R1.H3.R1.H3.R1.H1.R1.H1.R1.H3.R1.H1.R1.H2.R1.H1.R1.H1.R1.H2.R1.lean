import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private inputRows5541To6309 outputRows5541To6309 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2

private def inputRows5925To6309 : List ℕ := inputRows5541To6309.drop 384
private def outputRows5925To6309 : List ℕ := outputRows5541To6309.drop 138

def H1 : Prop := (inputRows5925To6309.take 128).flatMap page36Rank3Emit = outputRows5925To6309.take 76
def H2 : Prop := (inputRows5925To6309.drop 128).flatMap page36Rank3Emit = outputRows5925To6309.drop 76

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows5925To6309.flatMap page36Rank3Emit = outputRows5925To6309
  calc
    _ = (inputRows5925To6309.take 128 ++ inputRows5925To6309.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows5925To6309).symm
    _ = outputRows5925To6309.take 76 ++ outputRows5925To6309.drop 76 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 76 outputRows5925To6309

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
