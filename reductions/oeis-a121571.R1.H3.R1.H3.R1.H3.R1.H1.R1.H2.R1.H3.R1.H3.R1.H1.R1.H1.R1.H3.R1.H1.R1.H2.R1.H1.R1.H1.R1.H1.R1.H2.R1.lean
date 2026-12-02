import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private inputRows5541To5925 outputRows5541To5925 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2

private def inputRows5669To5925 : List ℕ := inputRows5541To5925.drop 128
private def outputRows5669To5925 : List ℕ := outputRows5541To5925.drop 13

def H1 : Prop := (inputRows5669To5925.take 128).flatMap page36Rank3Emit = outputRows5669To5925.take 107
def H2 : Prop := (inputRows5669To5925.drop 128).flatMap page36Rank3Emit = outputRows5669To5925.drop 107

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows5669To5925.flatMap page36Rank3Emit = outputRows5669To5925
  calc
    _ = (inputRows5669To5925.take 128 ++ inputRows5669To5925.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows5669To5925).symm
    _ = outputRows5669To5925.take 107 ++ outputRows5669To5925.drop 107 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 107 outputRows5669To5925

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
