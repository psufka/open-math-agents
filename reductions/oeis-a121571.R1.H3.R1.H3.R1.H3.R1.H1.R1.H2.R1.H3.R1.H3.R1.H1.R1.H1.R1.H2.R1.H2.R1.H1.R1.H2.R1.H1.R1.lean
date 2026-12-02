import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
open private inputRows966To1478 outputRows966To1478 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1

private def inputRows966To1222 : List ℕ := inputRows966To1478.take 256
private def outputRows966To1222 : List ℕ := outputRows966To1478.take 449

def H1 : Prop := (inputRows966To1222.take 128).flatMap page36Rank3Emit = outputRows966To1222.take 228
def H2 : Prop := (inputRows966To1222.drop 128).flatMap page36Rank3Emit = outputRows966To1222.drop 228

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows966To1222.flatMap page36Rank3Emit = outputRows966To1222
  calc
    _ = (inputRows966To1222.take 128 ++ inputRows966To1222.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows966To1222).symm
    _ = outputRows966To1222.take 228 ++ outputRows966To1222.drop 228 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 228 outputRows966To1222

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
