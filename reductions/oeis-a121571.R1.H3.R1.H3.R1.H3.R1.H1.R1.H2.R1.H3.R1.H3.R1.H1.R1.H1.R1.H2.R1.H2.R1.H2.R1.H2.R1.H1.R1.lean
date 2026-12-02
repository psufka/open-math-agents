import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open private inputRows1862To2341 outputRows1862To2341 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1

private def inputRows1862To2118 : List ℕ := inputRows1862To2341.take 256
private def outputRows1862To2118 : List ℕ := outputRows1862To2341.take 251

def H1 : Prop := (inputRows1862To2118.take 128).flatMap page36Rank3Emit = outputRows1862To2118.take 177
def H2 : Prop := (inputRows1862To2118.drop 128).flatMap page36Rank3Emit = outputRows1862To2118.drop 177

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows1862To2118.flatMap page36Rank3Emit = outputRows1862To2118
  calc
    _ = (inputRows1862To2118.take 128 ++ inputRows1862To2118.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows1862To2118).symm
    _ = outputRows1862To2118.take 177 ++ outputRows1862To2118.drop 177 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 177 outputRows1862To2118

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
