import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open private inputRows1478To1862 outputRows1478To1862 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2

private def inputRows1606To1862 : List ℕ := inputRows1478To1862.drop 128
private def outputRows1606To1862 : List ℕ := outputRows1478To1862.drop 208

def H1 : Prop := (inputRows1606To1862.take 128).flatMap page36Rank3Emit = outputRows1606To1862.take 173
def H2 : Prop := (inputRows1606To1862.drop 128).flatMap page36Rank3Emit = outputRows1606To1862.drop 173

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows1606To1862.flatMap page36Rank3Emit = outputRows1606To1862
  calc
    _ = (inputRows1606To1862.take 128 ++ inputRows1606To1862.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows1606To1862).symm
    _ = outputRows1606To1862.take 173 ++ outputRows1606To1862.drop 173 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 173 outputRows1606To1862

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
