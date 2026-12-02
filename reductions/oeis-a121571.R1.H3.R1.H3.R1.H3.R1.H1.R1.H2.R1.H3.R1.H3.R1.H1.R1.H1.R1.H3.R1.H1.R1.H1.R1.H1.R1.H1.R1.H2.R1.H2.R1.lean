import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private inputRows2725To3109 outputRows2725To3109 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2

private def inputRows2853To3109 : List ℕ := inputRows2725To3109.drop 128
private def outputRows2853To3109 : List ℕ := outputRows2725To3109.drop 144

def H1 : Prop := (inputRows2853To3109.take 128).flatMap page36Rank3Emit = outputRows2853To3109.take 15
def H2 : Prop := (inputRows2853To3109.drop 128).flatMap page36Rank3Emit = outputRows2853To3109.drop 15

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows2853To3109.flatMap page36Rank3Emit = outputRows2853To3109
  calc
    _ = (inputRows2853To3109.take 128 ++ inputRows2853To3109.drop 128).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 128 inputRows2853To3109).symm
    _ = outputRows2853To3109.take 15 ++ outputRows2853To3109.drop 15 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 15 outputRows2853To3109

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
