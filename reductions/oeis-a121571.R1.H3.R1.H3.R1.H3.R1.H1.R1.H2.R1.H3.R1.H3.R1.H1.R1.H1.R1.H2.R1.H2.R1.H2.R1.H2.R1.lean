import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open private inputRows1478To2341 outputRows1478To2341 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2

private def inputRows1862To2341 : List ℕ := inputRows1478To2341.drop 384
private def outputRows1862To2341 : List ℕ := outputRows1478To2341.drop 445

def H1 : Prop := (inputRows1862To2341.take 256).flatMap page36Rank3Emit = outputRows1862To2341.take 251
def H2 : Prop := (inputRows1862To2341.drop 256).flatMap page36Rank3Emit = outputRows1862To2341.drop 251

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows1862To2341.flatMap page36Rank3Emit = outputRows1862To2341
  calc
    _ = (inputRows1862To2341.take 256 ++ inputRows1862To2341.drop 256).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 256 inputRows1862To2341).symm
    _ = outputRows1862To2341.take 251 ++ outputRows1862To2341.drop 251 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 251 outputRows1862To2341

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
