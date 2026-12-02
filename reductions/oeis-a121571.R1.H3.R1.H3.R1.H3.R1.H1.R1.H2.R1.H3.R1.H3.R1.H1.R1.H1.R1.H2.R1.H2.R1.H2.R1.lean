import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private inputRows582To2341 outputRows582To2341 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2

private def inputRows1478To2341 : List ℕ := inputRows582To2341.drop 896
private def outputRows1478To2341 : List ℕ := outputRows582To2341.drop 1423

def H1 : Prop := (inputRows1478To2341.take 384).flatMap page36Rank3Emit = outputRows1478To2341.take 445
def H2 : Prop := (inputRows1478To2341.drop 384).flatMap page36Rank3Emit = outputRows1478To2341.drop 445

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows1478To2341.flatMap page36Rank3Emit = outputRows1478To2341
  calc
    _ = (inputRows1478To2341.take 384 ++ inputRows1478To2341.drop 384).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 384 inputRows1478To2341).symm
    _ = outputRows1478To2341.take 445 ++ outputRows1478To2341.drop 445 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 445 outputRows1478To2341

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
