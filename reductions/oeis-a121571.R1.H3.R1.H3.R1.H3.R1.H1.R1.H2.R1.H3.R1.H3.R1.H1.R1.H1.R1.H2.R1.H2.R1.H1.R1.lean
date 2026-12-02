import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open private inputRows582To2341 outputRows582To2341 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1

private def inputRows582To1478 : List ℕ := inputRows582To2341.take 896
private def outputRows582To1478 : List ℕ := outputRows582To2341.take 1423

def H1 : Prop := (inputRows582To1478.take 384).flatMap page36Rank3Emit = outputRows582To1478.take 714
def H2 : Prop := (inputRows582To1478.drop 384).flatMap page36Rank3Emit = outputRows582To1478.drop 714

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows582To1478.flatMap page36Rank3Emit = outputRows582To1478
  calc
    _ = (inputRows582To1478.take 384 ++ inputRows582To1478.drop 384).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 384 inputRows582To1478).symm
    _ = outputRows582To1478.take 714 ++ outputRows582To1478.drop 714 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 714 outputRows582To1478

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
