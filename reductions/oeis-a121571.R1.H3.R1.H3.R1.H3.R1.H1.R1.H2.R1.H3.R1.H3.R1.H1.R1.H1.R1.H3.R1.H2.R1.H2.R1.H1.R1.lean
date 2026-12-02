import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
open private inputRows12197To15472 outputRows12197To15472 page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1

private def inputRows12197To13861 : List ℕ := inputRows12197To15472.take 1664
private def outputRows12197To13861 : List ℕ := outputRows12197To15472.take 448

def H1 : Prop := (inputRows12197To13861.take 768).flatMap page36Rank3Emit = outputRows12197To13861.take 224
def H2 : Prop := (inputRows12197To13861.drop 768).flatMap page36Rank3Emit = outputRows12197To13861.drop 224

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows12197To13861.flatMap page36Rank3Emit = outputRows12197To13861
  calc
    _ = (inputRows12197To13861.take 768 ++ inputRows12197To13861.drop 768).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 768 inputRows12197To13861).symm
    _ = outputRows12197To13861.take 224 ++ outputRows12197To13861.drop 224 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 224 outputRows12197To13861

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
