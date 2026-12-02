import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private inputRows507To2346 outputRows507To2346 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2

private def inputRows1186To2346 : List ℕ := inputRows507To2346.drop 679
private def outputRows1186To2346 : List ℕ := outputRows507To2346.drop 1123

def H1 : Prop := (inputRows1186To2346.take 477).flatMap rank2Emit = outputRows1186To2346.take 585
def H2 : Prop := (inputRows1186To2346.drop 477).flatMap rank2Emit = outputRows1186To2346.drop 585

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows1186To2346.flatMap rank2Emit = outputRows1186To2346
  calc
    _ = (inputRows1186To2346.take 477 ++ inputRows1186To2346.drop 477).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 477 inputRows1186To2346).symm
    _ = outputRows1186To2346.take 585 ++ outputRows1186To2346.drop 585 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 585 outputRows1186To2346

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
