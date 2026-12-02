import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
open private inputRows1186To2346 outputRows1186To2346 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1

private def inputRows1186To1663 : List ℕ := inputRows1186To2346.take 477
private def outputRows1186To1663 : List ℕ := outputRows1186To2346.take 585

def H1 : Prop := (inputRows1186To1663.take 247).flatMap rank2Emit = outputRows1186To1663.take 303
def H2 : Prop := (inputRows1186To1663.drop 247).flatMap rank2Emit = outputRows1186To1663.drop 303

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows1186To1663.flatMap rank2Emit = outputRows1186To1663
  calc
    _ = (inputRows1186To1663.take 247 ++ inputRows1186To1663.drop 247).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 247 inputRows1186To1663).symm
    _ = outputRows1186To1663.take 303 ++ outputRows1186To1663.drop 303 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 303 outputRows1186To1663

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
