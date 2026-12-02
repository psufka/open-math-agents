import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open private inputRows1663To2346 outputRows1663To2346 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2

private def inputRows1919To2346 : List ℕ := inputRows1663To2346.drop 256
private def outputRows1919To2346 : List ℕ := outputRows1663To2346.drop 299

def H1 : Prop := (inputRows1919To2346.take 256).flatMap rank2Emit = outputRows1919To2346.take 274
def H2 : Prop := (inputRows1919To2346.drop 256).flatMap rank2Emit = outputRows1919To2346.drop 274

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows1919To2346.flatMap rank2Emit = outputRows1919To2346
  calc
    _ = (inputRows1919To2346.take 256 ++ inputRows1919To2346.drop 256).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 256 inputRows1919To2346).symm
    _ = outputRows1919To2346.take 274 ++ outputRows1919To2346.drop 274 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 274 outputRows1919To2346

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
