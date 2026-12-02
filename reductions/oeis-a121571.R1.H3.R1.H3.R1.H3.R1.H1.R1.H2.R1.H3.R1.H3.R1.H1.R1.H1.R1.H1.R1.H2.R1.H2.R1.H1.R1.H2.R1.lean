import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
open private inputRows507To1186 outputRows507To1186 rank2Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2

private def inputRows817To1186 : List ℕ := inputRows507To1186.drop 310
private def outputRows817To1186 : List ℕ := outputRows507To1186.drop 563

def H1 : Prop := (inputRows817To1186.take 176).flatMap rank2Emit = outputRows817To1186.take 282
def H2 : Prop := (inputRows817To1186.drop 176).flatMap rank2Emit = outputRows817To1186.drop 282

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows817To1186.flatMap rank2Emit = outputRows817To1186
  calc
    _ = (inputRows817To1186.take 176 ++ inputRows817To1186.drop 176).flatMap rank2Emit :=
      congrArg (List.flatMap rank2Emit) (List.take_append_drop 176 inputRows817To1186).symm
    _ = outputRows817To1186.take 282 ++ outputRows817To1186.drop 282 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 282 outputRows817To1186

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
