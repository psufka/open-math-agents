import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
open private page36Rank3Down page36Rank3Expected page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3

private def inputRows2341To15472 : List ℕ := page36Rank3Down.drop 2341
private def outputRows2341To15472 : List ℕ := page36Rank3Expected.drop 5324

def H1 : Prop := (inputRows2341To15472.take 6528).flatMap page36Rank3Emit = outputRows2341To15472.take 3217
def H2 : Prop := (inputRows2341To15472.drop 6528).flatMap page36Rank3Emit = outputRows2341To15472.drop 3217

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows2341To15472.flatMap page36Rank3Emit = outputRows2341To15472
  calc
    _ = (inputRows2341To15472.take 6528 ++ inputRows2341To15472.drop 6528).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 6528 inputRows2341To15472).symm
    _ = outputRows2341To15472.take 3217 ++ outputRows2341To15472.drop 3217 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 3217 outputRows2341To15472

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
