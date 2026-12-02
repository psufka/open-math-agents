import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
open private page36Rank3Down page36Rank3Expected page36Rank3Emit in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2

private def inputRows0To2341 : List ℕ := page36Rank3Down.take 2341
private def outputRows0To2341 : List ℕ := page36Rank3Expected.take 5324

def H1 : Prop := (inputRows0To2341.take 582).flatMap page36Rank3Emit = outputRows0To2341.take 2984
def H2 : Prop := (inputRows0To2341.drop 582).flatMap page36Rank3Emit = outputRows0To2341.drop 2984

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro start finish
  unfold H1 at start
  unfold H2 at finish
  change inputRows0To2341.flatMap page36Rank3Emit = outputRows0To2341
  calc
    _ = (inputRows0To2341.take 582 ++ inputRows0To2341.drop 582).flatMap page36Rank3Emit :=
      congrArg (List.flatMap page36Rank3Emit) (List.take_append_drop 582 inputRows0To2341).symm
    _ = outputRows0To2341.take 2984 ++ outputRows0To2341.drop 2984 := by
      rw [List.flatMap_append, start, finish]
    _ = _ := List.take_append_drop 2984 outputRows0To2341

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
