import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

open private inputRows303To507 outputRows303To507 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private inputRows231To507 outputRows231To507 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open private inputRows115To507 outputRows115To507 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open private inputRows0To507 outputRows0To507 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private inputRows0To2346 outputRows0To2346 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private rank2Input rank2Output rank2Emit from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
open private EarlyHigh85.clipped EarlyHigh85.downIds EarlyHigh85.capWidth
  FourthExchange.Limits.down from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

private theorem clippedPrefix (w : ℕ → ℕ) (pre suffix : List ℕ) (k lo hi : ℕ) :
    ∃ tail, EarlyHigh85.clipped w (pre ++ suffix) (k+1) lo hi = EarlyHigh85.clipped w suffix (k+1) lo hi ++ tail := by
  induction pre with
  | nil => exact ⟨[], by simp⟩
  | cons p ps ih =>
      obtain ⟨tail, ht⟩ := ih
      rw [List.cons_append, EarlyHigh85.clipped, ht, List.append_assoc]
      exact ⟨_, rfl⟩


private def shortOuter := EarlyHigh85.clipped (FourthExchange.Limits.down 69)
  (EarlyHigh85.downIds.drop 36) 2 0 EarlyHigh85.capWidth

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2
  simp only [inputRows303To507, outputRows303To507, inputRows231To507, outputRows231To507, inputRows115To507, outputRows115To507, inputRows0To507, outputRows0To507, inputRows0To2346, outputRows0To2346,List.take_take,List.take_drop,List.drop_drop]
  change ((rank2Input.take 507).drop 397).flatMap rank2Emit =
    (rank2Output.take 1483).drop 1235
  have enough : 507 ≤ shortOuter.length := by decide +kernel
  obtain ⟨extra, hx⟩ := clippedPrefix (FourthExchange.Limits.down 69)
    (EarlyHigh85.downIds.take 36) (EarlyHigh85.downIds.drop 36) 1 0 EarlyHigh85.capWidth
  have shape : rank2Input = shortOuter ++ extra := by
    simpa only [List.take_append_drop,rank2Input,shortOuter] using hx
  rw [shape,List.take_append_of_le_length enough]
  decide +kernel
