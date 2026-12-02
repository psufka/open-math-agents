import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

open private inputRows3621To3877 outputRows3621To3877 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open private inputRows3493To3877 outputRows3493To3877 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private inputRows3109To3877 outputRows3109To3877 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private inputRows2341To3877 outputRows2341To3877 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
open private inputRows2341To5541 outputRows2341To5541 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
open private inputRows2341To8869 outputRows2341To8869 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
open private inputRows2341To15472 outputRows2341To15472 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
open private page36Rank3Expected page36Rank3Down page36Rank3Emit from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
  (EarlyHigh85.downIds.drop 36) 3 0 EarlyHigh85.capWidth

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
  simp only [inputRows3621To3877, outputRows3621To3877, inputRows3493To3877, outputRows3493To3877, inputRows3109To3877, outputRows3109To3877, inputRows2341To3877, outputRows2341To3877, inputRows2341To5541, outputRows2341To5541, inputRows2341To8869, outputRows2341To8869, inputRows2341To15472, outputRows2341To15472,List.take_take,List.take_drop,List.drop_drop]
  change ((page36Rank3Down.take 3749).drop 3621).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 6305).drop 6199
  have enough : 3749 ≤ shortOuter.length := by decide +kernel
  obtain ⟨extra, hx⟩ := clippedPrefix (FourthExchange.Limits.down 69)
    (EarlyHigh85.downIds.take 36) (EarlyHigh85.downIds.drop 36) 2 0 EarlyHigh85.capWidth
  have shape : page36Rank3Down = shortOuter ++ extra := by
    simpa only [List.take_append_drop,page36Rank3Down,shortOuter] using hx
  rw [shape,List.take_append_of_le_length enough]
  decide +kernel
