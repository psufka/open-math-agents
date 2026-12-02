import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

open private inputRows8997To9253 outputRows8997To9253 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private inputRows8869To9253 outputRows8869To9253 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open private inputRows8869To9637 outputRows8869To9637 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
open private inputRows8869To10533 outputRows8869To10533 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
open private inputRows8869To12197 outputRows8869To12197 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private inputRows8869To15472 outputRows8869To15472 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
open private inputRows2341To15472 outputRows2341To15472 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
open private page36Rank3Expected page36Rank3Down page36Rank3Emit from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
open private EarlyHigh85.clipped EarlyHigh85.downIds EarlyHigh85.capWidth
  FourthExchange.Limits.down from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

private def extras (w : ℕ → ℕ) (tail : List ℕ) (k lo hi : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: rest => extras w tail k lo hi rest ++
      (if w p < hi then (EarlyHigh85.clipped w (rest ++ tail) k (lo-w p) (hi-w p)).map (·+w p) else [])

private theorem clippedJoin (w : ℕ → ℕ) (a b : List ℕ) (k lo hi : ℕ) :
    EarlyHigh85.clipped w (a ++ b) (k+1) lo hi =
      EarlyHigh85.clipped w b (k+1) lo hi ++ extras w b k lo hi a := by
  induction a with
  | nil => simp [extras]
  | cons p ps ih =>
      simp only [List.cons_append, EarlyHigh85.clipped, extras, ih, List.append_assoc]

private def lowIds := EarlyHigh85.downIds.take 17
private def bankIds := (EarlyHigh85.downIds.drop 17).take 1
private def highIds := EarlyHigh85.downIds.drop 18
private def w := FourthExchange.Limits.down 69
private def before := EarlyHigh85.clipped w highIds 3 0 EarlyHigh85.capWidth
private def bank := extras w highIds 2 0 EarlyHigh85.capWidth bankIds
private def after := extras w (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth lowIds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  simp only [inputRows8997To9253, outputRows8997To9253, inputRows8869To9253, outputRows8869To9253, inputRows8869To9637, outputRows8869To9637, inputRows8869To10533, outputRows8869To10533, inputRows8869To12197, outputRows8869To12197, inputRows8869To15472, outputRows8869To15472, inputRows2341To15472, outputRows2341To15472,List.take_take,List.take_drop,List.drop_drop]
  change ((page36Rank3Down.take 9253).drop 9125).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8650).drop 8650
  have ids : EarlyHigh85.downIds = lowIds ++ (bankIds ++ highIds) := by decide +kernel
  have shape : page36Rank3Down = before ++ (bank ++ after) := by
    change EarlyHigh85.clipped w EarlyHigh85.downIds (2+1) 0 EarlyHigh85.capWidth = _
    rw [ids, clippedJoin w lowIds (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth,
      clippedJoin w bankIds highIds 2 0 EarlyHigh85.capWidth]
    simp only [List.append_assoc, before, bank, after]
  have count : before.length = 8982 := by decide +kernel
  have discard : before.drop 9125 = [] := List.drop_eq_nil_of_le (by rw [count]; decide)
  have bankDrop : 143 ≤ bank.length := by decide +kernel
  have room : 128 ≤ (bank.drop 143).length := by decide +kernel
  rw [List.drop_take, shape, List.drop_append, count, discard, List.nil_append]
  change (((bank ++ after).drop 143).take 128).flatMap page36Rank3Emit = _
  rw [List.drop_append_of_le_length bankDrop, List.take_append_of_le_length room]
  decide +kernel
