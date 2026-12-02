import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

open private inputRows8869To10533 outputRows8869To10533 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
open private inputRows8869To12197 outputRows8869To12197 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private inputRows8869To15472 outputRows8869To15472 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
open private inputRows2341To15472 outputRows2341To15472 from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
open private page36Rank3Expected page36Rank3Down page36Rank3Emit from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
open private EarlyHigh85.clipped EarlyHigh85.downIds EarlyHigh85.capWidth
  FourthExchange.Limits.down from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

namespace PackedPage36

private theorem slice_append (xs : List α) (a m b : ℕ) (am : a ≤ m) (mb : m ≤ b) :
    (xs.take m).drop a ++ (xs.take b).drop m = (xs.take b).drop a := by
  have add : a + (m - a) = m := by omega
  have result := List.take_append_drop (m-a) ((xs.take b).drop a)
  simpa only [List.take_drop, List.drop_drop, add, List.take_take, Nat.min_eq_left mb] using result

private theorem joinChecks {xs : List α} {ys : List β} {f : α → List β}
    {a m b c n d : ℕ} (am : a ≤ m) (mb : m ≤ b) (cn : c ≤ n) (nd : n ≤ d)
    (left : ((xs.take m).drop a).flatMap f = (ys.take n).drop c)
    (right : ((xs.take b).drop m).flatMap f = (ys.take d).drop n) :
    ((xs.take b).drop a).flatMap f = (ys.take d).drop c := by
  calc
    _ = ((xs.take m).drop a ++ (xs.take b).drop m).flatMap f :=
      congrArg (List.flatMap f) (slice_append xs a m b am mb).symm
    _ = _ := by rw [List.flatMap_append, left, right, slice_append ys c n d cn nd]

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

private theorem packed
    (part0 : ((page36Rank3Down.take 8997).drop 8869).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8598).drop 8541)
    (part1 : ((page36Rank3Down.take 9125).drop 8997).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8650).drop 8598)
    (part2 : ((page36Rank3Down.take 9253).drop 9125).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8650).drop 8650)
    (part3 : ((page36Rank3Down.take 9381).drop 9253).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8755).drop 8650)
    (part4 : ((page36Rank3Down.take 9509).drop 9381).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8759).drop 8755)
    (part5 : ((page36Rank3Down.take 9637).drop 9509).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8812).drop 8759)
    : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1
  simp only [inputRows8869To10533, outputRows8869To10533, inputRows8869To12197, outputRows8869To12197, inputRows8869To15472, outputRows8869To15472, inputRows2341To15472, outputRows2341To15472, List.take_take, List.take_drop, List.drop_drop]
  exact (joinChecks (xs := page36Rank3Down) (ys := page36Rank3Expected) (f := page36Rank3Emit) (a := 8869) (m := 9253) (b := 9637) (c := 8541) (n := 8650) (d := 8812) (by decide) (by decide) (by decide) (by decide) (joinChecks (xs := page36Rank3Down) (ys := page36Rank3Expected) (f := page36Rank3Emit) (a := 8869) (m := 8997) (b := 9253) (c := 8541) (n := 8598) (d := 8650) (by decide) (by decide) (by decide) (by decide) part0 (joinChecks (xs := page36Rank3Down) (ys := page36Rank3Expected) (f := page36Rank3Emit) (a := 8997) (m := 9125) (b := 9253) (c := 8598) (n := 8650) (d := 8650) (by decide) (by decide) (by decide) (by decide) part1 part2)) (joinChecks (xs := page36Rank3Down) (ys := page36Rank3Expected) (f := page36Rank3Emit) (a := 9253) (m := 9381) (b := 9637) (c := 8650) (n := 8755) (d := 8812) (by decide) (by decide) (by decide) (by decide) part3 (joinChecks (xs := page36Rank3Down) (ys := page36Rank3Expected) (f := page36Rank3Emit) (a := 9381) (m := 9509) (b := 9637) (c := 8755) (n := 8759) (d := 8812) (by decide) (by decide) (by decide) (by decide) part4 part5)))

namespace Piece0

private def lowIds := EarlyHigh85.downIds.take 17
private def bankIds := (EarlyHigh85.downIds.drop 17).take 2
private def highIds := EarlyHigh85.downIds.drop 19
private def w := FourthExchange.Limits.down 69
private def before := EarlyHigh85.clipped w highIds 3 0 EarlyHigh85.capWidth
private def bank := extras w highIds 2 0 EarlyHigh85.capWidth bankIds
private def after := extras w (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth lowIds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : ((page36Rank3Down.take 8997).drop 8869).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8598).drop 8541 := by
  have ids : EarlyHigh85.downIds = lowIds ++ (bankIds ++ highIds) := by decide +kernel
  have shape : page36Rank3Down = before ++ (bank ++ after) := by
    change EarlyHigh85.clipped w EarlyHigh85.downIds (2+1) 0 EarlyHigh85.capWidth = _
    rw [ids, clippedJoin w lowIds (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth,
      clippedJoin w bankIds highIds 2 0 EarlyHigh85.capWidth]
    simp only [List.append_assoc, before, bank, after]
  have count : before.length = 8668 := by decide +kernel
  have discard : before.drop 8869 = [] := List.drop_eq_nil_of_le (by rw [count]; decide)
  have bankDrop : 201 ≤ bank.length := by decide +kernel
  have room : 128 ≤ (bank.drop 201).length := by decide +kernel
  rw [List.drop_take, shape, List.drop_append, count, discard, List.nil_append]
  change (((bank ++ after).drop 201).take 128).flatMap page36Rank3Emit = _
  rw [List.drop_append_of_le_length bankDrop, List.take_append_of_le_length room]
  decide +kernel

end Piece0

namespace Piece1

private def lowIds := EarlyHigh85.downIds.take 17
private def bankIds := (EarlyHigh85.downIds.drop 17).take 1
private def highIds := EarlyHigh85.downIds.drop 18
private def w := FourthExchange.Limits.down 69
private def before := EarlyHigh85.clipped w highIds 3 0 EarlyHigh85.capWidth
private def bank := extras w highIds 2 0 EarlyHigh85.capWidth bankIds
private def after := extras w (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth lowIds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : ((page36Rank3Down.take 9125).drop 8997).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8650).drop 8598 := by
  have ids : EarlyHigh85.downIds = lowIds ++ (bankIds ++ highIds) := by decide +kernel
  have shape : page36Rank3Down = before ++ (bank ++ after) := by
    change EarlyHigh85.clipped w EarlyHigh85.downIds (2+1) 0 EarlyHigh85.capWidth = _
    rw [ids, clippedJoin w lowIds (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth,
      clippedJoin w bankIds highIds 2 0 EarlyHigh85.capWidth]
    simp only [List.append_assoc, before, bank, after]
  have count : before.length = 8982 := by decide +kernel
  have discard : before.drop 8997 = [] := List.drop_eq_nil_of_le (by rw [count]; decide)
  have bankDrop : 15 ≤ bank.length := by decide +kernel
  have room : 128 ≤ (bank.drop 15).length := by decide +kernel
  rw [List.drop_take, shape, List.drop_append, count, discard, List.nil_append]
  change (((bank ++ after).drop 15).take 128).flatMap page36Rank3Emit = _
  rw [List.drop_append_of_le_length bankDrop, List.take_append_of_le_length room]
  decide +kernel

end Piece1

namespace Piece2

private def lowIds := EarlyHigh85.downIds.take 17
private def bankIds := (EarlyHigh85.downIds.drop 17).take 1
private def highIds := EarlyHigh85.downIds.drop 18
private def w := FourthExchange.Limits.down 69
private def before := EarlyHigh85.clipped w highIds 3 0 EarlyHigh85.capWidth
private def bank := extras w highIds 2 0 EarlyHigh85.capWidth bankIds
private def after := extras w (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth lowIds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : ((page36Rank3Down.take 9253).drop 9125).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8650).drop 8650 := by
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

end Piece2

namespace Piece3

private def lowIds := EarlyHigh85.downIds.take 16
private def bankIds := (EarlyHigh85.downIds.drop 16).take 2
private def highIds := EarlyHigh85.downIds.drop 18
private def w := FourthExchange.Limits.down 69
private def before := EarlyHigh85.clipped w highIds 3 0 EarlyHigh85.capWidth
private def bank := extras w highIds 2 0 EarlyHigh85.capWidth bankIds
private def after := extras w (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth lowIds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : ((page36Rank3Down.take 9381).drop 9253).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8755).drop 8650 := by
  have ids : EarlyHigh85.downIds = lowIds ++ (bankIds ++ highIds) := by decide +kernel
  have shape : page36Rank3Down = before ++ (bank ++ after) := by
    change EarlyHigh85.clipped w EarlyHigh85.downIds (2+1) 0 EarlyHigh85.capWidth = _
    rw [ids, clippedJoin w lowIds (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth,
      clippedJoin w bankIds highIds 2 0 EarlyHigh85.capWidth]
    simp only [List.append_assoc, before, bank, after]
  have count : before.length = 8982 := by decide +kernel
  have discard : before.drop 9253 = [] := List.drop_eq_nil_of_le (by rw [count]; decide)
  have bankDrop : 271 ≤ bank.length := by decide +kernel
  have room : 128 ≤ (bank.drop 271).length := by decide +kernel
  rw [List.drop_take, shape, List.drop_append, count, discard, List.nil_append]
  change (((bank ++ after).drop 271).take 128).flatMap page36Rank3Emit = _
  rw [List.drop_append_of_le_length bankDrop, List.take_append_of_le_length room]
  decide +kernel

end Piece3

namespace Piece4

private def lowIds := EarlyHigh85.downIds.take 16
private def bankIds := (EarlyHigh85.downIds.drop 16).take 1
private def highIds := EarlyHigh85.downIds.drop 17
private def w := FourthExchange.Limits.down 69
private def before := EarlyHigh85.clipped w highIds 3 0 EarlyHigh85.capWidth
private def bank := extras w highIds 2 0 EarlyHigh85.capWidth bankIds
private def after := extras w (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth lowIds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : ((page36Rank3Down.take 9509).drop 9381).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8759).drop 8755 := by
  have ids : EarlyHigh85.downIds = lowIds ++ (bankIds ++ highIds) := by decide +kernel
  have shape : page36Rank3Down = before ++ (bank ++ after) := by
    change EarlyHigh85.clipped w EarlyHigh85.downIds (2+1) 0 EarlyHigh85.capWidth = _
    rw [ids, clippedJoin w lowIds (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth,
      clippedJoin w bankIds highIds 2 0 EarlyHigh85.capWidth]
    simp only [List.append_assoc, before, bank, after]
  have count : before.length = 9301 := by decide +kernel
  have discard : before.drop 9381 = [] := List.drop_eq_nil_of_le (by rw [count]; decide)
  have bankDrop : 80 ≤ bank.length := by decide +kernel
  have room : 128 ≤ (bank.drop 80).length := by decide +kernel
  rw [List.drop_take, shape, List.drop_append, count, discard, List.nil_append]
  change (((bank ++ after).drop 80).take 128).flatMap page36Rank3Emit = _
  rw [List.drop_append_of_le_length bankDrop, List.take_append_of_le_length room]
  decide +kernel

end Piece4

namespace Piece5

private def lowIds := EarlyHigh85.downIds.take 15
private def bankIds := (EarlyHigh85.downIds.drop 15).take 2
private def highIds := EarlyHigh85.downIds.drop 17
private def w := FourthExchange.Limits.down 69
private def before := EarlyHigh85.clipped w highIds 3 0 EarlyHigh85.capWidth
private def bank := extras w highIds 2 0 EarlyHigh85.capWidth bankIds
private def after := extras w (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth lowIds

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : ((page36Rank3Down.take 9637).drop 9509).flatMap page36Rank3Emit =
    (page36Rank3Expected.take 8812).drop 8759 := by
  have ids : EarlyHigh85.downIds = lowIds ++ (bankIds ++ highIds) := by decide +kernel
  have shape : page36Rank3Down = before ++ (bank ++ after) := by
    change EarlyHigh85.clipped w EarlyHigh85.downIds (2+1) 0 EarlyHigh85.capWidth = _
    rw [ids, clippedJoin w lowIds (bankIds ++ highIds) 2 0 EarlyHigh85.capWidth,
      clippedJoin w bankIds highIds 2 0 EarlyHigh85.capWidth]
    simp only [List.append_assoc, before, bank, after]
  have count : before.length = 9301 := by decide +kernel
  have discard : before.drop 9509 = [] := List.drop_eq_nil_of_le (by rw [count]; decide)
  have bankDrop : 208 ≤ bank.length := by decide +kernel
  have room : 128 ≤ (bank.drop 208).length := by decide +kernel
  rw [List.drop_take, shape, List.drop_append, count, discard, List.nil_append]
  change (((bank ++ after).drop 208).take 128).flatMap page36Rank3Emit = _
  rw [List.drop_append_of_le_length bankDrop, List.take_append_of_le_length room]
  decide +kernel

end Piece5

end PackedPage36

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := PackedPage36.packed PackedPage36.Piece0.checked PackedPage36.Piece1.checked PackedPage36.Piece2.checked PackedPage36.Piece3.checked PackedPage36.Piece4.checked PackedPage36.Piece5.checked
