import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

open private checkpoint lowWeights highWeights laneTwoMask in OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2
open private lookup ref keepRow rankWindow in checkpoint
open private kept rankWindow_at from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open private FourthQuotientCount.advance FourthQuotientCount.newCell FourthQuotientCount.trim
  FourthQuotientCount.trim_bit from OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1


private def cap : ℕ := 755499007

private theorem advanceAt (w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k ≤ 6) :
    lookup (FourthQuotientCount.advance 6 cap w rows) k = FourthQuotientCount.newCell cap w rows k := by
  simp [FourthQuotientCount.advance, lookup, List.getElem?_range (show k<7 by omega)]

private theorem lowRankBound (ws : List ℕ) (wbound : ∀ w ∈ ws, w ≤ 69209634) :
    ∀ k≤6, ∀ q≤cap, k*69209634 < q → (lookup (ref cap [1] ws) k).testBit q = false := by
  induction ws with
  | nil =>
    intro k hk q hq above
    cases k with
    | zero =>
      have nq : q ≠ 0 := by omega
      change (1 : ℕ).testBit q = false
      cases tested : (1 : ℕ).testBit q
      · rfl
      · exact False.elim (nq (Nat.testBit_one_eq_true_iff_self_eq_zero.mp tested))
    | succ k => simp [ref, lookup]
  | cons w ws ih =>
    have small : w ≤ 69209634 := wbound w (by simp)
    have each : ∀ a ∈ ws, a ≤ 69209634 := fun a hm => wbound a (by simp [hm])
    intro k hk q hq above
    rw [ref, advanceAt _ _ _ hk]
    cases k with
    | zero => exact ih each 0 hk q hq above
    | succ k =>
      simp only [FourthQuotientCount.newCell]
      by_cases inside : w ≤ cap
      · have absent := ih each (k+1) hk q hq above
        simp only [if_pos inside, Nat.testBit_lor, absent, Bool.false_or, Nat.testBit_shiftLeft]
        by_cases use : w ≤ q
        · have stepBound : k*69209634 + 69209634 < q := by
            simpa only [Nat.add_mul, Nat.one_mul] using above
          have prior : k*69209634 < q-w :=
            Nat.lt_sub_of_add_lt (lt_of_le_of_lt (Nat.add_le_add_left small _) stepBound)
          have shifted := ih each k (Nat.le_of_succ_le hk) (q-w) (le_trans (Nat.sub_le _ _) hq) prior
          simp [use, FourthQuotientCount.trim_bit _ _ _ (Nat.sub_le_sub_right hq w), shifted]
        · simp [use]
      · simpa only [if_neg inside] using ih each (k+1) hk q hq above

private theorem aggregateBound (initial : List ℕ)
    (small : ∀ k≤6, ∀ q≤cap, 69209634 < q → (lookup initial k).testBit q = false)
    (ws : List ℕ) :
    ∀ k≤6, ∀ q≤cap, 69209634 + ws.sum < q → (lookup (ref cap initial ws) k).testBit q = false := by
  induction ws with
  | nil => simpa only [List.sum_nil, Nat.add_zero, ref] using small
  | cons w ws ih =>
    intro k hk q hq above
    simp only [List.sum_cons] at above
    rw [ref, advanceAt _ _ _ hk]
    have old : 69209634 + ws.sum < q := by omega
    cases k with
    | zero => exact ih 0 hk q hq old
    | succ k =>
      simp only [FourthQuotientCount.newCell]
      by_cases inside : w ≤ cap
      · have absent := ih (k+1) hk q hq old
        simp only [if_pos inside, Nat.testBit_lor, absent, Bool.false_or, Nat.testBit_shiftLeft]
        by_cases use : w ≤ q
        · have prior : 69209634 + ws.sum < q-w := by omega
          have shifted := ih k (by omega) (q-w) (by omega) prior
          simp [use, FourthQuotientCount.trim_bit _ _ _ (show q-w≤cap-w by omega), shifted]
        · simp [use]
      · simpa only [if_neg inside] using ih (k+1) hk q hq old

private theorem trimZero (bound : ℕ) : FourthQuotientCount.trim 0 bound = 0 := by
  unfold FourthQuotientCount.trim
  split <;> simp

private theorem stable (rows : List ℕ)
    (empty : ∀ k<6, lookup rows k = 0) (ws : List ℕ) :
    ∀ k≤6, lookup (ref cap rows ws) k = lookup rows k := by
  induction ws with
  | nil => intro k hk; rfl
  | cons w ws ih =>
    intro k hk
    rw [ref, advanceAt _ _ _ hk]
    cases k with
    | zero => exact ih 0 hk
    | succ k =>
      simp only [FourthQuotientCount.newCell]
      by_cases inside : w ≤ cap
      · simp only [if_pos inside, ih (k+1) hk, ih k (by omega), empty k (by omega),
          trimZero, Nat.zero_shiftLeft, Nat.or_zero]
      · simpa only [if_neg inside] using ih (k+1) hk

private theorem seedUpper : ∀ k≤6, ∀ q≤cap, 69209634 < q →
    (lookup (keepRow (ref cap [1] lowWeights) 1) k).testBit q = false := by
  intro k hk q hq above
  have upper : ∀ w ∈ lowWeights, w ≤ 69209634 := by
    decide +kernel
  rw [kept _ _ _ hk]
  by_cases atRank : k = 1
  · rw [if_pos atRank]
    exact lowRankBound lowWeights upper 1 (by decide) q hq (by omega)
  · simp [atRank]

private theorem dropSum : 69209634 + (highWeights.drop 40).sum < 754974720 := by
  decide +kernel

private theorem emptyAt (i : ℕ) (inside : i < 524288) :
    checkpoint 755499007 40 6 7 lowWeights highWeights (754974720+i) = false := by
  let early := ref cap (keepRow (ref cap [1] lowWeights) 1) (highWeights.drop 40)
  let saved := rankWindow early 6 7
  have clear (k : ℕ) (hk : k<6) : lookup saved k = 0 := by
    change lookup (rankWindow early 6 7) k = 0
    rw [rankWindow_at _ _ _ _ (by omega)]
    simp [show ¬ 6 ≤ k by omega]
  have atSix : lookup saved 6 = lookup early 6 := by
    change lookup (rankWindow early 6 7) 6 = lookup early 6
    rw [rankWindow_at _ _ _ _ (by decide), if_pos (by decide)]
  change (lookup (ref cap saved (highWeights.take 40)) 6).testBit (754974720+i) = false
  rw [stable saved clear (highWeights.take 40) 6 (by decide), atSix]
  have whole := dropSum
  exact aggregateBound _ seedUpper (highWeights.drop 40) 6 (by decide) _ (by unfold cap; omega) (by omega)


theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro i inside
  change laneTwoMask.testBit i = checkpoint 755499007 40 6 7 lowWeights highWeights (754974720+i)
  have zeroMask : laneTwoMask = 0 := by decide +kernel
  rw [zeroMask, Nat.zero_testBit, emptyAt i inside]
