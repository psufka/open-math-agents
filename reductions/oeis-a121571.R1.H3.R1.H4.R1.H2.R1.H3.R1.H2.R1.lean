import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q < 236760139, OMA.S_oeis_a121571.Rep (240*q+147) ↔ OMA.S_oeis_a121571.Rep (240*q+66) ∨ q∈(((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139))
def H2 : Prop := ∀ q < 140121294, ¬ OMA.S_oeis_a121571.Rep (240*q+66)
def H3 : Prop := ∀ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) →
  (∀ q ∈ seen, 140121294≤q ∧ OMA.S_oeis_a121571.Rep (240*q+66)) → seen.card ≤ 210
def H4 : Prop := ∃ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) ∧ seen.card=210 ∧
  (∀ q ∈ seen, OMA.S_oeis_a121571.Rep (240*q+66))

section Proof

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points_count : (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)).card=3766 := by decide +kernel

private theorem points_inside {q : ℕ} (h : q∈(((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139))) : q<236760139 :=
  (mem_filter.mp h).2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  classical
  intro bridge below upper lower
  let positions : Finset ℕ := ((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)
  let seen := positions.filter (fun q => OMA.S_oeis_a121571.Rep (240*q+66))
  let bonus := positions.filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+66))
  have seenLE : seen.card ≤ 210 := upper seen (filter_subset _ _) (by
    intro q h
    have hit := (mem_filter.mp h).2
    exact ⟨Nat.le_of_not_gt (fun lo => below q lo hit), hit⟩)
  obtain ⟨known, sub, count, knownHit⟩ := lower
  have inclusion : known ⊆ seen := by
    intro q h
    exact mem_filter.mpr ⟨sub h, knownHit q h⟩
  have seenGE : 210 ≤ seen.card := by
    rw [← count]
    exact Finset.card_le_card inclusion
  have partition : seen ∪ bonus = positions := by
    ext q
    by_cases yes : OMA.S_oeis_a121571.Rep (240*q+66) <;> simp [seen, bonus, yes]
  have separate : Disjoint seen bonus := by
    apply Finset.disjoint_left.mpr
    intro q h b
    exact (mem_filter.mp b).2 (mem_filter.mp h).2
  have both := (Finset.card_union_of_disjoint separate).symm.trans (congrArg Finset.card partition)
  have nPositions : positions.card=3766 := points_count
  rw [nPositions] at both
  have nb : bonus.card = 3556 := by omega
  let high := (range 236760139).filter (fun q =>
    240*q+66 ≤ 340250525752 ∧ 0 < 240*q+66 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+66))
  let low := (range 236760139).filter (fun q =>
    240*q+147 ≤ 340250525752 ∧ 0 < 240*q+147 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+147))
  have sets : high = low ∪ bonus := by
    ext q
    simp only [high, low, mem_filter, mem_range, mem_union]
    constructor
    · rintro ⟨hq, _, _, missing⟩
      by_cases yes : OMA.S_oeis_a121571.Rep (240*q+147)
      · rcases (bridge q hq).mp yes with old | pos
        · exact False.elim (missing old)
        · exact Or.inr (mem_filter.mpr ⟨pos, missing⟩)
      · exact Or.inl ⟨hq, by omega, by omega, yes⟩
    · rintro (⟨hq, _, _, missing⟩ | new)
      · exact ⟨hq, by omega, by omega, fun old => missing ((bridge q hq).mpr (Or.inl old))⟩
      · obtain ⟨hq, hn⟩ := mem_filter.mp new
        have inside := points_inside hq
        exact ⟨inside, by omega, by omega, hn⟩
  have disjoint : Disjoint low bonus := by
    apply Finset.disjoint_left.mpr
    intro q hl hb
    have pos := (mem_filter.mp hb).1
    exact (mem_filter.mp hl).2.2.2 ((bridge q (points_inside pos)).mpr (Or.inr pos))
  exact (congrArg Finset.card sets).trans ((Finset.card_union_of_disjoint disjoint).trans
    (congrArg (low.card + ·) nb))
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
