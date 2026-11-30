import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := (∀ q < 236760139, OMA.S_oeis_a121571.Rep (240*q+147) ↔ OMA.S_oeis_a121571.Rep (240*q+66) ∨ q∈(((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139))) ∧ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)).card=3766
def H2 : Prop := ∀ q < 140121294, ¬ OMA.S_oeis_a121571.Rep (240*q+66)
def H3 : Prop := ∀ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) →
  (∀ q ∈ seen, 140121294≤q ∧ OMA.S_oeis_a121571.Rep (240*q+66)) → seen.card ≤ 210
def H4 : Prop := ∃ seen : Finset ℕ, seen ⊆ (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) ∧ seen.card=210 ∧
  (∀ q ∈ seen, OMA.S_oeis_a121571.Rep (240*q+66))

section Proof

set_option maxRecDepth 20000 in
private theorem correction (C : Finset ℕ) (P Q : ℕ → Prop)
    (count : C.card=3766) (inside : ∀ q ∈ C, q<236760139)
    (bridge : ∀ q < 236760139, Q q ↔ P q ∨ q∈C)
    (below : ∀ q < 140121294, ¬ P q)
    (upper : ∀ seen : Finset ℕ, seen ⊆ C → (∀ q ∈ seen, 140121294≤q ∧ P q) → seen.card≤210)
    (lower : ∃ seen : Finset ℕ, seen ⊆ C ∧ seen.card=210 ∧ ∀ q ∈ seen, P q) :
    (((range 236760139).filter (fun q => 240*q+66≤340250525752 ∧ 0<240*q+66 ∧ ¬ P q)).card) =
      (((range 236760139).filter (fun q => 240*q+147≤340250525752 ∧ 0<240*q+147 ∧ ¬ Q q)).card)+3556 := by
  classical
  let seen := C.filter P
  let bonus := C.filter (fun q => ¬ P q)
  have seeLE : seen.card ≤ 210 := upper seen (filter_subset _ _) (by
    intro q h
    have hit := (mem_filter.mp h).2
    exact ⟨Nat.le_of_not_gt (fun lo => below q lo hit), hit⟩)
  obtain ⟨known, sub, cardKnown, knownHit⟩ := lower
  have inclusion : known ⊆ seen := by
    intro q h
    exact mem_filter.mpr ⟨sub h, knownHit q h⟩
  have seeGE : 210 ≤ seen.card := by
    rw [← cardKnown]
    exact card_le_card inclusion
  have partition : seen ∪ bonus = C := by
    ext q
    by_cases yes : P q <;> simp [seen,bonus,yes]
  have separate : Disjoint seen bonus := by
    apply disjoint_left.mpr
    intro q h b
    exact (mem_filter.mp b).2 (mem_filter.mp h).2
  have total := (card_union_of_disjoint separate).symm.trans (congrArg card partition)
  rw [count] at total
  have nb : bonus.card=3556 := by omega
  let high := (range 236760139).filter (fun q => 240*q+66≤340250525752 ∧ 0<240*q+66 ∧ ¬P q)
  let low := (range 236760139).filter (fun q => 240*q+147≤340250525752 ∧ 0<240*q+147 ∧ ¬Q q)
  have sets : high = low ∪ bonus := by
    ext q
    simp only [high,low,mem_filter,mem_range,mem_union]
    constructor
    · rintro ⟨hq,_,_,missing⟩
      by_cases yes : Q q
      · rcases (bridge q hq).mp yes with old | pos
        · exact False.elim (missing old)
        · exact Or.inr (mem_filter.mpr ⟨pos,missing⟩)
      · exact Or.inl ⟨hq,by omega,by omega,yes⟩
    · rintro (⟨hq,_,_,missing⟩ | new)
      · exact ⟨hq,by omega,by omega,fun old => missing ((bridge q hq).mpr (Or.inl old))⟩
      · have info := mem_filter.mp new
        have bound := inside q info.1
        exact ⟨bound,by omega,by omega,info.2⟩
  have disjoint : Disjoint low bonus := by
    apply disjoint_left.mpr
    intro q hl hb
    have pos := (mem_filter.mp hb).1
    exact (mem_filter.mp hl).2.2.2 ((bridge q (inside q pos)).mpr (Or.inr pos))
  exact (congrArg card sets).trans ((card_union_of_disjoint disjoint).trans (congrArg (low.card + ·) nb))

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro both below upper lower
  exact correction (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139))
    (fun q => OMA.S_oeis_a121571.Rep (240*q+66)) (fun q => OMA.S_oeis_a121571.Rep (240*q+147))
    both.2 (fun _ h => (mem_filter.mp h).2) both.1 below upper lower

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
