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
private theorem excluded (U C : Finset ℕ) (P Q : ℕ → Prop)
    (contained : C ⊆ U) (bridge : ∀ q ∈ U, Q q ↔ P q ∨ q∈C) :
    (U.filter (fun q => ¬ P q)).card =
      (U.filter (fun q => ¬ Q q)).card + (C.filter (fun q => ¬P q)).card := by
  classical
  let high := U.filter (fun q => ¬ P q)
  let low := U.filter (fun q => ¬ Q q)
  let gained := C.filter (fun q => ¬ P q)
  have union : high = low ∪ gained := by
    apply Finset.ext
    intro q
    simp only [high, low, gained, mem_filter, mem_union]
    constructor
    · rintro ⟨hq, absent⟩
      by_cases yes : Q q
      · rcases (bridge q hq).mp yes with old | pos
        · exact False.elim (absent old)
        · exact Or.inr ⟨pos, absent⟩
      · exact Or.inl ⟨hq, yes⟩
    · rintro (⟨hq, absent⟩ | ⟨inC, absent⟩)
      · exact ⟨hq, fun yes => absent ((bridge q hq).mpr (Or.inl yes))⟩
      · exact ⟨contained inC, absent⟩
  have separated : Disjoint low gained := by
    apply disjoint_left.mpr
    intro q h h'
    have old := mem_filter.mp h
    have newHit := (mem_filter.mp h').1
    exact old.2 ((bridge q old.1).mpr (Or.inr newHit))
  exact (congrArg Finset.card union).trans (card_union_of_disjoint separated)

private theorem gained_count (C : Finset ℕ) (P : ℕ → Prop) (base : ℕ)
    (size : C.card=3766)
    (below : ∀ q < base, ¬ P q)
    (upper : ∀ S : Finset ℕ, S ⊆ C → (∀ q ∈ S, base≤q ∧ P q) → S.card≤210)
    (lower : ∃ S : Finset ℕ, S ⊆ C ∧ S.card=210 ∧ ∀ q ∈ S, P q) :
    (C.filter (fun q => ¬P q)).card=3556 := by
  classical
  let seen := C.filter P
  let bonus := C.filter (fun q => ¬P q)
  have hi : seen.card≤210 := upper seen (filter_subset _ _) (by
    intro q h
    have hit := (mem_filter.mp h).2
    exact ⟨Nat.le_of_not_gt (fun lo => below q lo hit), hit⟩)
  obtain ⟨known, sub, knownSize, knownHit⟩ := lower
  have knownLE : known.card ≤ seen.card := by
    apply card_le_card
    intro q h
    exact mem_filter.mpr ⟨sub h, knownHit q h⟩
  rw [knownSize] at knownLE
  have joined : seen ∪ bonus = C := by
    apply Finset.ext
    intro q
    by_cases h : P q <;> simp [seen, bonus, h]
  have sep : Disjoint seen bonus := by
    apply disjoint_left.mpr
    intro q h h'
    exact (mem_filter.mp h').2 (mem_filter.mp h).2
  have both := (card_union_of_disjoint sep).symm.trans (congrArg Finset.card joined)
  rw [size] at both
  have unique_numeral (x y : ℕ) (a : x≤210) (b : 210≤x) (c : x+y=3766) : y=3556 := by omega
  exact unique_numeral seen.card bonus.card hi knownLE both

private theorem uniform (N r : ℕ) (P : ℕ → Prop)
    (bound : ∀ q<N, 240*q+r≤340250525752 ∧ 0<240*q+r) :
    ((range N).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬P q)).card =
      ((range N).filter (fun q => ¬P q)).card := by
  classical
  apply congrArg Finset.card
  apply Finset.ext
  intro q
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨h,_,_,p⟩
    exact ⟨h,p⟩
  · rintro ⟨h,p⟩
    exact ⟨h,(bound q h).1,(bound q h).2,p⟩

private theorem wrapper (N base : ℕ) (C : Finset ℕ) (P Q : ℕ → Prop)
    (contain : C ⊆ range N)
    (bP : ∀ q<N, 240*q+66≤340250525752 ∧ 0<240*q+66)
    (bQ : ∀ q<N, 240*q+147≤340250525752 ∧ 0<240*q+147)
    (pair : (∀ q<N, Q q ↔ P q ∨ q∈C) ∧ C.card=3766)
    (below : ∀ q<base, ¬P q)
    (upper : ∀ X : Finset ℕ, X ⊆ C → (∀ q ∈ X, base≤q ∧ P q) → X.card≤210)
    (lower : ∃ X : Finset ℕ, X ⊆ C ∧ X.card=210 ∧ ∀ q ∈ X, P q) :
    ((range N).filter (fun q => 240*q+66≤340250525752 ∧ 0<240*q+66 ∧ ¬P q)).card =
      ((range N).filter (fun q => 240*q+147≤340250525752 ∧ 0<240*q+147 ∧ ¬Q q)).card + 3556 := by
  classical
  have delta := excluded (range N) C P Q contain (fun q h => pair.1 q (mem_range.mp h))
  have gained := gained_count C P base pair.2 below upper lower
  have high := uniform N 66 P bP
  have low := uniform N 147 Q bQ
  exact high.trans (delta.trans (congrArg₂ Nat.add low.symm gained))

private theorem subset_bound (N : ℕ) (C : Finset ℕ) : C.filter (·<N) ⊆ range N := by
  intro q h
  exact mem_range.mpr (mem_filter.mp h).2

private theorem high_bound (q : ℕ) (h : q<236760139) :
    240*q+66≤340250525752 ∧ 0<240*q+66 := by omega

private theorem low_bound (q : ℕ) (h : q<236760139) :
    240*q+147≤340250525752 ∧ 0<240*q+147 := by omega

private theorem filter_card_congr (n : ℕ) (A B : ℕ → Prop)
    [DecidablePred A] [DecidablePred B] (eq : ∀ q, A q ↔ B q) :
    ((range n).filter A).card=((range n).filter B).card := by
  apply congrArg Finset.card
  ext q
  simp only [Finset.mem_filter, eq q]

set_option maxRecDepth 4000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro pair below upper lower
  unfold H1 at pair
  unfold H2 at below
  unfold H3 at upper
  unfold H4 at lower
  have contained : (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) ⊆ range 236760139 :=
    subset_bound 236760139 (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)))
  generalize (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)) = candidates at pair upper lower contained
  let P (q : ℕ) : Prop := OMA.S_oeis_a121571.Rep (240*q+66)
  let Q (q : ℕ) : Prop := OMA.S_oeis_a121571.Rep (240*q+147)
  have difference := wrapper 236760139 140121294 candidates P Q
    contained high_bound low_bound pair below upper lower
  have left := filter_card_congr 236760139
    (fun q => 240*q+66≤340250525752 ∧ 0<240*q+66 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+66))
    (fun q => 240*q+66≤340250525752 ∧ 0<240*q+66 ∧ ¬ P q) (fun _ => Iff.rfl)
  have right := filter_card_congr 236760139
    (fun q => 240*q+147≤340250525752 ∧ 0<240*q+147 ∧ ¬ Q q)
    (fun q => 240*q+147≤340250525752 ∧ 0<240*q+147 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+147))
    (fun _ => Iff.rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2
  exact left.trans (difference.trans (congrArg (fun k => k+3556) right))

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
