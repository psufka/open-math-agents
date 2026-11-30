import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q<125829120, OMA.S_oeis_a121571.Rep (240*q+150) ↔ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 417).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q

def H2 : Prop := ((range 16777216).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 417).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (58720256+q))).card = 15168090

def H3 : Prop := ((range 25165824).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 417).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (75497472+q))).card = 22620751

def H4 : Prop := ((range 25165824).filter (fun q => ¬ (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 417).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2) (100663296+q))).card = 22572037

section Proof
private theorem translation (P : ℕ → Prop) (a len : ℕ) (L R : Finset ℕ)
    (left : ∀ q, q∈L ↔ (a≤q ∧ q<a+len) ∧ P q)
    (right : ∀ i, i∈R ↔ i<len ∧ P (a+i)) :
    L.card = R.card := by
  refine Finset.card_bij (fun q _ => q-a) ?_ ?_ ?_
  · intro q mem
    obtain ⟨⟨lo,hi⟩,hit⟩ := (left q).mp mem
    exact (right (q-a)).mpr ⟨by omega, (show a+(q-a)=q by omega).symm ▸ hit⟩
  · intro q hq r hr eq
    have low₁ := ((left q).mp hq).1.1
    have low₂ := ((left r).mp hr).1.1
    omega
  · intro i mem
    obtain ⟨lt,hit⟩ := (right i).mp mem
    refine ⟨a+i,(left (a+i)).mpr ⟨⟨by omega,by omega⟩,hit⟩,by omega⟩

private theorem transfer_interval (Rep P : ℕ → Prop) (a len b residue bound total : ℕ)
    (end_eq : a + len = b)
    (bounds : ∀ q, q < b → 240*q+residue ≤ bound ∧ 0 < 240*q+residue)
    (classify : ∀ q, q < b → (Rep (240*q+residue) ↔ P q))
    (count : ((range len).filter (fun i => ¬P (a+i))).card = total) :
    ((range b).filter (fun q => a≤q ∧ 240*q+residue ≤ bound ∧ 0 < 240*q+residue ∧ ¬Rep (240*q+residue))).card = total := by
  refine (translation (fun q => ¬ P q) a len _ _ ?_ ?_).trans count
  · intro q
    simp only [mem_filter, mem_range, end_eq]
    by_cases available : q < b
    · obtain ⟨below, positive⟩ := bounds q available
      simp only [available, below, positive, true_and, and_true]
      exact and_congr Iff.rfl (not_congr (classify q available))
    · simp only [available, false_and, and_false]
  · intro i
    simp only [mem_filter, mem_range]


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total



set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro classified u v w
  unfold H2 at u
  unfold H3 at v
  unfold H4 at w
  let P : ℕ → Prop := (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 417).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=5 ∧ (∑ p ∈ s, p^4 / 240)=q-2)
  have t1 := tally_join P 58720256 16777216 25165824 75497472 41943040 15168090 22620751 37788841
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans u
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans v
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  have t2 := tally_join P 58720256 41943040 25165824 100663296 67108864 37788841 22572037 60360878
    (by decide) (by decide) (by decide) (by
    refine (congrArg Finset.card ?_).trans t1
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl) (by
    refine (congrArg Finset.card ?_).trans w
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2
  exact transfer_interval OMA.S_oeis_a121571.Rep P 58720256 67108864 125829120 150 340250525752 60360878
    (by decide) (fun q inside => ⟨by omega, by omega⟩) classified t2

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
