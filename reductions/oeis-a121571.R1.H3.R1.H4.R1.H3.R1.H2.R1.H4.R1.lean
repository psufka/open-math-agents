import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (167772160+i))).card = 8323839

def H2 : Prop := ((range 33554432).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (176160768+i))).card = 33290441

def H3 : Prop := ((range 33554432).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (209715200+i))).card = 31640259

def H4 : Prop := ((range 41792951).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) (243269632+i))).card = 9476362

section Proof


private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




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

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let Q : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149))
  have tally2 := tally_join Q 167772160 8388608 33554432 176160768 41943040 8323839 33290441 41614280
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have tally3 := tally_join Q 167772160 41943040 33554432 209715200 75497472 41614280 31640259 73254539
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have tally4 := tally_join Q 167772160 75497472 41792951 243269632 117290423 73254539 9476362 82730901
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4
  exact transfer_interval OMA.S_oeis_a121571.Rep Q 167772160 117290423 285062583 149 340250525752 82730901
    (by decide) (fun q inside => ⟨by omega, by omega⟩) (fun _ _ => Iff.rfl) tally4
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
