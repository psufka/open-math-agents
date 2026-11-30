import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (192937984+i))).card = 7341587

def H2 : Prop := ((range 41943040).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (201326592+i))).card = 37050750

def H3 : Prop := ((range 41943040).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (243269632+i))).card = 28700083

def H4 : Prop := ((range 34457486).filter (fun i => ¬ (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150)) (285212672+i))).card = 1157983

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

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  let Q : ℕ → Prop := (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+150))
  have tally2 := tally_join Q 192937984 8388608 41943040 201326592 50331648 7341587 37050750 44392337
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have tally3 := tally_join Q 192937984 50331648 41943040 243269632 92274688 44392337 28700083 73092420
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally2
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  have tally4 := tally_join Q 192937984 92274688 34457486 285212672 126732174 73092420 1157983 74250403
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans tally3
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h4
      apply Finset.ext
      intro q
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4
  refine (translation (fun q => ¬ Q q) 192937984 126732174 _ _ ?_ ?_).trans tally4
  · intro q
    simp only [mem_filter,mem_range]
    by_cases h : q < 319670158
    · have bounded : 240*q+150 ≤ 340250525752 := by omega
      have positive : 0 < 240*q+150 := by omega
      simp only [h,bounded,positive,true_and,Q]
    · simp only [h,false_and]
  · intro i
    simp only [mem_filter,mem_range]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
