import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop :=
  ((range 939524096).filter (fun q => ¬ Rep (240*(0+q)+86))).card = 829925705

def H2 : Prop :=
  ((range 159383552).filter (fun q => ¬ Rep (240*(939524096+q)+86))).card = 138818347

def H3 : Prop :=
  ((range 180355072).filter (fun q => ¬ Rep (240*(1098907648+q)+86))).card = 107364146

def H4 : Prop :=
  ((range 138447804).filter (fun q => ¬ Rep (240*(1279262720+q)+86))).card = 122363

section Proof

private theorem normalized_four (P : ℕ → Prop)
    (residue bound a b c d n s₂ s₃ s₄ aN bN cN dN answer : ℕ)
    (size : n = ((a+b)+c)+d)
    (at₂ : s₂ = a) (at₃ : s₃ = a+b) (at₄ : s₄ = (a+b)+c)
    (count : ((aN+bN)+cN)+dN = answer)
    (valid : ∀ q < n, 240*q+residue ≤ bound ∧ 0 < 240*q+residue)
    (early : ((range a).filter (fun q => ¬ P (0+q))).card = aN)
    (middle : ((range b).filter (fun q => ¬ P (s₂+q))).card = bN)
    (late : ((range c).filter (fun q => ¬ P (s₃+q))).card = cN)
    (lastPart : ((range d).filter (fun q => ¬ P (s₄+q))).card = dN) :
    ((range n).filter (fun q => 240*q+residue ≤ bound ∧ 0 < 240*q+residue ∧ ¬ P q)).card = answer := by
  have normalize :
      ((range n).filter (fun q => 240*q+residue ≤ bound ∧ 0 < 240*q+residue ∧ ¬ P q)) =
        ((range n).filter (fun q => ¬ P q)) := by
    ext q
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h, _, _, miss⟩
      exact ⟨h,miss⟩
    · rintro ⟨h,miss⟩
      exact ⟨h,(valid q h).1,(valid q h).2,miss⟩
  rw [normalize]
  rw [at₂] at middle
  rw [at₃] at late
  rw [at₄] at lastPart
  simp only [Finset.card_filter, Nat.zero_add] at early middle late lastPart ⊢
  rw [size, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  rw [early, middle, late, lastPart]
  exact count

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro first second third fourth
  let P (q : ℕ) : Prop := Rep (240*q+86)
  have valid : ∀ q < 340250525752/240+1, 240*q+86 ≤ 340250525752 ∧ 0 < 240*q+86 := by
    intro q hq
    omega
  exact normalized_four P 86 340250525752 939524096 159383552 180355072 138447804 (340250525752/240+1)
    939524096 1098907648 1279262720 829925705 138818347 107364146 122363 1076230561
    (by decide) rfl (by decide) (by decide) (by decide) valid first second third fourth

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1
