import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 100663296).filter (fun q => 0≤q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))).card=3027097
def H2 : Prop := ((range 201326592).filter (fun q => 100663296≤q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))).card=6688
def H3 : Prop := ((range 301989888).filter (fun q => 201326592≤q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))).card=318

section Proof
private theorem union_card (A B C T : Finset ℕ) (F : ℕ → Prop)
    (a b c : ℕ) (ab : a≤b) (bc : b≤c)
    (ma : ∀ q, q∈A ↔ q<a ∧ F q)
    (mb : ∀ q, q∈B ↔ a≤q ∧ q<b ∧ F q)
    (mc : ∀ q, q∈C ↔ b≤q ∧ q<c ∧ F q)
    (mt : ∀ q, q∈T ↔ q<c ∧ F q) :
    T.card = A.card+B.card+C.card := by
  have mAB (q : ℕ) : q∈A ∪ B ↔ q<b ∧ F q := by
    simp only [mem_union,ma q,mb q]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
  have mABC (q : ℕ) : q∈(A ∪ B) ∪ C ↔ q<c ∧ F q := by
    simp only [mem_union,ma q,mb q,mc q]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
  have all : T = (A ∪ B) ∪ C := by
    apply Finset.ext
    intro q
    exact (mt q).trans (mABC q).symm
  have dAB : Disjoint A B := disjoint_left.mpr (by
    intro q h k
    have lo := ((ma q).mp h).1
    have hi := ((mb q).mp k).1
    omega)
  have dABC : Disjoint (A ∪ B) C := disjoint_left.mpr (by
    intro q h k
    have lo := ((mAB q).mp h).1
    have hi := ((mc q).mp k).1
    omega)
  rw [all,card_union_of_disjoint dABC,card_union_of_disjoint dAB]

private theorem combine_filters (P Q R G F : ℕ → Prop)
    (dP : DecidablePred P) (dQ : DecidablePred Q) (dR : DecidablePred R)
    (dG : DecidablePred G)
    (a b c n U V W answer : ℕ) (ab : a≤b) (bc : b≤c)
    (mp : ∀ q, P q ↔ 0≤q ∧ F q)
    (mq : ∀ q, Q q ↔ a≤q ∧ F q)
    (mr : ∀ q, R q ↔ b≤q ∧ F q)
    (mg : ∀ q, (q<n ∧ G q) ↔ q<c ∧ F q)
    (pu : (@Finset.filter ℕ P dP (range a)).card=U)
    (qv : (@Finset.filter ℕ Q dQ (range b)).card=V)
    (rw' : (@Finset.filter ℕ R dR (range c)).card=W)
    (total : U+V+W=answer) :
    (@Finset.filter ℕ G dG (range n)).card=answer := by
  let A := @Finset.filter ℕ P dP (range a)
  let B := @Finset.filter ℕ Q dQ (range b)
  let C := @Finset.filter ℕ R dR (range c)
  let T := @Finset.filter ℕ G dG (range n)
  have ma (q : ℕ) : q∈A ↔ q<a ∧ F q := by
    simp only [A,mem_filter,mem_range,mp q,Nat.zero_le,true_and]
  have mb (q : ℕ) : q∈B ↔ a≤q ∧ q<b ∧ F q := by
    simp only [B,mem_filter,mem_range,mq q]
    tauto
  have mc (q : ℕ) : q∈C ↔ b≤q ∧ q<c ∧ F q := by
    simp only [C,mem_filter,mem_range,mr q]
    tauto
  have mt (q : ℕ) : q∈T ↔ q<c ∧ F q := by
    simpa only [T,mem_filter,mem_range] using mg q
  have together := union_card A B C T F a b c ab bc ma mb mc mt
  have aCard : A.card=U := pu
  have bCard : B.card=V := qv
  have cCard : C.card=W := rw'
  rw [aCard,bCard,cCard] at together
  exact together.trans total


set_option maxRecDepth 4000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro a b c
  unfold H1 at a
  unfold H2 at b
  unfold H3 at c
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1
  exact combine_filters
    (fun q => 0≤q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))
    (fun q => 100663296≤q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))
    (fun q => 201326592≤q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))
    (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+88)) (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+88))
    _ _ _ _ 100663296 201326592 301989888 301989888 3027097 6688 318 3034103
    (by decide) (by decide)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) a b c (by decide)
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
