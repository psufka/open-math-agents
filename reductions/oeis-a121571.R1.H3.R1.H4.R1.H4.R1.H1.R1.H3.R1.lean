import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 150994944).filter (fun q => 134217728≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=4894341
def H2 : Prop := ((range 167772160).filter (fun q => 150994944≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=4518387
def H3 : Prop := ((range 184549376).filter (fun q => 167772160≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=4225538
def H4 : Prop := ((range 209715200).filter (fun q => 184549376≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=5750271

section Proof
private theorem union_card (A B C D T : Finset ℕ) (F : ℕ → Prop)
    (a b c d : ℕ) (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (ma : ∀ q, q∈A ↔ q<a ∧ F q)
    (mb : ∀ q, q∈B ↔ a≤q ∧ q<b ∧ F q)
    (mc : ∀ q, q∈C ↔ b≤q ∧ q<c ∧ F q)
    (md : ∀ q, q∈D ↔ c≤q ∧ q<d ∧ F q)
    (mt : ∀ q, q∈T ↔ q<d ∧ F q) :
    T.card = A.card+B.card+C.card+D.card := by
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
  have all : T = ((A ∪ B) ∪ C) ∪ D := by
    apply Finset.ext
    intro q
    rw [mem_union,mABC,md,mt]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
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
  have dABCD : Disjoint ((A ∪ B) ∪ C) D := disjoint_left.mpr (by
    intro q h k
    have lo := ((mABC q).mp h).1
    have hi := ((md q).mp k).1
    omega)
  rw [all,card_union_of_disjoint dABCD,card_union_of_disjoint dABC,card_union_of_disjoint dAB]

private theorem combine_filters (P Q R S G F : ℕ → Prop)
    (dP : DecidablePred P) (dQ : DecidablePred Q) (dR : DecidablePred R)
    (dS : DecidablePred S) (dG : DecidablePred G)
    (a b c d n U V W X answer : ℕ) (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (mp : ∀ q, P q ↔ 0≤q ∧ F q)
    (mq : ∀ q, Q q ↔ a≤q ∧ F q)
    (mr : ∀ q, R q ↔ b≤q ∧ F q)
    (ms : ∀ q, S q ↔ c≤q ∧ F q)
    (mg : ∀ q, (q<n ∧ G q) ↔ q<d ∧ F q)
    (pu : (@Finset.filter ℕ P dP (range a)).card=U)
    (qv : (@Finset.filter ℕ Q dQ (range b)).card=V)
    (rw' : (@Finset.filter ℕ R dR (range c)).card=W)
    (sx : (@Finset.filter ℕ S dS (range d)).card=X)
    (total : U+V+W+X=answer) :
    (@Finset.filter ℕ G dG (range n)).card=answer := by
  let A := @Finset.filter ℕ P dP (range a)
  let B := @Finset.filter ℕ Q dQ (range b)
  let C := @Finset.filter ℕ R dR (range c)
  let D := @Finset.filter ℕ S dS (range d)
  let T := @Finset.filter ℕ G dG (range n)
  have ma (q : ℕ) : q∈A ↔ q<a ∧ F q := by
    simp only [A,mem_filter,mem_range,mp q,Nat.zero_le,true_and]
  have mb (q : ℕ) : q∈B ↔ a≤q ∧ q<b ∧ F q := by
    simp only [B,mem_filter,mem_range,mq q]
    tauto
  have mc (q : ℕ) : q∈C ↔ b≤q ∧ q<c ∧ F q := by
    simp only [C,mem_filter,mem_range,mr q]
    tauto
  have md (q : ℕ) : q∈D ↔ c≤q ∧ q<d ∧ F q := by
    simp only [D,mem_filter,mem_range,ms q]
    tauto
  have mt (q : ℕ) : q∈T ↔ q<d ∧ F q := by
    simpa only [T,mem_filter,mem_range] using mg q
  have together := union_card A B C D T F a b c d ab bc cd ma mb mc md mt
  have aCard : A.card=U := pu
  have bCard : B.card=V := qv
  have cCard : C.card=W := rw'
  have dCard : D.card=X := sx
  rw [aCard,bCard,cCard,dCard] at together
  exact together.trans total


set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro a b c d
  unfold H1 at a
  unfold H2 at b
  unfold H3 at c
  unfold H4 at d
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3
  exact combine_filters
    (fun q => 134217728≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 150994944≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 167772160≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 184549376≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 134217728≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 134217728≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    _ _ _ _ _ 150994944 167772160 184549376 209715200 209715200 4894341 4518387 4225538 5750271 19388537
    (by decide) (by decide) (by decide)
    (by intro q; simp only [Nat.zero_le,true_and])
    (by
      intro q
      constructor
      · rintro ⟨h,p⟩
        exact ⟨h,by omega,p⟩
      · rintro ⟨h,_,p⟩
        exact ⟨h,p⟩)
    (by
      intro q
      constructor
      · rintro ⟨h,p⟩
        exact ⟨h,by omega,p⟩
      · rintro ⟨h,_,p⟩
        exact ⟨h,p⟩)
    (by
      intro q
      constructor
      · rintro ⟨h,p⟩
        exact ⟨h,by omega,p⟩
      · rintro ⟨h,_,p⟩
        exact ⟨h,p⟩)
    (fun _ => Iff.rfl) a b c d (by decide)
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
