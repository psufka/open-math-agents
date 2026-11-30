import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 67108864).filter (fun q => 0≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=31631304

def H2 : Prop := ((range 134217728).filter (fun q => 67108864≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=21894346

def H3 : Prop := ((range 209715200).filter (fun q => 134217728≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=19388537

def H4 : Prop := ((range 349593503).filter (fun q => 209715200≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=20168743

section Proof
private theorem filter_cut (F : ℕ → Prop) (a b : ℕ) (ab : a≤b) :
    ((range b).filter F).card = ((range a).filter F).card +
      ((range b).filter (fun q => a≤q ∧ F q)).card := by
  classical
  have join : (range a).filter F ∪ (range b).filter (fun q => a≤q ∧ F q) =
      (range b).filter F := by
    ext q
    simp only [mem_union,mem_filter,mem_range]
    by_cases h : F q
    · simp only [h,and_true]
      omega
    · simp [h]
  have sep : Disjoint ((range a).filter F) ((range b).filter (fun q => a≤q ∧ F q)) := by
    apply disjoint_left.mpr
    intro q l r
    have lo := mem_range.mp (mem_filter.mp l).1
    have hi := (mem_filter.mp r).2.1
    omega
  exact (congrArg card join).symm.trans (card_union_of_disjoint sep)

private theorem combine (F : ℕ → Prop) (a b c d U V W X : ℕ)
    (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (u : ((range a).filter (fun q => 0≤q ∧ F q)).card=U)
    (v : ((range b).filter (fun q => a≤q ∧ F q)).card=V)
    (w : ((range c).filter (fun q => b≤q ∧ F q)).card=W)
    (x : ((range d).filter (fun q => c≤q ∧ F q)).card=X) :
    ((range d).filter F).card=U+V+W+X := by
  simp only [Nat.zero_le,true_and] at u
  have e1 := filter_cut F a b ab
  have e2 := filter_cut F b c bc
  have e3 := filter_cut F c d cd
  rw [u,v] at e1
  rw [e1,w] at e2
  rw [e2,x] at e3
  exact e3

private theorem filter_membership (a : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ q, P q ↔ Q q) :
    ((range a).filter P).card=((range a).filter Q).card := by
  apply congrArg Finset.card
  ext q
  simp only [Finset.mem_filter,h q]

private theorem combine_predicates
    (A B C D F : ℕ → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D]
    (resultDecidable : DecidablePred F)
    (a b c d U V W X answer : ℕ)
    (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (alignA : ∀ q, A q ↔ 0≤q ∧ F q)
    (alignB : ∀ q, B q ↔ a≤q ∧ F q)
    (alignC : ∀ q, C q ↔ b≤q ∧ F q)
    (alignD : ∀ q, D q ↔ c≤q ∧ F q)
    (u : ((range a).filter A).card=U)
    (v : ((range b).filter B).card=V)
    (w : ((range c).filter C).card=W)
    (x : ((range d).filter D).card=X)
    (total : U+V+W+X=answer) :
    (@Finset.filter ℕ F resultDecidable (range d)).card=answer := by
  have u' := (filter_membership a A (fun q => 0≤q ∧ F q) alignA).symm.trans u
  have v' := (filter_membership b B (fun q => a≤q ∧ F q) alignB).symm.trans v
  have w' := (filter_membership c C (fun q => b≤q ∧ F q) alignC).symm.trans w
  have x' := (filter_membership d D (fun q => c≤q ∧ F q) alignD).symm.trans x
  have count := combine F a b c d U V W X ab bc cd u' v' w' x'
  have transport := @filter_membership d F F resultDecidable (fun q => Classical.propDecidable (F q)) (fun _ => Iff.rfl)
  exact transport.trans (count.trans total)

set_option maxRecDepth 4000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro u v w x
  unfold H1 at u
  unfold H2 at v
  unfold H3 at w
  unfold H4 at x
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1.H1
  exact combine_predicates
    (fun q => 0≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 67108864≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 134217728≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 209715200≤q ∧ 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    (fun q => 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))
    inferInstance 67108864 134217728 209715200 349593503 31631304 21894346 19388537 20168743 93082930
    (by decide) (by decide) (by decide)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    u v w x (by decide)
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1
