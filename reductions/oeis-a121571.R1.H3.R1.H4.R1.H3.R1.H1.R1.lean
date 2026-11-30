import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 260055827).filter (fun q => 240*q+67 ≤ 340250525752 ∧ 0 < 240*q+67 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=227394053
def H2 : Prop := ∀ q < 260055827, OMA.S_oeis_a121571.Rep (240*q+148) ↔ OMA.S_oeis_a121571.Rep (240*q+67) ∨ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2)
def H3 : Prop := ((range 260055827).filter (fun q => (q<156659319) ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=74158
def H4 : Prop := ((range 260055827).filter (fun q => (156659319≤q) ∧ (2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))).card=21871

section Proof
set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1.H1 := by
  classical
  intro high bridge lowPart highPart
  let side (q : ℕ) : Prop := 2≤q ∧ ∃ s ⊆ ((range 764).filter (fun p => 7≤p ∧ p.Prime)), s.card=3 ∧ (∑ p ∈ s,p^4/240)=q-2
  let h := (range 260055827).filter (fun q =>
    240*q+67 ≤ 340250525752 ∧ 0 < 240*q+67 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))
  let l := (range 260055827).filter (fun q =>
    240*q+148 ≤ 340250525752 ∧ 0 < 240*q+148 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+148))
  let bonus := (range 260055827).filter (fun q => side q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))
  let early := (range 260055827).filter (fun q => q<156659319 ∧ side q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))
  let late := (range 260055827).filter (fun q => 156659319≤q ∧ side q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+67))
  have mainPartition : h = l ∪ bonus := by
    ext q
    simp only [h,l,bonus,mem_union,mem_filter,mem_range]
    constructor
    · rintro ⟨inside, _, _, no⟩
      by_cases hit : OMA.S_oeis_a121571.Rep (240*q+148)
      · rcases (bridge q inside).mp hit with old | new
        · exact False.elim (no old)
        · exact Or.inr ⟨inside,new,no⟩
      · exact Or.inl ⟨inside,by omega,by omega,hit⟩
    · rintro (⟨inside,_,_,no⟩ | ⟨inside,_,no⟩)
      · exact ⟨inside,by omega,by omega,fun yes => no ((bridge q inside).mpr (Or.inl yes))⟩
      · exact ⟨inside,by omega,by omega,no⟩
  have mainDisjoint : Disjoint l bonus := by
    apply Finset.disjoint_left.mpr
    intro q hl hb
    have info := mem_filter.mp hb
    exact (mem_filter.mp hl).2.2.2 ((bridge q (mem_range.mp info.1)).mpr (Or.inr info.2.1))
  have parts : bonus = early ∪ late := by
    ext q
    by_cases below : q<156659319
    · simp [bonus,early,late,below,show ¬156659319≤q by omega]
    · simp [bonus,early,late,below,show 156659319≤q by omega]
  have separate : Disjoint early late := by
    apply Finset.disjoint_left.mpr
    intro q a b
    have lo := (mem_filter.mp a).2.1
    have hi := (mem_filter.mp b).2.1
    omega
  have total := (congrArg card mainPartition).trans (card_union_of_disjoint mainDisjoint)
  have extra := (congrArg card parts).trans (card_union_of_disjoint separate)
  have highValue : h.card=227394053 := high
  have earlyValue : early.card=74158 := lowPart
  have lateValue : late.card=21871 := highPart
  show l.card=227298024
  omega
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1
