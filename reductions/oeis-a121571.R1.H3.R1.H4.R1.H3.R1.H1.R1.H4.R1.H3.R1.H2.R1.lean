import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
    let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 215379575).filter (fun q => 206990967 ≤ q ∧ (∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 7, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 1973
def H2 : Prop :=
    let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 223768183).filter (fun q => 215379575 ≤ q ∧ (∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 7, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 1765
def H3 : Prop :=
    let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 232156791).filter (fun q => 223768183 ≤ q ∧ (∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 7, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 900

section Proof

private theorem join (R : ℕ → Prop) [DecidablePred R] (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    ((range c).filter (fun q => a ≤ q ∧ R q)).card =
    ((range b).filter (fun q => a ≤ q ∧ R q)).card +
    ((range c).filter (fun q => b ≤ q ∧ R q)).card := by
  have sep : Disjoint ((range b).filter (fun q => a ≤ q ∧ R q))
      ((range c).filter (fun q => b ≤ q ∧ R q)) := by
    apply disjoint_left.mpr
    intro q l r
    have ll := mem_range.mp (mem_filter.mp l).1
    have rr := (mem_filter.mp r).2.1
    omega
  have split : (range c).filter (fun q => a ≤ q ∧ R q) =
      (range b).filter (fun q => a ≤ q ∧ R q) ∪
      (range c).filter (fun q => b ≤ q ∧ R q) := by
    ext q
    simp only [mem_filter,mem_range,mem_union]
    constructor
    · intro h
      by_cases inside : q < b
      · exact Or.inl ⟨inside,h.2⟩
      · exact Or.inr ⟨h.1,by omega,h.2.2⟩
    · rintro (⟨lt,lo,hit⟩ | ⟨lt,lo,hit⟩)
      · exact ⟨by omega,lo,hit⟩
      · exact ⟨lt,by omega,hit⟩
  rw [split,Finset.card_union_of_disjoint sep]

set_option maxHeartbeats 0 in

private theorem combine (P : ℕ → Prop) [DecidablePred P]
    (a b c d x y z total : ℕ)
    (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (A : ((range b).filter (fun q => a≤q ∧ P q)).card=x)
    (B : ((range c).filter (fun q => b≤q ∧ P q)).card=y)
    (C : ((range d).filter (fun q => c≤q ∧ P q)).card=z)
    (number : x+y+z=total) :
    ((range d).filter (fun q => a≤q ∧ P q)).card=total := by
  have abc := join P a c d (ab.trans bc) cd
  have ab' := join P a b c ab bc
  rw [abc,ab',A,B,C,number]


set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  let P (q : ℕ) : Prop := (∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 7, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)
  unfold H1 at h1
  have c1 : ((range 215379575).filter (fun q => 206990967≤q ∧ P q)).card=1973 := by
    refine (congrArg Finset.card ?_).trans h1
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl
  unfold H2 at h2
  have c2 : ((range 223768183).filter (fun q => 215379575≤q ∧ P q)).card=1765 := by
    refine (congrArg Finset.card ?_).trans h2
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl
  unfold H3 at h3
  have c3 : ((range 232156791).filter (fun q => 223768183≤q ∧ P q)).card=900 := by
    refine (congrArg Finset.card ?_).trans h3
    apply Finset.ext
    intro q
    simp only [mem_filter] <;> rfl
  have count := combine P 206990967 215379575 223768183 232156791 1973 1765 900 4638
    (by decide) (by decide) (by decide) c1 c2 c3 (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2
  refine (congrArg Finset.card ?_).trans count
  apply Finset.ext
  intro q
  simp only [mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
