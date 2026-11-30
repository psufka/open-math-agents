import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 162950775).filter (fun q => 156659319 ≤ q ∧ (∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 2257

def H2 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 169242231).filter (fun q => 162950775 ≤ q ∧ (∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 1819

def H3 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 175533687).filter (fun q => 169242231 ≤ q ∧ (∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 2263

def H4 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 181825143).filter (fun q => 175533687 ≤ q ∧ (∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 1561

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
    (a b c d e x y z w total : ℕ)
    (ab : a≤b) (bc : b≤c) (cd : c≤d) (de : d≤e)
    (A : ((range b).filter (fun q => a≤q ∧ P q)).card=x)
    (B : ((range c).filter (fun q => b≤q ∧ P q)).card=y)
    (C : ((range d).filter (fun q => c≤q ∧ P q)).card=z)
    (D : ((range e).filter (fun q => d≤q ∧ P q)).card=w)
    (number : x+y+z+w=total) :
    ((range e).filter (fun q => a≤q ∧ P q)).card=total := by
  have ab' := join P a b c ab bc
  have abc := join P a c d (ab.trans bc) cd
  have abcd := join P a d e (ab.trans (bc.trans cd)) de
  rw [abcd,abc,ab',A,B,C,D,number]

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  let P (q : ℕ) := (∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)
  unfold H1 at h1
  have p1 : ((range 162950775).filter (fun q => 156659319≤q ∧ P q)).card=2257 := by
    refine (congrArg Finset.card ?_).trans h1
    ext q
    simp only [mem_filter] <;> rfl
  unfold H2 at h2
  have p2 : ((range 169242231).filter (fun q => 162950775≤q ∧ P q)).card=1819 := by
    refine (congrArg Finset.card ?_).trans h2
    ext q
    simp only [mem_filter] <;> rfl
  unfold H3 at h3
  have p3 : ((range 175533687).filter (fun q => 169242231≤q ∧ P q)).card=2263 := by
    refine (congrArg Finset.card ?_).trans h3
    ext q
    simp only [mem_filter] <;> rfl
  unfold H4 at h4
  have p4 : ((range 181825143).filter (fun q => 175533687≤q ∧ P q)).card=1561 := by
    refine (congrArg Finset.card ?_).trans h4
    ext q
    simp only [mem_filter] <;> rfl
  have tally := combine P 156659319 162950775 169242231 175533687 181825143 2257 1819 2263 1561 7900
    (by decide) (by decide) (by decide) (by decide) p1 p2 p3 p4 (by decide)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2
  refine (congrArg Finset.card ?_).trans tally
  ext q
  simp only [mem_filter] <;> rfl

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
