import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 1398101).filter (fun i => ¬ (fun q : ℕ => (let v (i : ℕ) := ((#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677] : Array ℕ)[i]?.getD 0)^4/240; ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 120 ∧ v i+v j+v k+v l = q) ∨ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ)) (893386752+i))).card = 1389863

def H2 : Prop := ((range 1398101).filter (fun i => ¬ (fun q : ℕ => (let v (i : ℕ) := ((#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677] : Array ℕ)[i]?.getD 0)^4/240; ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 120 ∧ v i+v j+v k+v l = q) ∨ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ)) (894784853+i))).card = 1388827

def H3 : Prop := ((range 1398102).filter (fun i => ¬ (fun q : ℕ => (let v (i : ℕ) := ((#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677] : Array ℕ)[i]?.getD 0)^4/240; ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 120 ∧ v i+v j+v k+v l = q) ∨ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ)) (896182954+i))).card = 1389913

def H4 : Prop := ∀ q : ℕ, 893386752 ≤ q → q<897581056 → ((fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4/240)=q) q ↔ (let v (i : ℕ) := ((#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677] : Array ℕ)[i]?.getD 0)^4/240; ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 120 ∧ v i+v j+v k+v l = q))

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total




set_option maxRecDepth 12000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 physical
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  let P : ℕ → Prop := (fun q : ℕ => (let v (i : ℕ) := ((#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677] : Array ℕ)[i]?.getD 0)^4/240; ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < 120 ∧ v i+v j+v k+v l = q) ∨ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ))
  have t2 := tally_join P 893386752 1398101 1398101 894784853 2796202 1389863 1388827 2778690
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans h1
      ext i
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h2
      ext i
      simp only [Finset.mem_filter] <;> rfl)
  have t3 := tally_join P 893386752 2796202 1398102 896182954 4194304 2778690 1389913 4168603
    (by decide) (by decide) (by decide) (by
      refine (congrArg Finset.card ?_).trans t2
      ext i
      simp only [Finset.mem_filter] <;> rfl) (by
      refine (congrArg Finset.card ?_).trans h3
      ext i
      simp only [Finset.mem_filter] <;> rfl)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2
  refine (congrArg Finset.card ?_).trans t3
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨inside,missing⟩
    have upper := Finset.mem_range.mp inside
    refine ⟨inside,?_⟩
    exact (or_congr (physical _ (by omega) (by omega)) Iff.rfl).not.mp missing
  · rintro ⟨inside,missing⟩
    have upper := Finset.mem_range.mp inside
    refine ⟨inside,?_⟩
    exact (or_congr (physical _ (by omega) (by omega)) Iff.rfl).not.mpr missing
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
