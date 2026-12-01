import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q : ℕ, 219892838 ≤ q → q < 220293709 → (∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2) → (q ∈ ([] : List ℕ) ↔ (∃ k : ℕ, 1 ≤ k ∧ k ≤ 1 ∧ ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))

def H2 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q : ℕ, 219892838 ≤ q → q < 220293709 → (∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2) → (q ∈ ([219895666,219904493,220154145] : List ℕ) ↔ (∃ k : ℕ, 2 ≤ k ∧ k ≤ 2 ∧ ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hyp1 hyp2
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2]
  intro q lo hi both
  dsimp only [H1] at hyp1
  have bound1 := hyp1 q lo hi both
  dsimp only [H2] at hyp2
  have bound2 := hyp2 q lo hi both

  let xs := ([219895666,219904493,220154145] : List ℕ)
  let ys := ([] : List ℕ) ++ ([219895666,219904493,220154145] : List ℕ)
  have forward : xs.all (fun x => ys.contains x) = true := by decide +kernel
  have reverse : ys.all (fun y => xs.contains y) = true := by decide +kernel
  have lists : q ∈ xs ↔ q ∈ ys := ⟨
    fun m => List.contains_iff_mem.mp (List.all_eq_true.mp forward q m),
    fun m => List.contains_iff_mem.mp (List.all_eq_true.mp reverse q m)⟩
  rw [lists]
  simp only [ys,List.mem_append]
  constructor
  · intro member
    rcases member with (m1|m2)
    · obtain ⟨x,lo,hi,e⟩ := bound1.mp m1
      exact ⟨x,by omega,by omega,e⟩
    · obtain ⟨x,lo,hi,e⟩ := bound2.mp m2
      exact ⟨x,by omega,by omega,e⟩
  · rintro ⟨x,lb,ub,e⟩
    have cases : x = 1 ∨ x = 2 := by omega
    rcases cases with rfl|rfl
    · exact Or.inl (bound1.mpr ⟨1,by decide,by decide,e⟩)
    · exact Or.inr (bound2.mpr ⟨2,by decide,by decide,e⟩)

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
