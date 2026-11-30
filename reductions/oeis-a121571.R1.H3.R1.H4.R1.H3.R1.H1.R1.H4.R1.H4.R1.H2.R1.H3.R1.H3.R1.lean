import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
open Finset

def H1 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q∈([249070791,249422399] : List ℕ), ∀ k : ℕ, 1≤k → k≤3 → ¬ (∃ l ∈ (List.range 51).sublistsLen k, ∃ h ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (l.map (fun i => v 50 - v i)).sum + (h.map (fun i => v i - v 50)).sum)

def H2 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q∈([249070791,249422399] : List ℕ), ∀ k : ℕ, 4≤k → k≤5 → ¬ (∃ l ∈ (List.range 51).sublistsLen k, ∃ h ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (l.map (fun i => v 50 - v i)).sum + (h.map (fun i => v i - v 50)).sum)

def H3 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q∈([249070791,249422399] : List ℕ), ∀ k : ℕ, 6≤k → k≤7 → ¬ (∃ l ∈ (List.range 51).sublistsLen k, ∃ h ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (l.map (fun i => v 50 - v i)).sum + (h.map (fun i => v i - v 50)).sum)

def H4 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q∈([249070791,249422399] : List ℕ), ∀ k : ℕ, 8≤k → k≤8 → ¬ (∃ l ∈ (List.range 51).sublistsLen k, ∃ h ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (l.map (fun i => v 50 - v i)).sum + (h.map (fun i => v i - v 50)).sum)

section Proof
private theorem cut_mem (xs : List ℕ) (mask : ℕ) :
    xs.filter (fun i => mask.testBit i) ∈
      xs.sublistsLen (xs.filter (fun i => mask.testBit i)).length :=
  List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro small mid large eight
  unfold H1 at small
  unfold H2 at mid
  unfold H3 at large
  unfold H4 at eight
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3
  refine ⟨(([249070791,249422399] : List ℕ)).toFinset, by decide, ?_⟩
  intro q mem
  have has : q∈([249070791,249422399] : List ℕ) := List.mem_toFinset.mp mem
  have eqs : q=249070791 ∨ q=249422399 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using has
  refine ⟨?_,?_,?_⟩
  · rcases eqs with rfl | rfl <;> decide
  · rcases eqs with rfl | rfl
    · exact ⟨(List.range 92).filter (fun i => (618970019642760540553478144 : ℕ).testBit i),
        cut_mem _ _, by decide⟩
    · exact ⟨(List.range 92).filter (fun i => (309485009857374415499558912 : ℕ).testBit i),
        cut_mem _ _, by decide⟩
  · rintro ⟨k,upper,l,hl,h,hh,sum⟩
    by_cases zero : k=0
    · subst k
      have ln : l=[] := by simpa only [List.sublistsLen_zero,List.mem_singleton] using hl
      have hn : h=[] := by simpa only [List.sublistsLen_zero,List.mem_singleton] using hh
      simp only [ln,hn,List.map_nil,List.sum_nil,Nat.add_zero] at sum
      rcases eqs with eq | eq <;> omega
    by_cases h3 : k≤3
    · exact small q has k (by omega) h3 ⟨l,hl,h,hh,sum⟩
    by_cases h5 : k≤5
    · exact mid q has k (by omega) h5 ⟨l,hl,h,hh,sum⟩
    by_cases h7 : k≤7
    · exact large q has k (by omega) h7 ⟨l,hl,h,hh,sum⟩
    · exact eight q has k (by omega) upper ⟨l,hl,h,hh,sum⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
