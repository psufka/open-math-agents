import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 260055827).filter (fun q => 257322615≤q ∧ (∃ t ∈ (List.range 92).sublistsLen 3, q = (t.map v).sum + 2))).card=1034

def H2 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∃ P : Finset ℕ, P.card=1034 ∧ ∀ q∈P, (257322615≤q ∧ q<260055827) ∧ (∃ t ∈ (List.range 92).sublistsLen 3, q = (t.map v).sum + 2) ∧ (∃ k ≤ 8, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)

section Proof

private theorem closePage (B S H : ℕ → Prop) (L R P : Finset ℕ) (n : ℕ)
    (lCount : L.card=n) (pCount : P.card=n)
    (inL : ∀ q, q∈L ↔ B q ∧ S q)
    (inR : ∀ q, q∈R ↔ B q ∧ S q ∧ ¬H q)
    (pProof : ∀ q∈P, B q ∧ S q ∧ H q) : R.card=0 := by
  have pL : P⊆L := fun q mem =>
    let yes := pProof q mem
    (inL q).mpr ⟨yes.1,yes.2.1⟩
  have same : P=L := Finset.eq_of_subset_of_card_le pL (lCount.trans pCount.symm).le
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q mem
  have no := (inR q).mp mem
  have low : q∈L := (inL q).mpr ⟨no.1,no.2.1⟩
  have good : q∈P := same.symm ▸ low
  exact no.2.2 (pProof q good).2.2

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro count witness
  unfold H1 at count
  unfold H2 at witness
  obtain ⟨P,card,proof⟩ := witness
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  refine closePage (fun q => 257322615≤q ∧ q<260055827) (fun q => (∃ t ∈ (List.range 92).sublistsLen 3, q = (t.map v).sum + 2))
    (fun q => (∃ k ≤ 8, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)) _ _ P 1034 count card ?_ ?_ proof
  · intro q
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨upper,lower,hit⟩
      exact ⟨⟨lower,upper⟩,hit⟩
    · rintro ⟨⟨lower,upper⟩,hit⟩
      exact ⟨upper,lower,hit⟩
  · intro q
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨upper,lower,hit,absent⟩
      exact ⟨⟨lower,upper⟩,hit,absent⟩
    · rintro ⟨⟨lower,upper⟩,hit,absent⟩
      exact ⟨upper,lower,hit,absent⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
