import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 240545399).filter (fun q => 232156791≤q ∧ (∃ t ∈ (List.range 92).sublistsLen 3, q = (t.map v).sum + 2))).card=2324

def H2 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∃ P : Finset ℕ, P.card=1965 ∧ ∀ q∈P, (232156791≤q ∧ q<240545399) ∧ (∃ t ∈ (List.range 92).sublistsLen 3, q = (t.map v).sum + 2) ∧ (∃ k ≤ 8, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)

def H3 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∃ N : Finset ℕ, N.card=359 ∧ ∀ q∈N, (232156791≤q ∧ q<240545399) ∧ (∃ t ∈ (List.range 92).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 8, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)

section Proof

private theorem closePage (B S H : ℕ → Prop) (L R P N : Finset ℕ) (l p n : ℕ)
    (cardL : L.card=l) (cardP : P.card=p) (cardN : N.card=n) (nums : p+n=l)
    (inL : ∀ q, q∈L ↔ B q ∧ S q)
    (inR : ∀ q, q∈R ↔ B q ∧ S q ∧ ¬H q)
    (pProof : ∀ q∈P, B q ∧ S q ∧ H q)
    (nProof : ∀ q∈N, B q ∧ S q ∧ ¬H q) : R.card=n := by
  have pL : P⊆L := fun q mem =>
    let yes := pProof q mem
    (inL q).mpr ⟨yes.1,yes.2.1⟩
  have rL : R⊆L := fun q mem =>
    let no := (inR q).mp mem
    (inL q).mpr ⟨no.1,no.2.1⟩
  have nR : N⊆R := fun q mem => (inR q).mpr (nProof q mem)
  have separate : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    intro q hp hr
    exact ((inR q).mp hr).2.2 (pProof q hp).2.2
  apply Nat.le_antisymm
  · have contain : P ∪ R ⊆ L := Finset.union_subset pL rL
    have inequality := Finset.card_le_card contain
    rw [Finset.card_union_of_disjoint separate,cardP,cardL,←nums] at inequality
    exact Nat.le_of_add_le_add_left inequality
  · rw [←cardN]
    exact Finset.card_le_card nR

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro count yes no
  unfold H1 at count
  unfold H2 at yes
  unfold H3 at no
  obtain ⟨P,card,proof⟩ := yes
  obtain ⟨N,cardMissing,negative⟩ := no
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  refine closePage (fun q => 232156791≤q ∧ q<240545399) (fun q => (∃ t ∈ (List.range 92).sublistsLen 3, q = (t.map v).sum + 2))
    (fun q => (∃ k ≤ 8, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 26).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)) _ _ P N 2324 1965 359 count card cardMissing (by decide)
    ?_ ?_ proof negative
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
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
