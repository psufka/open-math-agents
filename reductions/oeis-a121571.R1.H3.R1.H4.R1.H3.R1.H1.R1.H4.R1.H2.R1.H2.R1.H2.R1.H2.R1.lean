import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 196898389).filter (fun q => 194529437≤q ∧ (∃ t ∈ (List.range 88).sublistsLen 3, q = (t.map v).sum + 2))).card = 735

def H2 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q ∈ ([195721663,196385275] : List ℕ), (194529437≤q ∧ q<196898389) ∧ (∃ t ∈ (List.range 88).sublistsLen 3, q = (t.map v).sum + 2) ∧ (∃ k ≤ 5, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum)

def H3 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q, 194529437≤q → q<196898389 → (∃ t ∈ (List.range 88).sublistsLen 3, q = (t.map v).sum + 2) → (∃ k ≤ 5, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum) → q ∈ ([195721663,196385275] : List ℕ)

section Proof
private theorem difference (L R P : Finset ℕ) (B S H : ℕ → Prop)
    (total : L.card=735) (hit : P.card=2)
    (inL : ∀ q, q∈L ↔ B q ∧ S q)
    (inR : ∀ q, q∈R ↔ B q ∧ S q ∧ ¬ H q)
    (inP : ∀ q, q∈P ↔ B q ∧ S q ∧ H q) : R.card=733 := by
  have sub : P⊆L := fun q h =>
    let p := (inP q).mp h
    (inL q).mpr ⟨p.1,p.2.1⟩
  have same : R=L \ P := by
    apply Finset.ext
    intro q
    rw [inR,mem_sdiff,inL,inP]
    constructor
    · rintro ⟨b,s,miss⟩
      exact ⟨⟨b,s⟩,fun hit => miss hit.2.2⟩
    · rintro ⟨⟨b,s⟩,miss⟩
      exact ⟨b,s,fun hit => miss ⟨b,s,hit⟩⟩
  have cards := Finset.card_sdiff_add_card_eq_card sub
  rw [← same,hit,total] at cards
  exact Nat.add_right_cancel (cards.trans (show 735 = 733+2 by decide))

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro total yes complete
  unfold H1 at total
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  let S (q : ℕ) : Prop := ∃ t ∈ (List.range 88).sublistsLen 3, q = (t.map v).sum + 2
  let H (q : ℕ) : Prop := ∃ k ≤ 5, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum
  let B (q : ℕ) : Prop := 194529437≤q ∧ q<196898389
  let P := ([195721663,196385275] : List ℕ).toFinset
  refine difference _ _ P B S H total (by decide) ?_ ?_ ?_
  · intro q
    simp only [B,S,mem_filter,mem_range]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨b,a⟩,c⟩, fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩⟩
  · intro q
    simp only [B,S,H,mem_filter,mem_range]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨b,a⟩,c,d⟩, fun ⟨⟨a,b⟩,c,d⟩ => ⟨b,a,c,d⟩⟩
  · intro q
    exact ⟨fun h => yes q (List.mem_toFinset.mp h),
      fun ⟨⟨a,b⟩,s,h⟩ => List.mem_toFinset.mpr (complete q a b s h)⟩

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
