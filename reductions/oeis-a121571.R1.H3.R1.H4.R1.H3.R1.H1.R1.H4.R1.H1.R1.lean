import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ∀ q, 156659319 ≤ q → q < 181825143 →
    (((∃ s ⊆ ((range 764).filter (fun p => 7 ≤ p ∧ p.Prime)), s.card = 3 ∧ (∑ p ∈ s, p^4/240) = q-2)) ↔ (∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2)) ∧ ((OMA.S_oeis_a121571.Rep (240*q+67)) ↔ (∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))

def H2 : Prop :=
  let v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240
  ((range 181825143).filter (fun q => 156659319 ≤ q ∧ (∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2) ∧ ¬ (∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum))).card = 7900

section Proof
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro classify count
  unfold H1 at classify
  unfold H2 at count
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hb, ha, ⟨_, low⟩, missing⟩
    have facts := classify q ha hb
    exact ⟨hb, ha, facts.1.mp low, fun y => missing (facts.2.mpr y)⟩
  · rintro ⟨hb, ha, low, missing⟩
    have facts := classify q ha hb
    exact ⟨hb, ha, ⟨by omega, facts.1.mpr low⟩, fun y => missing (facts.2.mp y)⟩
end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
