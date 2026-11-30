import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 176160768≤q → q<184549376 → ((fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+149)) q ↔ (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈([176594113,178233048,178476462,179132571,180115397,180715229,180771506,181176037,181189900,181873231,182490675,182529340,182597578,182637817,182828835,183058386,183253687,183312496,183385352,183707582,183714495,184276752,184355412,184373024,184411689,184467017] : List ℕ)) q)

def H2 : Prop := ((range 8388608).filter (fun i => ¬ (fun q : ℕ => (fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ q∈([176594113,178233048,178476462,179132571,180115397,180715229,180771506,181176037,181189900,181873231,182490675,182529340,182597578,182637817,182828835,183058386,183253687,183312496,183385352,183707582,183714495,184276752,184355412,184373024,184411689,184467017] : List ℕ)) (176160768+i))).card = 8331158

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro classified count
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1
  unfold H2 at count
  refine (congrArg Finset.card ?_).trans count
  ext i
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨inside, missing⟩
    exact ⟨inside, fun found => missing ((classified (176160768+i) (by omega) (by omega)).2 found)⟩
  · rintro ⟨inside, missing⟩
    exact ⟨inside, fun found => missing ((classified (176160768+i) (by omega) (by omega)).1 found)⟩
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
