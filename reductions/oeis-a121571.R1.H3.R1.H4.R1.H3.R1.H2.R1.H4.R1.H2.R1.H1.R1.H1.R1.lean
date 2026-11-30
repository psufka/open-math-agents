import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q : ℕ, 176160768≤q → q<184549376 → (OMA.S_oeis_a121571.Rep (240*q+149) ↔ ((fun q : ℕ => 2≤q ∧ ∃ s : Finset ℕ, s ⊆ (range 459).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=4 ∧ (∑ p ∈ s, p^4 / 240)=q-2) q ∨ (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=52 ∧ (∑ p ∈ s, p^4 / 240)=q) q))

def H2 : Prop := ∀ q : ℕ, 176160768≤q → q<184549376 → (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=52 ∧ (∑ p ∈ s, p^4 / 240)=q) q → q ∈ ([176594113,178233048,178476462,179132571,180115397,180715229,180771506,181176037,181189900,181873231,182490675,182529340,182597578,182637817,182828835,183058386,183253687,183312496,183385352,183707582,183714495,184276752,184355412,184373024,184411689,184467017] : List ℕ)

def H3 : Prop := ∀ q : ℕ, 176160768≤q → q<184549376 → q ∈ ([176594113,178233048,178476462,179132571,180115397,180715229,180771506,181176037,181189900,181873231,182490675,182529340,182597578,182637817,182828835,183058386,183253687,183312496,183385352,183707582,183714495,184276752,184355412,184373024,184411689,184467017] : List ℕ) → (fun q : ℕ => ∃ s : Finset ℕ, s ⊆ (range 764).filter (fun p => 7≤p ∧ p.Prime) ∧ s.card=52 ∧ (∑ p ∈ s, p^4 / 240)=q) q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro physical forward backward q lo hi
  exact (physical q lo hi).trans (or_congr Iff.rfl ⟨forward q lo hi, backward q lo hi⟩)
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
