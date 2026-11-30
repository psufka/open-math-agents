import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 193047592).filter (fun q =>
  240*q+64 ≤ 340250525752 ∧ 0 < 240*q+64 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+64))).card=167580749

def H2 : Prop := (∀ q : ℕ, q<193047592 →
  OMA.S_oeis_a121571.Rep (240*q+145) ↔ q=2 ∨ OMA.S_oeis_a121571.Rep (240*q+64)) ∧
  ¬ OMA.S_oeis_a121571.Rep (240*2+64)

section Proof

private theorem singleton_correction (P Q : ℕ → Prop)
    (next : ∀ q<193047592, Q q ↔ q=2 ∨ P q)
    (newValue : ¬ P 2)
    (high : ((range 193047592).filter (fun q =>
      240*q+64 ≤ 340250525752 ∧ 0 < 240*q+64 ∧ ¬ P q)).card=167580749) :
    ((range 193047592).filter (fun q =>
      240*q+145 ≤ 340250525752 ∧ 0 < 240*q+145 ∧ ¬ Q q)).card=167580748 := by
  let old := (range 193047592).filter (fun q =>
    240*q+64 ≤ 340250525752 ∧ 0 < 240*q+64 ∧ ¬ P q)
  have fromRange : (2 : ℕ) ∈ range 193047592 :=
    mem_range.mpr (by decide : (2 : ℕ) < 193047592)
  have found : 2∈old := mem_filter.mpr ⟨fromRange,
    (by decide : 240*2+64 ≤ 340250525752), (by decide : 0 < 240*2+64), newValue⟩
  have same : (range 193047592).filter (fun q =>
      240*q+145 ≤ 340250525752 ∧ 0 < 240*q+145 ∧ ¬ Q q) = old.erase 2 := by
    ext q
    simp only [old, mem_erase, mem_filter, mem_range]
    by_cases h : q<193047592
    · rw [next q h]
      have h64 : 240*q+64 ≤ 340250525752 := by omega
      have h145 : 240*q+145 ≤ 340250525752 := by omega
      have p64 : 0 < 240*q+64 := by omega
      have p145 : 0 < 240*q+145 := by omega
      simp [h,h64,h145,p64,p145,not_or,and_comm]
    · simp [h]
  have count : old.card=167580749 := high
  rw [same,card_erase_of_mem found,count] <;> decide

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro high support
  exact singleton_correction
    (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+64))
    (fun q : ℕ => OMA.S_oeis_a121571.Rep (240*q+145))
    support.1 support.2 high

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H1_R1
