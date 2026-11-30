import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Finset

open scoped Classical

private theorem removeHead (a : ℕ) (tail : List ℕ) (s : Finset ℕ)
    (within : s ⊆ (a :: tail).toFinset) :
    (s.erase a) ⊆ tail.toFinset ∧
      (s.erase a).card + (if a ∈ s then 1 else 0) = s.card ∧
      (∑ i ∈ s.erase a, i) + (if a ∈ s then a else 0) = ∑ i ∈ s, i := by
  have sub : (s.erase a) ⊆ tail.toFinset := by
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    rcases List.mem_cons.mp (List.mem_toFinset.mp (within mem)) with eq | inside
    · exact False.elim (ne eq)
    · exact List.mem_toFinset.mpr inside
  refine ⟨sub,?_,?_⟩
  · by_cases present : a ∈ s
    · have c := Finset.card_erase_of_mem present
      have p := Finset.card_pos.mpr ⟨a,present⟩
      rw [if_pos present, c]
      omega
    · rw [if_neg present, Finset.erase_eq_of_notMem present, Nat.add_zero]
  · by_cases present : a ∈ s
    · rw [if_pos present]
      exact Finset.sum_erase_add s (fun i => i) present
    · rw [if_neg present, Finset.erase_eq_of_notMem present, Nat.add_zero]

def H1 : Prop := ∀ x y : Finset ℕ, x ⊆ ([10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834] : List ℕ).toFinset → y ⊆ ([2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893] : List ℕ).toFinset →
  y.card = x.card + 0 → 4 ≤ y.card → y.card ≤ 4 → ∀ q ∈ ([203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266] : List ℕ), ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i))

def H2 : Prop := ∀ x y : Finset ℕ, x ⊆ ([10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834] : List ℕ).toFinset → y ⊆ ([2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893] : List ℕ).toFinset →
  y.card = x.card + 1 → 4 ≤ y.card → y.card ≤ 4 → ∀ q ∈ ([203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266] : List ℕ), ¬ (q = 149899531 + (∑ i ∈ x, i) + (∑ i ∈ y, i))

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro onSkip onPick x y hx hy same lower upper q hq bad
  obtain ⟨rest,size,total⟩ := removeHead 9778237 ([10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834] : List ℕ) x hx
  by_cases fixed : 9778237 ∈ x
  · simp only [if_pos fixed] at size total
    exact onPick _ y rest hy (by omega) lower upper q hq (by omega)
  · simp only [if_neg fixed, Nat.add_zero] at size total
    exact onSkip _ y rest hy (by omega) lower upper q hq (by omega)

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
