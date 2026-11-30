import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1


namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 260055827).filter (fun q => 240*q+148 ≤ 340250525752 ∧ 0 < 240*q+148 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+148))).card=227298024

def H2 : Prop := ((Finset.range 285062583).filter (fun q => 240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=249169768

def H3 : Prop := ((Finset.range 319670158).filter (fun q => 240*q+150 ≤ 340250525752 ∧ 0 < 240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=247855669

section Proof

private def width (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,260055827,285062583,319670158] : List ℕ)[r]?.getD 0
private def active : Finset ℕ := {148,149,150}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem supported_checked :
    (List.range 240).all (fun r => decide (r ∈ active ∨ width r = 0)) = true := by decide +kernel

private theorem absent_width (r : ℕ) (hr : r ∈ range 240) (outside : r ∉ active) : width r=0 := by
  have inside : r ∈ List.range 240 := List.mem_range.mpr (Finset.mem_range.mp hr)
  have check := List.all_eq_true.mp supported_checked r inside
  exact (of_decide_eq_true check).resolve_left outside

private theorem support_sum (F : ℕ → ℕ → ℕ) (zero : ∀ r, F r 0=0) :
    (∑ r ∈ active, F r (width r)) = ∑ r ∈ range 240, F r (width r) := by
  have subset : active ⊆ range 240 := by decide
  apply Finset.sum_subset subset
  intro r hr outside
  exact (congrArg (F r) (absent_width r hr outside)).trans (zero r)

private theorem active_sum (f : ℕ → ℕ) :
    (∑ r ∈ active, f r) = f 148 + (f 149 + (f 150)) := by
  unfold active
  rw [Finset.sum_insert (by decide : 148 ∉ ({149,150} : Finset ℕ)),
    Finset.sum_insert (by decide : 149 ∉ ({150} : Finset ℕ)),
    Finset.sum_singleton]

set_option maxRecDepth 10000 in
private theorem cutoff148 : width 148=260055827 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem cutoff149 : width 149=285062583 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem cutoff150 : width 150=319670158 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem three_counts (F : ℕ → ℕ → ℕ) (zero : ∀ r, F r 0=0)
    (h148 : F 148 260055827=227298024)
    (h149 : F 149 285062583=249169768)
    (h150 : F 150 319670158=247855669) :
    (∑ r ∈ Finset.range 240, F r (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,260055827,285062583,319670158] : List ℕ)[r]?.getD 0)) = 724323461 := by
  change (∑ r ∈ range 240, F r (width r)) = 724323461
  have a := (congrArg (F 148) cutoff148).trans h148
  have b := (congrArg (F 149) cutoff149).trans h149
  have c := (congrArg (F 150) cutoff150).trans h150
  calc
    _ = ∑ r ∈ active, F r (width r) := (support_sum F zero).symm
    _ = F 148 (width 148) + (F 149 (width 149) + (F 150 (width 150))) := active_sum _
    _ = 227298024 + (249169768 + (247855669)) := congrArg₂ (· + ·) a (congrArg₂ (· + ·) b (c))
    _ = 724323461 := by decide

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H3 := by
  classical
  intro h148 h149 h150
  let F (r n : ℕ) := ((Finset.range n).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  exact three_counts F (fun r => by simp only [F, Finset.range_zero, Finset.filter_empty, Finset.card_empty]) h148 h149 h150

end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1
