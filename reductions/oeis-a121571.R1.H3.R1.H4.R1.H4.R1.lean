import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1


namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 349593503).filter (fun q => 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=93082930

def H2 : Prop := ((Finset.range 388418762).filter (fun q => 240*q+152 ≤ 340250525752 ∧ 0 < 240*q+152 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+152))).card=3034126

section Proof

private noncomputable def rowCount (r n : ℕ) : ℕ :=
  ((range n).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

private def width (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,349593503,388418762] : List ℕ)[r]?.getD 0
private def active : Finset ℕ := {151,152}

private theorem active_sum (f : ℕ → ℕ) : (∑ r ∈ active, f r) = f 151 + (f 152) := by
  unfold active
  rw [Finset.sum_insert (by decide : 151 ∉ ({152} : Finset ℕ)), Finset.sum_singleton]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem supported_checked :
    (List.range 240).all (fun r => decide (r ∈ active ∨ width r = 0)) = true := by decide +kernel

private theorem absent_width (r : ℕ) (hr : r ∈ range 240) (outside : r ∉ active) : width r=0 := by
  have inside : r ∈ List.range 240 := List.mem_range.mpr (Finset.mem_range.mp hr)
  have check := List.all_eq_true.mp supported_checked r inside
  exact (of_decide_eq_true check).resolve_left outside

private theorem row_zero (r : ℕ) : rowCount r 0=0 := by
  simp [rowCount]

private theorem support_sum :
    (∑ r ∈ active, rowCount r (width r)) =
      ∑ r ∈ range 240, rowCount r (width r) := by
  have subset : active ⊆ range 240 := by decide
  apply Finset.sum_subset subset
  intro r hr outside
  exact (congrArg (rowCount r) (absent_width r hr outside)).trans (row_zero r)

set_option maxRecDepth 10000 in
private theorem cutoff151 : width 151=349593503 := by decide +kernel

private theorem from151 (h : H1) : rowCount 151 (width 151)=93082930 :=
  (congrArg (rowCount 151) cutoff151).trans
    (show rowCount 151 349593503=93082930 from h)

set_option maxRecDepth 10000 in
private theorem cutoff152 : width 152=388418762 := by decide +kernel

private theorem from152 (h : H2) : rowCount 152 (width 152)=3034126 :=
  (congrArg (rowCount 152) cutoff152).trans
    (show rowCount 152 388418762=3034126 from h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H4 := by
  intro a b
  change (∑ r ∈ range 240, rowCount r (width r)) = 96117056
  have at151 := from151 a
  have at152 := from152 b
  calc
    _ = (∑ r ∈ active, rowCount r (width r)) := support_sum.symm
    _ = rowCount 151 (width 151) + (rowCount 152 (width 152)) := active_sum _
    _ = 93082930 + (3034126) := congrArg₂ (· + ·) at151 (at152)
    _ = 96117056 := by decide

end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1
