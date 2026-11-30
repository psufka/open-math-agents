import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1


namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 193047592).filter (fun q => 240*q+145 ≤ 340250525752 ∧ 0 < 240*q+145 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+145))).card=167580748

def H2 : Prop := ((Finset.range 212128782).filter (fun q => 240*q+146 ≤ 340250525752 ∧ 0 < 240*q+146 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+146))).card=185810429

def H3 : Prop := ((Finset.range 236760139).filter (fun q => 240*q+147 ≤ 340250525752 ∧ 0 < 240*q+147 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+147))).card=205687352

section Proof

private noncomputable def rowCount (r n : ℕ) : ℕ :=
  ((range n).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

private def width (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,193047592,212128782,236760139] : List ℕ)[r]?.getD 0
private def active : Finset ℕ := {145,146,147}

private theorem active_sum (f : ℕ → ℕ) : (∑ r ∈ active, f r) = f 145 + (f 146 + (f 147)) := by
  unfold active
  rw [Finset.sum_insert (by decide : 145 ∉ ({146,147} : Finset ℕ)), Finset.sum_insert (by decide : 146 ∉ ({147} : Finset ℕ)), Finset.sum_singleton]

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
private theorem cutoff145 : width 145=193047592 := by decide +kernel

private theorem from145 (h : H1) : rowCount 145 (width 145)=167580748 :=
  (congrArg (rowCount 145) cutoff145).trans
    (show rowCount 145 193047592=167580748 from h)

set_option maxRecDepth 10000 in
private theorem cutoff146 : width 146=212128782 := by decide +kernel

private theorem from146 (h : H2) : rowCount 146 (width 146)=185810429 :=
  (congrArg (rowCount 146) cutoff146).trans
    (show rowCount 146 212128782=185810429 from h)

set_option maxRecDepth 10000 in
private theorem cutoff147 : width 147=236760139 := by decide +kernel

private theorem from147 (h : H3) : rowCount 147 (width 147)=205687352 :=
  (congrArg (rowCount 147) cutoff147).trans
    (show rowCount 147 236760139=205687352 from h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H2 := by
  intro a b c
  change (∑ r ∈ range 240, rowCount r (width r)) = 559078529
  have at145 := from145 a
  have at146 := from146 b
  have at147 := from147 c
  calc
    _ = (∑ r ∈ active, rowCount r (width r)) := support_sum.symm
    _ = rowCount 145 (width 145) + (rowCount 146 (width 146) + (rowCount 147 (width 147))) := active_sum _
    _ = 167580748 + (185810429 + (205687352)) := congrArg₂ (· + ·) at145 (congrArg₂ (· + ·) at146 (at147))
    _ = 559078529 := by decide

end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1
