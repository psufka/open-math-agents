import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1


namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 260055827).filter (fun q => 240*q+148 ≤ 340250525752 ∧ 0 < 240*q+148 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+148))).card=227298024

def H2 : Prop := ((Finset.range 285062583).filter (fun q => 240*q+149 ≤ 340250525752 ∧ 0 < 240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=249169768

def H3 : Prop := ((Finset.range 319670158).filter (fun q => 240*q+150 ≤ 340250525752 ∧ 0 < 240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=247855669

section Proof

private noncomputable def rowCount (r n : ℕ) : ℕ :=
  ((range n).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

private def width (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,260055827,285062583,319670158] : List ℕ)[r]?.getD 0
private def active : Finset ℕ := {148,149,150}

private theorem active_sum (f : ℕ → ℕ) : (∑ r ∈ active, f r) = f 148 + (f 149 + (f 150)) := by
  unfold active
  rw [Finset.sum_insert (by decide : 148 ∉ ({149,150} : Finset ℕ)), Finset.sum_insert (by decide : 149 ∉ ({150} : Finset ℕ)), Finset.sum_singleton]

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
private theorem cutoff148 : width 148=260055827 := by decide +kernel

private theorem from148 (h : H1) : rowCount 148 (width 148)=227298024 :=
  (congrArg (rowCount 148) cutoff148).trans
    (show rowCount 148 260055827=227298024 from h)

set_option maxRecDepth 10000 in
private theorem cutoff149 : width 149=285062583 := by decide +kernel

private theorem from149 (h : H2) : rowCount 149 (width 149)=249169768 :=
  (congrArg (rowCount 149) cutoff149).trans
    (show rowCount 149 285062583=249169768 from h)

set_option maxRecDepth 10000 in
private theorem cutoff150 : width 150=319670158 := by decide +kernel

private theorem from150 (h : H3) : rowCount 150 (width 150)=247855669 :=
  (congrArg (rowCount 150) cutoff150).trans
    (show rowCount 150 319670158=247855669 from h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H3 := by
  intro a b c
  change (∑ r ∈ range 240, rowCount r (width r)) = 724323461
  have at148 := from148 a
  have at149 := from149 b
  have at150 := from150 c
  calc
    _ = (∑ r ∈ active, rowCount r (width r)) := support_sum.symm
    _ = rowCount 148 (width 148) + (rowCount 149 (width 149) + (rowCount 150 (width 150))) := active_sum _
    _ = 227298024 + (249169768 + (247855669)) := congrArg₂ (· + ·) at148 (congrArg₂ (· + ·) at149 (at150))
    _ = 724323461 := by decide

end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1
