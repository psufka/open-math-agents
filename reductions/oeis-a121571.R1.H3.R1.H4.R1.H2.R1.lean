import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1


namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 193047592).filter (fun q => 240*q+145 ≤ 340250525752 ∧ 0 < 240*q+145 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+145))).card=167580748

def H2 : Prop := ((Finset.range 212128782).filter (fun q => 240*q+146 ≤ 340250525752 ∧ 0 < 240*q+146 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+146))).card=185810429

def H3 : Prop := ((Finset.range 236760139).filter (fun q => 240*q+147 ≤ 340250525752 ∧ 0 < 240*q+147 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+147))).card=205687352

section Proof

private noncomputable def rowCount (r n : ℕ) : ℕ := by
  classical
  exact ((range n).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

private def width (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,193047592,212128782,236760139] : List ℕ)[r]?.getD 0
private def active : Finset ℕ := {145,146,147}

private theorem active_sum (f : ℕ → ℕ) : (∑ r ∈ active, f r) = f 145 + (f 146 + (f 147)) := by
  unfold active
  rw [Finset.sum_insert (by decide : 145 ∉ ({146,147} : Finset ℕ)), Finset.sum_insert (by decide : 146 ∉ ({147} : Finset ℕ)), Finset.sum_singleton]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H2 := by
  intro a b c
  change (∑ r ∈ range 240, rowCount r (width r)) = 559078529
  have subset : active ⊆ range 240 := by decide +kernel
  have absent : ∀ r ∈ range 240, r ∉ active → width r = 0 := by decide +kernel
  have compact : (∑ r ∈ active, rowCount r (width r)) =
      ∑ r ∈ range 240, rowCount r (width r) := by
    apply Finset.sum_subset subset
    intro r hr outside
    rw [absent r hr outside]
    simp [rowCount]
  have at145 : rowCount 145 (width 145) = 167580748 := a
  have at146 : rowCount 146 (width 146) = 185810429 := b
  have at147 : rowCount 147 (width 147) = 205687352 := c
  calc
    _ = (∑ r ∈ active, rowCount r (width r)) := compact.symm
    _ = rowCount 145 (width 145) + (rowCount 146 (width 146) + (rowCount 147 (width 147))) := active_sum _
    _ = 167580748 + (185810429 + (205687352)) := congrArg₂ (· + ·) at145 (congrArg₂ (· + ·) at146 (at147))
    _ = 559078529 := by decide

end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1
