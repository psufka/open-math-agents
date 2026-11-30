import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1


namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ((Finset.range 349593503).filter (fun q => 240*q+151 ≤ 340250525752 ∧ 0 < 240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card=93082930

def H2 : Prop := ((Finset.range 388418762).filter (fun q => 240*q+152 ≤ 340250525752 ∧ 0 < 240*q+152 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+152))).card=3034126

section Proof

private noncomputable def rowCount (r n : ℕ) : ℕ := by
  classical
  exact ((range n).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

private def width (r : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,349593503,388418762] : List ℕ)[r]?.getD 0
private def active : Finset ℕ := {151,152}

private theorem active_sum (f : ℕ → ℕ) : (∑ r ∈ active, f r) = f 151 + (f 152) := by
  unfold active
  rw [Finset.sum_insert (by decide : 151 ∉ ({152} : Finset ℕ)), Finset.sum_singleton]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1.H4 := by
  intro a b
  change (∑ r ∈ range 240, rowCount r (width r)) = 96117056
  have subset : active ⊆ range 240 := by decide +kernel
  have absent : ∀ r ∈ range 240, r ∉ active → width r = 0 := by decide +kernel
  have compact : (∑ r ∈ active, rowCount r (width r)) =
      ∑ r ∈ range 240, rowCount r (width r) := by
    apply Finset.sum_subset subset
    intro r hr outside
    rw [absent r hr outside]
    simp [rowCount]
  have at151 : rowCount 151 (width 151) = 93082930 := a
  have at152 : rowCount 152 (width 152) = 3034126 := b
  calc
    _ = (∑ r ∈ active, rowCount r (width r)) := compact.symm
    _ = rowCount 151 (width 151) + (rowCount 152 (width 152)) := active_sum _
    _ = 93082930 + (3034126) := congrArg₂ (· + ·) at151 (at152)
    _ = 96117056 := by decide

end Proof

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1
