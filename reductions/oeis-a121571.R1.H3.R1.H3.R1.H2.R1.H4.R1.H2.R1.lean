import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 67108864).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(788529152+q)+84))).card=67096006

def H2 : Prop := ((range 67108864).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(855638016+q)+84))).card=67064428

def H3 : Prop := ((range 58720256).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(922746880+q)+84))).card=58004353

def H4 : Prop := ((range 58720256).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(981467136+q)+84))).card=49591398

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total


private theorem four_parts (P : ℕ→Prop)
    (base a b c d bAt cAt dAt x y z t answer : ℕ)
    (eqB : bAt=base+a) (eqC : cAt=base+(a+b)) (eqD : dAt=base+(a+b+c))
    (u : ((range a).filter (fun i => ¬P (base+i))).card=x)
    (v : ((range b).filter (fun i => ¬P (bAt+i))).card=y)
    (w : ((range c).filter (fun i => ¬P (cAt+i))).card=z)
    (h : ((range d).filter (fun i => ¬P (dAt+i))).card=t)
    (total : x+y+z+t=answer) :
    ((range (a+b+c+d)).filter (fun i => ¬P (base+i))).card=answer := by
  have ab := tally_join P base a b bAt (a+b) x y (x+y) (by omega) rfl rfl u v
  have abc := tally_join P base (a+b) c cAt (a+b+c) (x+y) z (x+y+z) (by omega) rfl rfl ab w
  exact tally_join P base (a+b+c) d dAt (a+b+c+d) (x+y+z) t answer (by omega) rfl total abc h

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro u v w x
  let P (q : ℕ) := OMA.S_oeis_a121571.Rep (240*q+84)
  exact four_parts P 788529152 67108864 67108864 58720256 58720256 855638016 922746880 981467136
    67096006 67064428 58004353 49591398 241756185
    (by decide) (by decide) (by decide) u v w x (by decide)

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
