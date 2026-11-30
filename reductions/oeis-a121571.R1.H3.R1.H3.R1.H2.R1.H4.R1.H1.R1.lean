import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ((range 201326592).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(0+q)+84))).card=201237205

def H2 : Prop := ((range 201326592).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(201326592+q)+84))).card=201279815

def H3 : Prop := ((range 201326592).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(402653184+q)+84))).card=201284844

def H4 : Prop := ((range 184549376).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*(603979776+q)+84))).card=184512193

section Proof
private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total


private theorem four_parts (P : ℕ→Prop)
    (a b c d bAt cAt dAt x y z t answer : ℕ)
    (eqB : bAt=a) (eqC : cAt=a+b) (eqD : dAt=a+b+c)
    (u : ((range a).filter (fun i => ¬P (0+i))).card=x)
    (v : ((range b).filter (fun i => ¬P (bAt+i))).card=y)
    (w : ((range c).filter (fun i => ¬P (cAt+i))).card=z)
    (h : ((range d).filter (fun i => ¬P (dAt+i))).card=t)
    (total : x+y+z+t=answer) :
    ((range (a+b+c+d)).filter (fun i => ¬P (0+i))).card=answer := by
  have ab := tally_join P 0 a b bAt (a+b) x y (x+y) (by omega) rfl rfl u v
  have abc := tally_join P 0 (a+b) c cAt (a+b+c) (x+y) z (x+y+z) (by omega) rfl rfl ab w
  exact tally_join P 0 (a+b+c) d dAt (a+b+c+d) (x+y+z) t answer (by omega) rfl total abc h

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro u v w x
  let P (q : ℕ) := OMA.S_oeis_a121571.Rep (240*q+84)
  exact four_parts P 201326592 201326592 201326592 184549376 201326592 402653184 603979776
    201237205 201279815 201284844 184512193 788314057
    (by decide) (by decide) (by decide) u v w x (by decide)

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
