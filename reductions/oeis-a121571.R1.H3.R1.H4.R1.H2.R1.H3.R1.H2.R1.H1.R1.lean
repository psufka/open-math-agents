import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q < 236760139, OMA.S_oeis_a121571.Rep (240*q+147) ↔ OMA.S_oeis_a121571.Rep (240*q+66) ∨ q∈(((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139))
def H2 : Prop := (((((range 490).filter (fun p => 7 ≤ p ∧ p.Prime)).powersetCard 2).image (fun s => (∑ p ∈ s, p^4/240)+2)).filter (·<236760139)).card=3766

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 :=
  fun a b => ⟨a,b⟩

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
