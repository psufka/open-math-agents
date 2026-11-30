import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q < 16777216, OMA.S_oeis_a121571.Rep (240*q+151) ↔ (fun (ws : List ℕ) (q : ℕ) =>
  let row := fun (table : List ℕ) (k : ℕ) => table[k]?.getD 0
  let step := fun (w : ℕ) (old : List ℕ) =>
    (List.range 7).map fun
      | 0 => row old 0
      | k+1 => row old (k+1) ||| (row old k <<< w)
  2≤q ∧ (row (ws.foldr step [1]) 6).testBit (q-2) = true) [16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q

def H2 : Prop := ((range 16777216).filter (fun q => ¬ (fun (ws : List ℕ) (q : ℕ) =>
  let row := fun (table : List ℕ) (k : ℕ) => table[k]?.getD 0
  let step := fun (w : ℕ) (old : List ℕ) =>
    (List.range 7).map fun
      | 0 => row old 0
      | k+1 => row old (k+1) ||| (row old k <<< w)
  2≤q ∧ (row (ws.foldr step [1]) 6).testBit (q-2) = true) [16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q)).card = 10427791

section Proof

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro classify count
  unfold H1 at classify
  unfold H2 at count
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1
  refine (congrArg Finset.card ?_).trans count
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases h : q < 16777216
  · have under : 240*q+151 ≤ 340250525752 := by omega
    have positive : 0 < 240*q+151 := by omega
    simp only [h, Nat.zero_le, under, positive, true_and]
    exact not_congr (classify q h)
  · simp only [h, false_and]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
