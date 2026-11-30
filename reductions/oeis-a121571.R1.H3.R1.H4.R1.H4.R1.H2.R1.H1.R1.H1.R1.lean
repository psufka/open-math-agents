import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ q < 100663296, OMA.S_oeis_a121571.Rep (240*q+88) ↔ (fun (ws : List ℕ) (q : ℕ) =>
  let row := fun (table : List ℕ) (k : ℕ) => table[k]?.getD 0
  let step := fun (w : ℕ) (old : List ℕ) =>
    (List.range 8).map fun
      | 0 => row old 0
      | k+1 => row old (k+1) ||| (row old k <<< w)
  (row (ws.foldr step [1]) 7).testBit q = true) [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q

def H2 : Prop := ((range 100663296).filter (fun q => ¬ (fun (ws : List ℕ) (q : ℕ) =>
  let row := fun (table : List ℕ) (k : ℕ) => table[k]?.getD 0
  let step := fun (w : ℕ) (old : List ℕ) =>
    (List.range 8).map fun
      | 0 => row old 0
      | k+1 => row old (k+1) ||| (row old k <<< w)
  (row (ws.foldr step [1]) 7).testBit q = true) [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q)).card = 3027097

private theorem transport (n c : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (point : ∀ q < n, P q ↔ Q q)
    (count : ((range n).filter Q).card = c) : ((range n).filter P).card = c := by
  have same : (range n).filter P = (range n).filter Q := by
    ext q
    simp only [mem_filter,mem_range]
    by_cases h : q<n
    · simp only [h,true_and,point q h]
    · simp [h]
  exact (congrArg card same).trans count

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro classify count
  unfold H1 at classify
  unfold H2 at count
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1
  have eq := transport 100663296 3027097 (fun q => 0≤q ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+88))
    (fun q => ¬ (fun (ws : List ℕ) (q : ℕ) =>
  let row := fun (table : List ℕ) (k : ℕ) => table[k]?.getD 0
  let step := fun (w : ℕ) (old : List ℕ) =>
    (List.range 8).map fun
      | 0 => row old 0
      | k+1 => row old (k+1) ||| (row old k <<< w)
  (row (ws.foldr step [1]) 7).testBit q = true) [95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q)
    (fun q h => by rw [show (0:ℕ)≤q from Nat.zero_le q,true_and]; exact not_congr (classify q h)) count
  exact eq

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
