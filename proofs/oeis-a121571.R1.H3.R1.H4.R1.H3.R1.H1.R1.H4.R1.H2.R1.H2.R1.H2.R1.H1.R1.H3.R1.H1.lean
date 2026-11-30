import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace Sparse148Arithmetic
open Finset
open scoped Classical

def sums : List ℕ → ℕ → List ℕ
  | [], 0 => [0]
  | [], _+1 => []
  | _::_, 0 => [0]
  | w::ws,k+1 => sums ws (k+1) ++ (sums ws k).map (·+w)

private def clipped : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | w::ws, k+1, lo, hi =>
    clipped ws (k+1) lo hi ++
      (if w<hi then (clipped ws k (lo-w) (hi-w)).map (·+w) else [])

private theorem clipped_iff (ws : List ℕ) (k lo hi q : ℕ) :
    q∈clipped ws k lo hi ↔ lo≤q ∧ q<hi ∧ q∈sums ws k := by
  induction ws generalizing k lo hi q with
  | nil =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k => simp [clipped,sums]
  | cons w ws ih =>
    cases k with
    | zero => by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,sums,h] <;> omega
    | succ k =>
      simp only [clipped,sums,List.mem_append,List.mem_map,ih]
      by_cases valid : w<hi
      · simp only [if_pos valid,List.mem_map,ih]
        constructor
        · rintro (⟨low,up,old⟩ | ⟨v,⟨low,up,found⟩,eq⟩)
          · exact ⟨low,up,Or.inl old⟩
          · exact ⟨by omega,by omega,Or.inr ⟨v,found,eq⟩⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact Or.inl ⟨low,up,old⟩
          · exact Or.inr ⟨v,⟨by omega,by omega,hit⟩,eq⟩
      · simp only [if_neg valid,List.not_mem_nil,or_false]
        constructor
        · rintro ⟨low,up,old⟩
          exact ⟨low,up,Or.inl old⟩
        · rintro ⟨low,up,old|⟨v,hit,eq⟩⟩
          · exact ⟨low,up,old⟩
          · omega


private def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240

private theorem sums_eq (indices : List ℕ) (w : ℕ → ℕ) (k : ℕ) :
    sums (indices.map w) k = (indices.sublistsLen k).map (fun s => (s.map w).sum) := by
  induction indices generalizing k with
  | nil =>
    cases k <;> simp [sums,List.sublistsLen_zero,List.sublistsLen_succ_nil]
  | cons i is ih =>
    cases k with
    | zero => simp [sums,List.sublistsLen_zero]
    | succ k =>
      simp [sums,List.sublistsLen_succ_cons,ih,List.map_append,List.map_map,
        Function.comp_def,Nat.add_comm]

private def lowValues (a b : ℕ) :=
  (clipped ((List.range 88).map v) 3 (a-2) (b-2)).map (·+2)

private def highValues (a b : ℕ) :=
  (List.range 6).flatMap (fun k =>
    let ups := (List.range' 51 17).map (fun i => v i - v 50)
    let downs := (List.range 51).map (fun i => v 50 - v i)
    (sums ups k).flatMap (fun u =>
      if u < b-156659319 then
        (clipped downs k (a-(156659319+u)) (b-(156659319+u))).map (fun d => 156659319+d+u)
      else []))

private def low (q : ℕ) : Prop := ∃ t ∈ (List.range 88).sublistsLen 3, q = (t.map v).sum + 2
private def high (q : ℕ) : Prop := ∃ k ≤ 5, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum

private theorem low_mem (a b q : ℕ) (lo2 : 2 ≤ a) :
    q ∈ lowValues a b ↔ (a ≤ q ∧ q < b) ∧ low q := by
  simp only [lowValues, List.mem_map, clipped_iff, sums_eq, low]
  constructor
  · rintro ⟨x,⟨lo,hi,t,mem,eq⟩,qeq⟩
    exact ⟨⟨by omega,by omega⟩,t,mem,by omega⟩
  · rintro ⟨⟨lo,hi⟩,t,mem,eq⟩
    exact ⟨q-2,⟨by omega,by omega,t,mem,by omega⟩,by omega⟩

private theorem high_mem (a b q : ℕ) :
    q ∈ highValues a b ↔ (a ≤ q ∧ q < b) ∧ high q := by
  simp only [highValues,List.mem_flatMap,List.mem_range,sums_eq,List.mem_map,high]
  constructor
  · rintro ⟨k,hk,u,⟨y,hy,uy⟩,found⟩
    split at found
    · obtain ⟨d,hd,eq⟩ := List.mem_map.mp found
      rw [clipped_iff,sums_eq,List.mem_map] at hd
      obtain ⟨lo,hi,x,hx,xd⟩ := hd
      exact ⟨⟨by omega,by omega⟩,k,by omega,x,hx,y,hy,by omega⟩
    · exact False.elim (List.not_mem_nil found)
  · rintro ⟨⟨lo,hi⟩,k,hk,x,hx,y,hy,eq⟩
    let d := (x.map (fun i => v 50-v i)).sum
    let u := (y.map (fun i => v i-v 50)).sum
    have total : q = 156659319+d+u := eq
    refine ⟨k,by omega,u,⟨y,hy,rfl⟩,?_⟩
    rw [if_pos (show u < b-156659319 by omega)]
    apply List.mem_map.mpr
    refine ⟨d,?_ ,total.symm⟩
    rw [clipped_iff,sums_eq,List.mem_map]
    exact ⟨by omega,by omega,x,hx,rfl⟩

private def smallCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ∈ xs then smallCount xs else smallCount xs + 1

private theorem smallCount_eq (xs : List ℕ) : smallCount xs = xs.toFinset.card := by
  induction xs with
  | nil => simp [smallCount]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have mem : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      simp [smallCount, h, ih, Finset.insert_eq_of_mem mem]
    · have absent : x ∉ xs.toFinset := fun m => h (List.mem_toFinset.mp m)
      simp [smallCount, h, ih, Finset.card_insert_of_notMem absent]

private def half (k : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => x.testBit k == b

private theorem half_mem (k : ℕ) (b : Bool) (xs : List ℕ) (x : ℕ) :
    x ∈ (half k b xs).toFinset ↔ x ∈ xs ∧ x.testBit k = b := by
  simp [half]

private def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

private theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
  induction k generalizing xs with
  | zero => exact smallCount_eq xs
  | succ k ih =>
    have disj : Disjoint (half k false xs).toFinset (half k true xs).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have l := ((half_mem k false xs x).mp hl).2
      have r := ((half_mem k true xs x).mp hr).2
      simp [l] at r
    have cover : (half k false xs).toFinset ∪ (half k true xs).toFinset = xs.toFinset := by
      ext x
      rw [Finset.mem_union, half_mem, half_mem, List.mem_toFinset]
      cases x.testBit k <;> simp
    change tally k (half k false xs) + tally k (half k true xs) = _
    rw [ih, ih, ← Finset.card_union_of_disjoint disj, cover]




private def rankVals (a b k : ℕ) : List ℕ :=
  let ups := (List.range' 51 17).map (fun i => v i-v 50)
  let downs := (List.range 51).map (fun i => v 50-v i)
  (sums ups k).flatMap (fun u =>
    if u < b-156659319 then
      (clipped downs k (a-(156659319+u)) (b-(156659319+u))).map (fun d => 156659319+d+u)
    else [])

private theorem rank_mem (a b k q : ℕ) (lo : a≤q) (hi : q<b)
    (h : ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 17).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum) : q ∈ rankVals a b k := by
  obtain ⟨x,hx,y,hy,eq⟩ := h
  let d := (x.map (fun i => v 50-v i)).sum
  let u := (y.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  simp only [rankVals,List.mem_flatMap]
  refine ⟨u,?_,?_⟩
  · rw [sums_eq,List.mem_map]
    exact ⟨y,hy,rfl⟩
  · rw [if_pos (show u<b-156659319 by omega)]
    apply List.mem_map.mpr
    refine ⟨d,?_,total.symm⟩
    rw [clipped_iff,sums_eq,List.mem_map]
    exact ⟨by omega,by omega,x,hx,rfl⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def L : List ℕ := eval% lowValues 190213751 194529437
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def lEq : lowValues 190213751 194529437=L := by decide +kernel

private def U : List ℕ := eval% rankVals 190213751 194529437 1
private def uEq : rankVals 190213751 194529437 1=U := by decide +kernel

private def hit (q : ℕ) : Bool := (if q < 193409855 then (if q < 192397467 then (if q < 191360678 then (if q < 190869473 then (if q < 190475651 then (if q < 190430476 then (q == 190375096) else (q == 190430476)) else (if q < 190729995 then (q == 190475651) else (q == 190729995))) else (if q < 191139739 then (if q < 191105409 then (q == 190869473) else (q == 191105409)) else (if q < 191166272 then (q == 191139739) else (q == 191166272)))) else (if q < 192115873 then (if q < 191617609 then (if q < 191505104 then (q == 191360678) else (q == 191505104)) else (if q < 191906014 then (q == 191617609) else (q == 191906014))) else (if q < 192200152 then (if q < 192178660 then (q == 192115873) else (q == 192178660)) else (if q < 192203480 then (q == 192200152) else (if q < 192373066 then (q == 192203480) else (q == 192373066)))))) else (if q < 192991930 then (if q < 192618528 then (if q < 192458905 then (if q < 192444211 then (q == 192397467) else (q == 192444211)) else (if q < 192587358 then (q == 192458905) else (q == 192587358))) else (if q < 192918402 then (if q < 192696986 then (q == 192618528) else (q == 192696986)) else (if q < 192953282 then (q == 192918402) else (q == 192953282)))) else (if q < 193125129 then (if q < 193083135 then (if q < 193079336 then (q == 192991930) else (q == 193079336)) else (if q < 193106730 then (q == 193083135) else (q == 193106730))) else (if q < 193202332 then (if q < 193189218 then (q == 193125129) else (q == 193189218)) else (if q < 193237709 then (q == 193202332) else (if q < 193302422 then (q == 193237709) else (q == 193302422))))))) else (if q < 193668347 then (if q < 193587331 then (if q < 193509002 then (if q < 193472095 then (if q < 193409868 then (q == 193409855) else (q == 193409868)) else (if q < 193473551 then (q == 193472095) else (q == 193473551))) else (if q < 193565412 then (if q < 193552968 then (q == 193509002) else (q == 193552968)) else (if q < 193584600 then (q == 193565412) else (q == 193584600)))) else (if q < 193650962 then (if q < 193620805 then (if q < 193613603 then (q == 193587331) else (q == 193613603)) else (if q < 193638417 then (q == 193620805) else (q == 193638417))) else (if q < 193659520 then (if q < 193657049 then (q == 193650962) else (q == 193657049)) else (if q < 193663485 then (q == 193659520) else (if q < 193667446 then (q == 193663485) else (q == 193667446)))))) else (if q < 193862618 then (if q < 193671175 then (if q < 193670751 then (if q < 193670128 then (q == 193668347) else (q == 193670128)) else (if q < 193670946 then (q == 193670751) else (q == 193670946))) else (if q < 193671284 then (if q < 193671233 then (q == 193671175) else (q == 193671233)) else (if q < 193709374 then (q == 193671284) else (q == 193709374)))) else (if q < 194262469 then (if q < 194119118 then (if q < 194082864 then (q == 193862618) else (q == 194082864)) else (if q < 194170471 then (q == 194119118) else (q == 194170471))) else (if q < 194411202 then (if q < 194393974 then (q == 194262469) else (q == 194393974)) else (if q < 194456875 then (q == 194411202) else (if q < 194484483 then (q == 194456875) else (q == 194484483))))))))
private def allHigh : U.all hit = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def disjoint : L.all (fun q => !hit q)=true := by decide +kernel

private theorem excludes_one : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro q lower upper h k a b high
  have rk : k=1 := by omega
  subst k
  have inLow : q∈lowValues 190213751 194529437 := (low_mem _ _ q (by decide)).mpr ⟨⟨lower,upper⟩,h⟩
  have inHigh := rank_mem 190213751 194529437 1 q lower upper high
  rw [lEq] at inLow
  rw [uEq] at inHigh
  have no := List.all_eq_true.mp disjoint q inLow
  have yes := List.all_eq_true.mp allHigh q inHigh
  simp [yes] at no

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := Sparse148Arithmetic.excludes_one
