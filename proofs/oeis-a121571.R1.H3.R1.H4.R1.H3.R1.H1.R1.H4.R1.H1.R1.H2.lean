import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib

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
  (clipped ((List.range 85).map v) 3 (a-2) (b-2)).map (·+2)

private def highValues (a b : ℕ) :=
  (List.range 4).flatMap (fun k =>
    let ups := (List.range' 51 11).map (fun i => v i - v 50)
    let downs := (List.range 51).map (fun i => v 50 - v i)
    (sums ups k).flatMap (fun u =>
      if u < b-156659319 then
        (clipped downs k (a-(156659319+u)) (b-(156659319+u))).map (fun d => 156659319+d+u)
      else []))

private def low (q : ℕ) : Prop := ∃ t ∈ (List.range 85).sublistsLen 3, q = (t.map v).sum + 2
private def high (q : ℕ) : Prop := ∃ k ≤ 3, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 11).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum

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



private theorem page_count (a b h union answer : ℕ) (a2 : 2 ≤ a)
    (highCard : tally 12 (highValues a b) = h)
    (unionCard : tally 12 (lowValues a b ++ highValues a b) = union)
    (total : answer + h = union) :
    ((range b).filter (fun q => a ≤ q ∧ low q ∧ ¬high q)).card = answer := by
  let L := (lowValues a b).toFinset
  let H := (highValues a b).toFinset
  have target : (range b).filter (fun q => a ≤ q ∧ low q ∧ ¬high q) = L \ H := by
    ext q
    simp only [mem_filter,mem_range,mem_sdiff,L,H,List.mem_toFinset,low_mem a b q a2,high_mem]
    tauto
  rw [target]
  have cardH : H.card = h := (tally_eq 12 _).symm.trans highCard
  have cardU : (L ∪ H).card = union := by
    simpa only [L,H,List.toFinset_append] using (tally_eq 12 _).symm.trans unionCard
  have disj : Disjoint (L \ H) H :=
    disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 r
  have parts : (L \ H) ∪ H = L ∪ H := by
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have card := Finset.card_union_of_disjoint disj
  rw [parts,cardU,cardH] at card
  omega

private theorem join (R : ℕ → Prop) [DecidablePred R] (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    ((range c).filter (fun q => a ≤ q ∧ R q)).card =
    ((range b).filter (fun q => a ≤ q ∧ R q)).card +
    ((range c).filter (fun q => b ≤ q ∧ R q)).card := by
  have sep : Disjoint ((range b).filter (fun q => a ≤ q ∧ R q))
      ((range c).filter (fun q => b ≤ q ∧ R q)) := by
    apply disjoint_left.mpr
    intro q l r
    have ll := mem_range.mp (mem_filter.mp l).1
    have rr := (mem_filter.mp r).2.1
    omega
  have split : (range c).filter (fun q => a ≤ q ∧ R q) =
      (range b).filter (fun q => a ≤ q ∧ R q) ∪
      (range c).filter (fun q => b ≤ q ∧ R q) := by
    ext q
    simp only [mem_filter,mem_range,mem_union]
    constructor
    · intro h
      by_cases inside : q < b
      · exact Or.inl ⟨inside,h.2⟩
      · exact Or.inr ⟨h.1,by omega,h.2.2⟩
    · rintro (⟨lt,lo,hit⟩ | ⟨lt,lo,hit⟩)
      · exact ⟨by omega,lo,hit⟩
      · exact ⟨lt,by omega,hit⟩
  rw [split,Finset.card_union_of_disjoint sep]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def highCard0 : tally 12 (highValues 156659319 165047927) = 19 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def unionCard0 : tally 12 (lowValues 156659319 165047927 ++ highValues 156659319 165047927) = 2837 := by decide +kernel

private theorem page0 : ((range 165047927).filter (fun q => 156659319 ≤ q ∧ low q ∧ ¬high q)).card = 2818 :=
  page_count 156659319 165047927 19 2837 2818 (by decide) highCard0 unionCard0 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def highCard1 : tally 12 (highValues 165047927 173436535) = 186 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def unionCard1 : tally 12 (lowValues 165047927 173436535 ++ highValues 165047927 173436535) = 3197 := by decide +kernel

private theorem page1 : ((range 173436535).filter (fun q => 165047927 ≤ q ∧ low q ∧ ¬high q)).card = 3011 :=
  page_count 165047927 173436535 186 3197 3011 (by decide) highCard1 unionCard1 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def highCard2 : tally 12 (highValues 173436535 181825143) = 1454 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private def unionCard2 : tally 12 (lowValues 173436535 181825143 ++ highValues 173436535 181825143) = 3525 := by decide +kernel

private theorem page2 : ((range 181825143).filter (fun q => 173436535 ≤ q ∧ low q ∧ ¬high q)).card = 2071 :=
  page_count 173436535 181825143 1454 3525 2071 (by decide) highCard2 unionCard2 (by decide)


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  change ((range 181825143).filter (fun q => 156659319 ≤ q ∧ low q ∧ ¬high q)).card = 7900
  let R (q : ℕ) := low q ∧ ¬high q
  calc
    _ = ((range 165047927).filter (fun q => 156659319 ≤ q ∧ R q)).card +
          ((range 181825143).filter (fun q => 165047927 ≤ q ∧ R q)).card :=
        join R _ _ _ (by decide) (by decide)
    _ = ((range 165047927).filter (fun q => 156659319 ≤ q ∧ R q)).card +
          (((range 173436535).filter (fun q => 165047927 ≤ q ∧ R q)).card +
           ((range 181825143).filter (fun q => 173436535 ≤ q ∧ R q)).card) := by
        rw [join R 165047927 173436535 181825143 (by decide) (by decide)]
    _ = 7900 := by rw [page0,page1,page2]

end Sparse148Arithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := Sparse148Arithmetic.answer
