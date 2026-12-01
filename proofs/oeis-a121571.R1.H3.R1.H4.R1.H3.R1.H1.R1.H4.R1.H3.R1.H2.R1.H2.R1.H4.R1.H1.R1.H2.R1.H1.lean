import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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

def clipped : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | w::ws, k+1, lo, hi =>
    clipped ws (k+1) lo hi ++
      (if w<hi then (clipped ws k (lo-w) (hi-w)).map (·+w) else [])

theorem clipped_iff (ws : List ℕ) (k lo hi q : ℕ) :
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


def v (i : ℕ) := (#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823][i]?.getD 0)^4/240

theorem sums_eq (indices : List ℕ) (w : ℕ → ℕ) (k : ℕ) :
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

def lowValues (a b : ℕ) :=
  (clipped ((List.range 89).map v) 3 (a-2) (b-2)).map (·+2)

private def highValues (a b : ℕ) :=
  (List.range 8).flatMap (fun k =>
    let ups := (List.range' 51 22).map (fun i => v i - v 50)
    let downs := (List.range 51).map (fun i => v 50 - v i)
    (sums ups k).flatMap (fun u =>
      if u < b-156659319 then
        (clipped downs k (a-(156659319+u)) (b-(156659319+u))).map (fun d => 156659319+d+u)
      else []))

def low (q : ℕ) : Prop := ∃ t ∈ (List.range 89).sublistsLen 3, q = (t.map v).sum + 2
def high (q : ℕ) : Prop := ∃ k ≤ 7, ∃ a ∈ (List.range 51).sublistsLen k, ∃ b ∈ (List.range' 51 22).sublistsLen k, q = 156659319 + (a.map (fun i => v 50 - v i)).sum + (b.map (fun i => v i - v 50)).sum

theorem low_mem (a b q : ℕ) (lo2 : 2 ≤ a) :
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

def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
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



end Sparse148Arithmetic
namespace R148LowCensus
open Finset Sparse148Arithmetic

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def L : List ℕ := eval% lowValues 222321019 222970392
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedL : lowValues 222321019 222970392=L := by decide +kernel


set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def lowCount : tally 12 L = 177 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  have tally : L.toFinset.card=177 := (tally_eq 12 _).symm.trans lowCount
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1
  refine (congrArg Finset.card ?_).trans tally
  apply Finset.ext
  intro q
  rw [List.mem_toFinset,← verifiedL,low_mem 222321019 222970392 q (by decide)]
  simp only [mem_filter,mem_range]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨b,a⟩,c⟩, fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩⟩

end R148LowCensus
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := R148LowCensus.result
