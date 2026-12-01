import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
namespace RankMinimum1
open Finset Sparse148Arithmetic

theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
    (left : ∀ a ∈ A, w a ≤ cap) (right : ∀ t ∈ T \ A, cap ≤ w t)
    (card : A.card ≤ T.card) : (∑ a ∈ A, w a) ≤ ∑ t ∈ T, w t := by
  have ac := card_sdiff_add_card_inter A T
  have tc := card_sdiff_add_card_inter T A
  rw [inter_comm T A] at tc
  have diff : (A\T).card ≤ (T\A).card := by omega
  have l : (∑ a ∈ A\T, w a) ≤ (A\T).card * cap := by
    calc
      _ ≤ ∑ _a ∈ A\T, cap := sum_le_sum (fun a ha => left a (mem_sdiff.mp ha).1)
      _ = _ := by simp
  have r : (T\A).card * cap ≤ ∑ t ∈ T\A, w t := by
    calc
      _ = ∑ _t ∈ T\A, cap := by simp
      _ ≤ _ := sum_le_sum right
  have a := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=T))
  have t := sum_sdiff (f:=w) (inter_subset_left (s₁:=T) (s₂:=A))
  rw [sdiff_inter_self_left] at a t
  rw [inter_comm T A] at t
  have dc := Nat.mul_le_mul_right cap diff
  omega



theorem minimumList (xs : List ℕ) (nodup : xs.Nodup) (f : ℕ → ℕ)
    (c k val : ℕ) (A : Finset ℕ)
    (asc : ∀ i ∈ A, f i ≤ c) (high : ∀ i ∈ xs.toFinset \ A, c≤f i)
    (ac : A.card=k) (total : ∑ i ∈ A, f i = val)
    (s : List ℕ) (h : s∈xs.sublistsLen k) :
    val ≤ (s.map f).sum := by
  obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp h
  have sd := List.Sublist.nodup sub nodup
  have sc : s.toFinset.card=k := (List.toFinset_card_of_nodup sd).trans len
  have bound := minimum_sum A s.toFinset f c asc
    (fun i hi => high i (Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1)),
        (Finset.mem_sdiff.mp hi).2⟩)) (by rw [ac,sc])
  rw [total,List.sum_toFinset f sd] at bound
  exact bound

def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 50 1).toFinset
private def cheapU : Finset ℕ := (List.range' 51 1).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 1) :
    0 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 0 1 0 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 1) :
    1638935 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 1638935 1 1638935 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum1
namespace RankMinimum2
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 49 2).toFinset
private def cheapU : Finset ℕ := (List.range' 51 2).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 2) :
    2482181 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 2482181 2 2482181 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 2) :
    5035704 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 3396769 2 5035704 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum2
namespace RankMinimum3
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 48 3).toFinset
private def cheapU : Finset ℕ := (List.range' 51 3).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 3) :
    5425170 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 2942989 3 5425170 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 3) :
    10314822 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 5279118 3 10314822 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum3
namespace RankMinimum4
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 47 4).toFinset
private def cheapU : Finset ℕ := (List.range' 51 4).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 4) :
    9682797 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 4257627 4 9682797 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 4) :
    16250049 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 5935227 4 16250049 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum4
namespace RankMinimum5
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 46 5).toFinset
private def cheapU : Finset ℕ := (List.range' 51 5).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 5) :
    14762245 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 5079448 5 14762245 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 5) :
    24242605 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 7992556 5 24242605 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum5
namespace RankMinimum6
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 45 6).toFinset
private def cheapU : Finset ℕ := (List.range' 51 6).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 6) :
    20236779 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 5474534 6 20236779 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 6) :
    33683078 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 9440473 6 33683078 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum6
namespace RankMinimum7
open Finset Sparse148Arithmetic

open RankMinimum1 (minimumList)
def costDown (i : ℕ) : ℕ := v 50-v i
def costUp (i : ℕ) : ℕ := v i-v 50

private def cheapD : Finset ℕ := (List.range' 44 7).toFinset
private def cheapU : Finset ℕ := (List.range' 51 7).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 7) :
    26470748 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 6233969 7 26470748 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 22).sublistsLen 7) :
    43871086 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 22) List.nodup_range' costUp 10188008 7 43871086 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum7
namespace PointHits
open Finset Sparse148Arithmetic
open scoped Classical

def hits (L ups : List ℕ) (findBit : ℕ → Bool) : List ℕ :=
  L.filter (fun q => ups.any (fun u =>
    decide (156659319+u≤q) && findBit (q-156659319-u)))

theorem covers_rank (L : List ℕ) (k q uLimit rowLimit : ℕ) (findBit : ℕ → Bool)
    (inside : q∈L)
    (lowUpper : ∀ l∈(List.range 51).sublistsLen k,
      ∀ h∈(List.range' 51 22).sublistsLen k,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum →
      (l.map (fun i => v 50-v i)).sum≤rowLimit ∧ (h.map (fun i => v i-v 50)).sum<uLimit)
    (before : ∀ h∈(List.range' 51 22).sublistsLen k, 156659319+(h.map (fun i => v i-v 50)).sum≤q →
      q-156659319-(h.map (fun i => v i-v 50)).sum≤rowLimit)
    (bit : ∀ d≤rowLimit, findBit d=true ↔
      ∃ l∈(List.range 51).sublistsLen k, (l.map (fun i => v 50-v i)).sum=d) :
    q∈hits L (clipped ((List.range' 51 22).map (fun i => v i-v 50)) k 0 uLimit) findBit ↔
    ∃ l∈(List.range 51).sublistsLen k, ∃ h∈(List.range' 51 22).sublistsLen k,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  constructor
  · intro hq
    obtain ⟨u,hu,found⟩ := List.any_eq_true.mp (List.mem_filter.mp hq).2
    have c := (clipped_iff _ _ _ _ _).mp hu
    rw [sums_eq,List.mem_map] at c
    obtain ⟨h,hh,rfl⟩ := c.2.2
    let u := (h.map (fun i => v i-v 50)).sum
    have good : 156659319+u≤q ∧ findBit (q-156659319-u)=true := by simpa only [Bool.and_eq_true,decide_eq_true_eq] using found
    obtain ⟨l,hl,eq⟩ := (bit (q-156659319-u) (before h hh good.1)).mp good.2
    exact ⟨l,hl,h,hh,by omega⟩
  · rintro ⟨l,hl,h,hh,eq⟩
    let u := (h.map (fun i => v i-v 50)).sum
    let d := (l.map (fun i => v 50-v i)).sum
    have total : q=156659319+d+u := eq
    have c := lowUpper l hl h hh eq
    apply List.mem_filter.mpr
    refine ⟨inside,List.any_eq_true.mpr ⟨u,?_,?_⟩⟩
    · apply (clipped_iff _ _ _ _ _).mpr
      refine ⟨Nat.zero_le _,c.2,?_⟩
      rw [sums_eq]
      exact List.mem_map.mpr ⟨h,hh,rfl⟩
    · have got := (bit d c.1).mpr ⟨l,hl,rfl⟩
      rw [show q-156659319-u=d by omega]
      simp only [decide_eq_true (show 156659319+u≤q by omega),got,Bool.true_and]

theorem page_card (a b n m ans : ℕ) (L H : List ℕ)
    (a2 : 2≤a) (l : lowValues a b=L)
    (coverage : ∀ q, q∈H ↔ q∈L ∧ high q)
    (lowCount : tally 12 L=n) (hitCount : tally 12 H=m) (number : ans+m=n) :
    ((range b).filter (fun q => a≤q ∧ low q ∧ ¬high q)).card=ans := by
  have subset : H.toFinset ⊆ L.toFinset := fun q h =>
    List.mem_toFinset.mpr ((coverage q).mp (List.mem_toFinset.mp h)).1
  have same : (range b).filter (fun q => a≤q ∧ low q ∧ ¬high q) =
      L.toFinset \ H.toFinset := by
    apply Finset.ext
    intro q
    constructor
    · intro member
      obtain ⟨bounded,above,hit,absent⟩ := mem_filter.mp member
      have lower := (low_mem a b q a2).mpr ⟨⟨above,mem_range.mp bounded⟩,hit⟩
      exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (l ▸ lower),fun h =>
        absent ((coverage q).mp (List.mem_toFinset.mp h)).2⟩
    · intro member
      obtain ⟨here,no⟩ := mem_sdiff.mp member
      have raw : q∈lowValues a b := l.symm ▸ List.mem_toFinset.mp here
      obtain ⟨⟨above,within⟩,hit⟩ := (low_mem a b q a2).mp raw
      exact mem_filter.mpr ⟨mem_range.mpr within,above,hit,fun yes =>
        no (List.mem_toFinset.mpr ((coverage q).mpr ⟨List.mem_toFinset.mp here,yes⟩))⟩
  have eqL : L.toFinset.card=n := (tally_eq 12 _).symm.trans lowCount
  have eqH : H.toFinset.card=m := (tally_eq 12 _).symm.trans hitCount
  have cards := Finset.card_sdiff_add_card_eq_card subset
  rw [eqL,eqH] at cards
  exact (congrArg Finset.card same).trans (Nat.add_right_cancel (cards.trans number.symm))

end PointHits

namespace BandThree
open Finset Sparse148Arithmetic PointHits

private def omissions (k cap : ℕ) : List ℕ :=
  clipped ((List.range 51).map (fun i => v 50 - v i)) k 0 (cap + 1)

private theorem omission_contains (k cap d : ℕ) (h : d ≤ cap) :
    (Std.TreeSet.ofList (omissions k cap) compare).contains d = true ↔
      ∃ l ∈ (List.range 51).sublistsLen k, (l.map (fun i => v 50 - v i)).sum = d := by
  rw [Std.TreeSet.contains_ofList, List.contains_iff_mem, omissions, clipped_iff,
    sums_eq, List.mem_map]
  exact ⟨fun x => x.2.2, fun x => ⟨Nat.zero_le _, Nat.lt_succ_of_le h, x⟩⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def L : List ℕ := eval% lowValues 221850952 222321019
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedL : lowValues 221850952 222321019=L := by decide +kernel

private theorem inside (q : ℕ) (mem : q∈L) : 221850952≤q ∧ q<222321019 := by
  have raw : q∈lowValues 221850952 222321019 := verifiedL.symm ▸ mem
  exact ((low_mem 221850952 222321019 q (by decide)).mp raw).1

private def querySlice0 : List ℕ := (L.drop 0).take 128

private def querySlice1 : List ℕ := (L.drop 128)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def querySlicesComplete : querySlice0 ++ querySlice1 = L := by decide +kernel

private theorem hitsAppend (first rest ups : List ℕ) (findBit : ℕ → Bool) :
    hits (first ++ rest) ups findBit = hits first ups findBit ++ hits rest ups findBit := by
  simp only [hits, List.filter_append]

private def omit6 : Std.TreeSet ℕ :=
  Std.TreeSet.ofList (omissions 6 31978621) compare

private def upperInput6 : List ℕ := clipped ((List.range' 51 22).map (fun i => v i-v 50)) 6 0 45424921
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def ups6 : List ℕ := eval% upperInput6
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def verifiedUpper6 : upperInput6 = ups6 := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits0 : List ℕ := eval% hits querySlice0 ups6 omit6.contains
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits0Correct : hits querySlice0 ups6 omit6.contains = rank6Hits0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits1 : List ℕ := eval% hits querySlice1 ups6 omit6.contains
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def rank6Hits1Correct : hits querySlice1 ups6 omit6.contains = rank6Hits1 := by decide +kernel

private def H6 : List ℕ := rank6Hits0 ++ rank6Hits1

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def saved6 : hits L ups6 omit6.contains = H6 := by
  rw [← querySlicesComplete]
  simp only [hitsAppend, rank6Hits0Correct, rank6Hits1Correct, H6]

set_option maxRecDepth 10000 in
private theorem spec6 (q : ℕ) (mem : q∈L) :
    q∈H6 ↔ ∃ l ∈ (List.range 51).sublistsLen 6, ∃ h ∈ (List.range' 51 22).sublistsLen 6,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  have under := (inside q mem).2
  rw [← saved6, ← verifiedUpper6]
  apply covers_rank L 6 q 45424921 31978621 _ mem
  · intro l hl h hh eq
    let d := (l.map RankMinimum6.costDown).sum
    let u := (h.map RankMinimum6.costUp).sum
    have total : q=156659319+d+u := eq
    have low := RankMinimum6.floorD l hl
    have high := RankMinimum6.floorU h hh
    change d≤31978621 ∧ u<45424921
    omega
  · intro h hh payable
    let u := (h.map RankMinimum6.costUp).sum
    have floor : 33683078≤u := RankMinimum6.floorU h hh
    change q-156659319-u≤31978621
    omega
  · intro x hx
    exact omission_contains 6 31978621 x hx


private def known : List ℕ := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def sameHits : H6.toFinset = known.toFinset := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3]
  intro q lower upper lowHit
  have raw : q∈lowValues 221850952 222321019 := (low_mem 221850952 222321019 q (by decide)).mpr ⟨⟨lower,upper⟩,lowHit⟩
  have member : q∈L := verifiedL ▸ raw
  have same : q∈known ↔ q∈H6 := by
    rw [← List.mem_toFinset,← List.mem_toFinset,sameHits]
  change q∈known ↔ _
  rw [same,spec6 q member]
  constructor
  · intro witness
    exact ⟨6,by decide,by decide,witness⟩
  · rintro ⟨i,lo,hi,witness⟩
    have eq : i=6 := by omega
    subst i
    exact witness

end BandThree
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := BandThree.result
