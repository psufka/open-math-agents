import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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

end Sparse148Arithmetic
namespace QueryBounds
open Sparse148Arithmetic

abbrev Plan := List (ℕ × List ℕ)

def floor : Plan → ℕ → ℕ
  | [], 0 => 0
  | [], _+1 => 1000000000
  | (_,bs)::_, k => bs[k]?.getD 0

def valid : Plan → Bool
  | [] => true
  | (w,bs)::rest =>
    let p := (w,bs)::rest
    decide (floor p 0=0) && ((List.range 7).all fun i =>
      decide (floor p (i+1) ≤ floor rest (i+1) ∧ floor p (i+1) ≤ floor rest i + w)) &&
      valid rest

def bound (p : Plan) (check : valid p = true) (k : ℕ) (hk : k ≤ 7)
    (x : ℕ) (hx : x ∈ sums (p.map Prod.fst) k) : floor p k ≤ x := by
  induction p generalizing k x with
  | nil =>
    cases k with
    | zero => simp [floor]
    | succ k => simp [sums] at hx
  | cons row rest ih =>
    obtain ⟨w,bs⟩ := row
    simp only [valid,Bool.and_eq_true_iff,decide_eq_true_eq] at check
    cases k with
    | zero => rw [check.1.1]; omega
    | succ k =>
      have limits := of_decide_eq_true (List.all_eq_true.mp check.1.2 k (List.mem_range.mpr (by omega)))
      simp only [List.map_cons,sums,List.mem_append,List.mem_map] at hx
      rcases hx with present|⟨v,previous,rfl⟩
      · exact Nat.le_trans limits.1 (ih check.2 _ hk _ present)
      · exact Nat.le_trans limits.2 (Nat.add_le_add_right (ih check.2 _ (by omega) _ previous) _)

def values : Plan → ℕ → ℕ → List ℕ
  | _, 0, _ => [0]
  | [], _+1, _ => []
  | (w,bs)::rest,k+1,cap =>
    if cap < floor ((w,bs)::rest) (k+1) then [] else
      values rest (k+1) cap ++
        (if w ≤ cap then (values rest k (cap-w)).map (· + w) else [])

theorem covers (p : Plan) (check : valid p=true) (k : ℕ) (hk : k≤7)
    (cap x : ℕ) (inside : x≤cap) (hx : x∈sums (p.map Prod.fst) k) :
    x ∈ values p k cap := by
  induction p generalizing k cap x with
  | nil => cases k <;> simpa [sums,values] using hx
  | cons row rest ih =>
    obtain ⟨w,bs⟩ := row
    have tail := (Bool.and_eq_true_iff.mp check).2
    cases k with
    | zero => simpa [sums,values] using hx
    | succ k =>
      have low := bound _ check _ hk _ hx
      rw [values,if_neg (by omega)]
      simp only [List.map_cons,sums,List.mem_append,List.mem_map] at hx
      apply List.mem_append.mpr
      rcases hx with present|⟨v,previous,rfl⟩
      · exact Or.inl (ih tail _ hk _ _ inside present)
      · right
        rw [if_pos (by omega)]
        exact List.mem_map.mpr ⟨v,ih tail _ (by omega) _ _ (by omega) previous,rfl⟩
end QueryBounds

namespace WeightOrder
open Sparse148Arithmetic

private theorem zero_mem (ws : List ℕ) (q : ℕ) : q ∈ sums ws 0 ↔ q=0 := by
  cases ws <;> simp [sums]

private theorem swap_mem (a b : ℕ) (ws : List ℕ) (k q : ℕ) :
    q ∈ sums (a::b::ws) k ↔ q ∈ sums (b::a::ws) k := by
  cases k with
  | zero => simp [zero_mem]
  | succ k =>
    cases k with
    | zero => simp [sums,List.mem_append,List.mem_map,zero_mem,eq_comm,or_comm,or_assoc]
    | succ k =>
      simp only [sums,List.mem_append,List.mem_map]
      constructor <;> rintro ((old|⟨v,hv,rfl⟩)|⟨x,(hx|⟨t,ht,rfl⟩),rfl⟩)
      · exact Or.inl (Or.inl old)
      · exact Or.inr ⟨v,Or.inl hv,rfl⟩
      · exact Or.inl (Or.inr ⟨x,hx,rfl⟩)
      · exact Or.inr ⟨t+a,Or.inr ⟨t,ht,rfl⟩,by omega⟩
      · exact Or.inl (Or.inl old)
      · exact Or.inr ⟨v,Or.inl hv,rfl⟩
      · exact Or.inl (Or.inr ⟨x,hx,rfl⟩)
      · exact Or.inr ⟨t+b,Or.inr ⟨t,ht,rfl⟩,by omega⟩

theorem perm_mem {xs ys : List ℕ} (p : xs.Perm ys) (k q : ℕ) :
    q ∈ sums xs k ↔ q ∈ sums ys k := by
  induction p generalizing k q with
  | nil => rfl
  | cons x _ ih =>
    cases k with
    | zero => simp only [zero_mem]
    | succ k => simp only [sums,List.mem_append,List.mem_map,ih]
  | swap a b l => exact swap_mem _ _ _ _ _
  | trans _ _ h₁ h₂ => exact (h₁ _ _).trans (h₂ _ _)
end WeightOrder

namespace WindowCheck
open Sparse148Arithmetic QueryBounds

def ceiling : Plan → ℕ → ℕ
  | [], _ => 0
  | (_,bs)::_, k => bs[k+8]?.getD 0

def upperValid : Plan → Bool
  | [] => true
  | (w,bs)::tail =>
    let p := (w,bs)::tail
    ((List.range 7).all fun k => decide (ceiling tail (k+1) ≤ ceiling p (k+1) ∧
      ceiling tail k + w ≤ ceiling p (k+1))) && upperValid tail

theorem upperBound (p : Plan) (ok : upperValid p=true) (k : ℕ) (hk : k≤7)
    (x : ℕ) (hx : x ∈ sums (p.map Prod.fst) k) : x ≤ ceiling p k := by
  induction p generalizing k x with
  | nil =>
    cases k with
    | zero => simpa [sums,ceiling] using hx
    | succ k => simp [sums] at hx
  | cons row tail ih =>
    obtain ⟨w,bs⟩ := row
    obtain ⟨bounds,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have x0 : x=0 := by simpa [sums] using hx
      omega
    | succ k =>
      have pair := of_decide_eq_true (List.all_eq_true.mp bounds k (List.mem_range.mpr (by omega)))
      simp only [List.map_cons,sums,List.mem_append,List.mem_map] at hx
      rcases hx with hold|⟨y,hy,rfl⟩
      · exact Nat.le_trans (ih rest _ hk _ hold) pair.1
      · exact Nat.le_trans (Nat.add_le_add_right (ih rest _ (by omega) _ hy) _) pair.2

def clear (marked : ℕ → Bool) (low high : ℕ) : Plan → ℕ → ℕ → Bool
  | _, 0, off => decide (off<low ∨ high≤off) || !(marked off)
  | [], _+1, _ => true
  | (w,bs)::rest,k+1,off =>
    if off + ceiling ((w,bs)::rest) (k+1) < low ∨ high ≤ off + QueryBounds.floor ((w,bs)::rest) (k+1)
    then true else clear marked low high rest (k+1) off && clear marked low high rest k (off+w)

theorem sound (marked : ℕ → Bool) (low high : ℕ) (p : Plan) (bot : valid p=true)
    (top : upperValid p=true) (k : ℕ) (hk : k≤7) (off x : ℕ)
    (hm : x∈sums (p.map Prod.fst) k) (lb : low≤off+x) (ub : off+x<high)
    (checked : clear marked low high p k off=true) : marked (off+x)=false := by
  induction p generalizing k off x with
  | nil =>
    cases k with
    | zero =>
      have hx : x=0 := by simpa [sums] using hm
      subst x
      simpa [clear,show ¬ (off<low ∨ high≤off) by omega] using checked
    | succ k => simp [sums] at hm
  | cons row tail ih =>
    obtain ⟨w,bs⟩ := row
    have bot' := (Bool.and_eq_true_iff.mp bot).2
    have top' := (Bool.and_eq_true_iff.mp top).2
    cases k with
    | zero =>
      have hx : x=0 := by simpa [sums] using hm
      subst x
      simpa [clear,show ¬ (off<low ∨ high≤off) by omega] using checked
    | succ k =>
      have mx := upperBound _ top _ hk _ hm
      have mn := QueryBounds.bound _ bot _ hk _ hm
      rw [clear,if_neg (by omega)] at checked
      obtain ⟨skip,take⟩ := Bool.and_eq_true_iff.mp checked
      simp only [List.map_cons,sums,List.mem_append,List.mem_map] at hm
      rcases hm with old|⟨v,hv,rfl⟩
      · exact ih bot' top' _ hk _ _ old lb ub skip
      · have h := ih bot' top' _ (by omega) _ _ hv (by omega) (by omega) take
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
end WindowCheck

namespace AbsenceRows

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

def trim (v cap : ℕ) := if v.log2 ≤ cap then v else v % (1 <<< (cap+1))

theorem trim_bit (v cap q : ℕ) (inside : q≤cap) : (trim v cap).testBit q=v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,show q<cap+1 by omega]

def cell (cap w : ℕ) (state : List ℕ) : ℕ → ℕ
  | 0 => lookup state 0
  | k+1 => if w≤cap then lookup state (k+1) ||| (trim (lookup state k) (cap-w) <<< w)
          else lookup state (k+1)

def advance (rank cap w : ℕ) (state : List ℕ) : List ℕ :=
  (List.range (rank+1)).map (cell cap w state)

def run (rank cap : ℕ) (state : List ℕ) (ws : List ℕ) : List ℕ :=
  ws.foldl (fun table w => advance rank cap w table) state

def Exact (rank cap : ℕ) (state ws : List ℕ) : Prop :=
  ∀ k≤rank, ∀ q≤cap, (lookup state k).testBit q=true ↔ q∈Sparse148Arithmetic.sums ws k

theorem base (rank cap : ℕ) : Exact rank cap [1] [] := by
  intro k _ q _
  cases k <;> simp [lookup,Sparse148Arithmetic.sums,Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem sums_zero (ws : List ℕ) : Sparse148Arithmetic.sums ws 0 = [0] := by
  cases ws <;> rfl

theorem step (rank cap w : ℕ) (state ws : List ℕ) (h : Exact rank cap state ws) :
    Exact rank cap (advance rank cap w state) (w::ws) := by
  intro k hk q hq
  have here : lookup (advance rank cap w state) k = cell cap w state k := by
    simp [lookup,advance,List.getElem?_range (show k<rank+1 by omega)]
  rw [here]
  cases k with
  | zero =>
    simpa only [cell,sums_zero] using h 0 hk q hq
  | succ k =>
    have smaller : k≤rank := by omega
    by_cases reach : w≤q
    · have good : w≤cap := reach.trans hq
      have index : q-w≤cap-w := Nat.sub_le_sub_right hq _
      rw [cell,if_pos good,Nat.testBit_lor,Nat.testBit_shiftLeft,trim_bit _ _ _ index]
      simp only [decide_eq_true reach,Bool.true_and,Bool.or_eq_true,
        h (k+1) hk q hq,h k smaller (q-w) (by omega : q-w≤cap),
        Sparse148Arithmetic.sums,List.mem_append,List.mem_map]
      refine or_congr Iff.rfl ?_
      constructor
      · intro yes
        exact ⟨q-w,yes,by omega⟩
      · rintro ⟨t,mem,eq⟩
        rwa [show q-w=t by omega]
    · have right_empty : ¬ ∃ t∈Sparse148Arithmetic.sums ws k, t+w=q := by
        rintro ⟨t,_,eq⟩
        omega
      by_cases okay : w≤cap
      · simp only [cell,if_pos okay,Nat.testBit_lor,Nat.testBit_shiftLeft,decide_eq_false reach,
          Bool.false_and,Bool.or_false,h (k+1) hk q hq,Sparse148Arithmetic.sums,List.mem_append,
          List.mem_map,right_empty,or_false]
      · simp only [cell,if_neg okay,h (k+1) hk q hq,Sparse148Arithmetic.sums,List.mem_append,
          List.mem_map,right_empty,or_false]

theorem run_exact (rank cap : ℕ) (state ws more : List ℕ) (h : Exact rank cap state ws) :
    Exact rank cap (run rank cap state more) (more.reverse ++ ws) := by
  induction more generalizing state ws with
  | nil => exact h
  | cons w more ih =>
    simpa only [run,List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (advance rank cap w state) (w::ws) (step rank cap w state ws h)

end AbsenceRows

namespace RankMinimum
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



private theorem minimumList (xs : List ℕ) (nodup : xs.Nodup) (f : ℕ → ℕ)
    (c k val : ℕ) (A : Finset ℕ)
    (asc : ∀ i ∈ A, f i ≤ c) (high : ∀ i ∈ (xs.toFinset \ A), c≤f i)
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

private def cheapD : Finset ℕ := (List.range' 45 6).toFinset
private def cheapU : Finset ℕ := (List.range' 51 6).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 6) :
    20236779 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 5474534 6 20236779 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 26).sublistsLen 6) :
    33683078 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 26) List.nodup_range' costUp 9440473 6 33683078 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum
namespace RankAbsence
open Sparse148Arithmetic
private abbrev cap : ℕ := 92763080
private abbrev rank : ℕ := 6
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([249070791,249422399] : List ℕ)

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap := by
  have alternatives : q=249070791 ∨ q=249422399 := by
    simpa only [P,List.mem_cons,List.not_mem_nil,or_false] using inside
  rcases alternatives with rfl | rfl <;> decide

private abbrev rowCap : ℕ := 59080002

private def p0 : Array ℕ := #[0x29c6,0x0,0x4b2a,0x3e7d,0x0,0x2855,0x0,0x1d26b2a0,0x0,0x0,0x0,0x0,0x2ff4,0x0,0x0,0x2b33,0x0,0x0,0x0,0x140ca703,0x0,0x3913,0x0,0x3d19,0x1f14367b,0x0,0x0,0x0,0x324b,0x0,0x0,0x2f6f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a16,0x0,0x0,0x33b8,0x35e6,0x2939,0x31de,0x0,0x35e4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x25023753,0x0,0x334b,0x0,0x11751f13b751]

private def p1 : Array ℕ := #[0x0,0x178dab10,0x0,0x3321,0x0,0x26e0,0x0,0x0,0x0,0x0,0x0,0x33a0,0x0,0x2ade,0x23a0bf94,0x48a0,0x0,0x2e03,0x3b64,0x0,0x284d,0x0,0x0,0x3af6,0x0,0x3efc,0x350d,0x29a4,0x0,0x2daa,0x2506b0dd,0x0,0x0,0x297a,0x45dd,0x0,0x0,0x0,0x3c63,0x0,0x4069,0x0,0x3833,0x0,0x1e1cace5,0x0,0x26e1,0x4a45,0x2ae7,0x2801,0x0,0x2c07,0x0,0x0,0x0,0x42d8,0x0,0x0,0x3aff,0x1f542e52,0x0,0x0,0x4bb2,0x15112972]

private def p2 : Array ℕ := #[0x296e,0x3a21,0x23c12d74,0x0,0x0,0x0,0x2944,0x0,0x0,0x0,0x4015,0x0,0x19ea2e8a,0x2576aa9b,0x0,0x0,0x0,0x0,0x0,0x0,0x271d,0x0,0x0,0x0,0x0,0x0,0x0,0x2ff7,0x2c08,0x0,0x0,0x2bc7,0x25f827d8,0x0,0x0,0x0,0x47c0,0x0,0x0,0x0,0x366e,0x0,0x0,0x0,0x0,0x0,0x2ac7,0x0,0x0,0x0,0x0,0x492d,0x0,0x0,0x0,0x0,0x0,0x45a8,0x38fb,0x0,0x0,0x0,0x1a65ad1e,0x0]

private def p3 : Array ℕ := #[0x0,0x2804,0x0,0x0,0x0,0x0,0x0,0x0,0x4715,0x0,0x0,0x0,0x42e5,0xd8e1a542e8b,0x30b9,0x0,0x0,0x2a5b,0x0,0x3b7e,0x0,0x0,0x29ed,0x374e,0x0,0x0,0x0,0x0,0x3615,0x3226,0x0,0x0,0x31e5,0x2df6,0x0,0x29ee,0x0,0x16fa2b5a,0x38bb,0x0,0x0,0x272a,0x0,0x0,0x0,0x0,0x325e,0x4ec1,0x0,0x0,0x0,0x0,0x0,0x0,0x2af1,0x0,0x0,0x0,0x26c1,0x0,0x0,0x33cb,0x0,0x0]

private def p4 : Array ℕ := #[0x2bb0,0x2f9b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x282e,0x0,0x0,0x3306,0x0,0x370c,0x0,0x0,0x0,0x0,0x0,0x419c,0x0,0x0,0x0,0x3d6c,0x0,0x0,0x40be,0x0,0x397b,0x0,0x3c8e,0x0,0x0,0x0,0x0,0x4255,0x0,0x0,0x3ed9,0x0,0x0,0x0,0x0,0x3ae8,0x0,0x1efdaea7,0x0,0x36b8,0x0,0x2a77,0x0,0x0,0x3f52,0x0,0x4358,0x0,0x3b22,0x2e75,0x3f28,0x3f24,0x0,0x0,0x0]

private def p5 : Array ℕ := #[0x0,0x15f2269a,0x0,0x0,0x0,0x0,0x4293,0x0,0x1e47abda,0x0,0x204ab141,0x0,0x0,0x0,0x2d11,0x0,0x0,0x0,0x0,0x0,0x2856a79d,0x4400,0x0,0x0,0x0,0x3fd0,0x0,0x0,0x4ddc,0x2e7e,0x0,0x0,0x0,0x0,0x2e10,0x0,0x0,0x0,0x24c129e0,0x0,0x0,0x0,0x0,0x4f49,0x0,0x41a7,0x3db8,0x4b19,0x0,0x0,0x0,0x0,0x4aab,0x2b4d,0x2758a749,0x0,0x0,0x3221,0x0,0x0,0x0,0x0,0x0,0x0]

private def p6 : Array ℕ := #[0x0,0x0,0x260e2cb8,0x260c2dc7,0x0,0x501e,0x0,0x23f4403b,0x338e,0x25f74441,0x0,0x0,0x2f5e,0x0,0x0,0x0,0x0,0x0,0x0,0x3093,0x0,0x0,0x0,0x2c63,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3061,0x0,0x0,0x0,0x2a6e,0x262b,0x4d2e,0x2dd0,0x0,0x0,0x0,0x26f0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x274dae49,0x0,0x0,0x0,0x2535aa19,0x0,0x383f,0x0,0x0,0x0,0x0,0x0]

private def p7 : Array ℕ := #[0x0,0x27e43761,0x0,0x0,0x0,0x0,0x0,0x2b86,0x0,0x39ac,0x0,0x0,0x0,0x357c,0x0,0x0,0x289ab8ce,0x0,0x0,0x0,0x2682b49e,0x0,0x0,0x0,0x0,0x0,0x0,0x35f5,0x0,0x39fb,0x0,0x0,0x0,0x0,0x3277,0x0,0x0,0x0,0x2e47,0x2b6e,0x0,0x0,0x222eb762,0x0,0x1db429c0,0x0,0x3332,0x0,0x3738,0x0,0x0,0x0,0x0,0x1b652fb4,0x2cdb,0x0,0x0,0x45ca,0x28ab,0x0,0x0,0x419a,0x0,0x0]

private def p8 : Array ℕ := #[0x0,0x0,0x0,0x0,0x3837,0x0,0x0,0x28a2,0x11155a03ac5a,0x0,0x0,0x0,0x4025,0x0,0x0,0x0,0x0,0x0,0x0,0x260d,0x0,0x0,0x2a0f,0x0,0x0,0x0,0x0,0x4192,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2377b547,0x289a,0x394d,0x0,0x215fa658,0x42bb,0x0,0x46c1,0x0,0x0,0x0,0x0,0x0,0x5151,0x0,0x36b4,0x0,0x2690baba,0x0,0x110b194227c5,0x0,0x1b452736,0x0,0x0,0x43be,0x0,0x0,0x0]

private def p9 : Array ℕ := #[0x1fc737e1,0x2b34,0x0,0x0,0x4e8e,0x2704,0x0,0x0,0x28a3,0x2684,0x0,0x0,0x0,0x0,0x3596,0x207db94e,0x0,0x0,0x3166,0x351e,0x2871,0x34b8,0x0,0x0,0x0,0x184428db,0x453e,0x0,0x0,0x0,0x0,0x0,0x0,0x32d3,0x0,0x0,0x0,0x0,0x0,0x0,0x18faaa48,0x2c76,0x0,0x0,0x2618,0x4641,0x0,0x334c,0x0,0x2108b752,0x0,0x2f1c,0x0,0x3322,0x27c2c7d8,0x0,0x2de3,0x0,0x0,0x0,0x29b3,0x0,0x263c,0x0]

private def p10 : Array ℕ := #[0x437e,0x0,0x3089,0x0,0x348f,0x0,0x0,0x0,0x291a,0x0,0x0,0x0,0x0,0x27a9,0x44a7,0x0,0x0,0x0,0x0,0x0,0x2f48,0x0,0x0,0x2a87,0x0,0x0,0x0,0x13b6a657,0x0,0x0,0x0,0x3c6d,0x1ebe35cf,0x0,0x0,0x0,0x319f,0x0,0x0,0x0,0x0,0x0,0x2eda,0x0,0x0,0x0,0x0,0x0,0x396a,0x0,0x3d70,0x330c,0x353a,0x288d,0x3940,0x0,0x3538,0x0,0x0,0x0,0x4016,0x0,0x0,0x0]

private def p11 : Array ℕ := #[0x0,0x0,0x0,0x36a7,0x0,0x3aad,0x0,0x36a5,0x0,0x0,0x0,0x3275,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x32f4,0x0,0x0,0x0,0x47f4,0x0,0x2d57,0x0,0x315d,0x0,0x0,0x0,0x0,0x0,0x3e50,0x1d30b461,0x0,0x0,0x2cfe,0x24b0b031,0x0,0x0,0x28ce,0x4531,0x0,0x0,0x0,0x0,0x0,0x3fbd,0x3bce,0x0,0x0,0x1dc6ac39,0x1bcf2ff1,0x0,0x0,0x2a3b,0x0,0x0,0x2b5b,0x0,0x4634,0x0,0x422c]

private def p12 : Array ℕ := #[0x0,0x0,0x3a53,0x1efe2da6,0x3e59,0x0,0x0,0x14bb28c6,0x0,0x3975,0x2cc8,0x0,0x0,0x0,0x2898,0x0,0x0,0x0,0x3f69,0x3ce4,0x0,0x29ef,0x0,0x2df5,0x0,0x0,0x2a79,0x0,0x2671,0x0,0x0,0x0,0x0,0x299b,0x3e51,0x0,0x2b5c,0x3c0f,0x1d10af62,0x0,0x25a2272c,0x0,0x2b32,0x0,0x4714,0x0,0x0,0x2861,0x35c2,0x0,0x0,0x0,0x0,0x0,0x2a1b,0x0,0x0,0x0,0x0,0x2440a82f,0x49e0,0x0,0x0,0x0]

private def p13 : Array ℕ := #[0x0,0x44fc,0x384f,0x4902,0x0,0x0,0x1a0fac72,0x0,0x0,0x2758,0x0,0x4b4d,0x0,0x0,0x0,0x471d,0x4669,0x0,0x4a6f,0x0,0x4239,0x1ac62ddf,0x231fb00d,0x0,0x3413,0x29af,0x0,0x0,0x0,0x4796,0x1d74a941,0x0,0x2d47,0x0,0x36b9,0x0,0x0,0x317a,0x0,0x3580,0x0,0x2d4a,0x0,0x3150,0x2481aab2,0x16a42aae,0x0,0x2eb4,0x44d3,0x1c13267e,0x0,0x2a84,0x0,0x0,0x0,0x0,0x0,0x0,0x2bdb,0x0,0x0,0x0,0x2a45,0x0]

private def p14 : Array ℕ := #[0x2e4b,0x0,0x2615,0x0,0x2a1b,0x0,0x0,0x0,0x2b04,0x2d48,0x0,0x0,0x0,0x2918,0x0,0x0,0x0,0x2782,0x0,0x2b88,0x0,0x0,0x3660,0x0,0x0,0x0,0x0,0x2c07,0x0,0x0,0x0,0x2083a7d7,0x0,0x0,0x0,0x3cd7,0x0,0x38cf,0x0,0x3a3b,0x0,0x0,0x0,0x360b,0x0,0x0,0x2944,0x0,0x0,0x0,0x3e44,0x0,0x3a3c,0x0,0x0,0x0,0x360c,0x0,0x3778,0x31f9,0x0,0x0,0x0,0x42ac]

private def p15 : Array ℕ := #[0x0,0x0,0x311b,0x3e7c,0x0,0x0,0x0,0x0,0x0,0x0,0x3366,0x370f,0x0,0x0,0x20f3af36,0x0,0x2b2e,0x3288,0xffa584aaf34,0x0,0x0,0x2e58,0x2c65,0x0,0x0,0x0,0x0,0x0,0x2800a6f1,0x4354,0x0,0x0,0x0,0x3f24,0x0,0x0,0x0,0x2dd2,0x0,0x0,0x0,0x0,0x2d64,0x0,0x316a,0x0,0x2934,0x0,0x2d3a,0x41f0,0x0,0x0,0x0,0x0,0x3d0c,0x0,0x4112,0x0,0x0,0x0,0x0,0x2aa1,0x2702a69d,0x1753a6fa]

private def p16 : Array ℕ := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e0f,0x25b83abb,0x0,0x0,0x27b939df,0x2d32,0x0,0x0,0x25a14395,0x3fa6,0x0,0x0,0x0,0x0,0x0,0x0,0x3c28,0x0,0x2fe7,0x3b4c,0x37f8,0x0,0x2bb7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fb5,0x0,0x0,0x0,0x0,0x0,0x0,0x2d24,0x0,0x4c99,0x0,0x0,0x0,0x0,0x0,0x0,0x1d173281,0x0,0x0,0x0,0x2e51,0x2d9d,0x0,0x31a3,0x4e06]

private def p17 : Array ℕ := #[0x296d,0x0,0x2d73,0x49d6,0x0,0x0,0x0,0x0,0x0,0x4f1c,0x2fbe,0x0,0x0,0x30de,0x0,0x2ada,0x0,0x2ee0,0x0,0x0,0x0,0x0,0x0,0x0,0x5089,0x0,0x0,0x3ef8,0x262cb24b,0x0,0x0,0x0,0x2e1b,0x0,0x0,0x2f04,0x0,0x394f,0x0,0x2ad4,0x0,0x0,0x0,0x0,0x0,0x31e2,0x0,0x2ac2,0x2a09,0x17642db2,0x0,0x0,0x3abc,0x0,0x2c41,0x292b,0x368c,0x0,0x0,0x0,0x0,0x361e,0x2c2f,0x0]

private def p18 : Array ℕ := #[0x181aaf1f,0x0,0x27ff,0x0,0x2c05,0x0,0x0,0x0,0x0,0x3a67,0x0,0x0,0x378b,0x0,0x0,0x0,0x19adabae,0x0,0x280d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3627,0x297a,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4643,0x0,0x38a1,0x34b2,0x4213,0x0,0x0,0x4615,0x0,0x0,0x0,0x0,0x3bbc,0x0,0x0,0x0,0x378c,0x3a0e,0x361f,0x21c032cb]

private def p19 : Array ℕ := #[0x0,0x1aef268a,0x31ef,0x0,0x4312,0x0,0x4718,0x0,0x1f713735,0x2a88,0x21743b3b,0x38f9,0x0,0x2658,0x0,0x0,0x27f7,0x2c56,0x0,0x0,0x0,0x2826,0x0,0x2027b8a2,0x41ae,0x11155e543501,0x0,0x3472,0x27c5,0xe1e1868a924,0x0,0x0,0x0,0x0,0x0,0x0,0x14c9a846,0x0,0x0,0x431b,0x0,0x0,0x0,0x28ce3eeb,0x191f2a91,0x0,0x0,0x0,0x0,0x0,0x0,0x29b3,0x0,0x4595,0x0,0x0,0x0,0x20b2b6a6,0x0,0x0,0x0,0x3276,0x276cc72c,0x0]

private def p20 : Array ℕ := #[0x0,0x0,0x0,0x0,0x2760,0x2b09,0x0,0x0,0x42d2,0x0,0x0,0x0,0x33e3,0x0,0x0,0x0,0x0,0x27ee482f,0x0,0x0,0x0,0x43ff,0x43fb,0x0,0x2400a714,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x456c,0x0,0x26d8,0x0,0x0,0x0,0x0,0x353a,0x0,0x0,0x0,0x310a,0x0,0x0,0x2e2e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3cc4,0x0,0x0,0x0,0x1c4a3277,0x0]

private def p21 : Array ℕ := #[0x0,0x0,0x0,0x3209,0x3f6a,0x0,0x0,0x2dd9,0x0,0x0,0x0,0x0,0x0,0x3a01,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x17a32799,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x325f,0x0,0x0,0x0,0x0,0x2862b0b1,0x0,0x0,0x0,0x0,0x0,0x0,0x39b5,0x0,0x3dbb,0x33cc,0x2702,0x0,0x0,0x2f9c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3b22,0x4bd5,0x3f28,0x0,0x1b792f45,0x0,0x1d7c334b]

private def p22 : Array ℕ := #[0x0,0x0,0x0,0x0,0x0,0x4588,0x0,0x0,0x0,0x0,0x0,0x0,0x3dad,0x39be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x301a,0x0,0x0,0x0,0x3c38,0x0,0x0,0x0,0x2d49,0x0,0x0,0x29cd,0x0,0x0,0x0,0x3289,0x0,0x0,0x28ef,0x3da5,0x0,0x0,0x3b63,0x1cbaaeb6,0x0,0x0,0x0,0x2a86,0x4aaf,0x0,0x33f6,0x0,0x119fdf6927b5,0x0,0x17e32bbb,0x0,0x0,0x0,0x278b,0x0,0x0]

private def p23 : Array ℕ := #[0x0,0x0,0x0,0x2783,0x4934,0x2b89,0x23f6403f,0x0,0x0,0x0,0x3c0f,0x4856,0x28f8,0x0,0x0,0x3ba1,0x0,0x0,0x0,0x2550aa4f,0x0,0x0,0x0,0x4671,0x0,0x0,0x49c3,0x0,0x0,0x0,0x22c9bd0e,0x0,0x3367,0x0,0x38de,0x0,0x0,0x46ea,0x1d1ea78c,0x4af0,0x2c9b,0x28ac,0x360d,0x0,0x0,0x0,0x0,0x34d4,0x0,0x0,0x0,0x30a4,0x242baa06,0x0,0x4c5d,0x2e08,0x2213aa19,0x377a,0x482d,0x29d8,0x0,0x0,0x0,0x0]

private def p24 : Array ℕ := #[0x0,0x0,0x2b2f,0x0,0x1a3faf35,0x4b98,0x0,0x0,0x2d9f,0x0,0x0,0x0,0x296f,0x0,0x0,0x0,0x0,0x2c9c,0x0,0x30a2,0x0,0x286c,0x511a,0x2c72,0x0,0x0,0x0,0x2adc,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2b5b,0x0,0x0,0x0,0x202da72b,0x0,0x0,0x0,0x3c2b,0x0,0x0,0x0,0x398f,0x0,0x0,0x0,0x355f,0x0,0x0,0x2898,0x0,0x0,0x0,0x3d98,0x0,0x0,0x0,0x0,0x0]

private def p25 : Array ℕ := #[0x0,0x0,0x36cc,0x314d,0x0,0x3553,0x0,0x0,0x0,0x0,0x306f,0x3c29,0x0,0x0,0x0,0x37f9,0x0,0x0,0x32ba,0x3663,0x36c0,0x0,0x2e8a,0x0,0x3290,0x31dc,0x2e88,0x2a99,0x0,0x2dac,0x3966,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3309,0x4f6c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x30be,0x3476,0x0,0x0,0x2c8e,0x20a23046,0x0,0x0,0x0,0x0,0x0,0x0]

private def p26 : Array ℕ := #[0x4066,0x0,0x0,0x0,0x33b1,0x0,0x0,0x16fda64e,0x0,0x0,0x0,0x0,0x4247,0x0,0x0,0x0,0x3e17,0x3d63,0x3a0f,0x4169,0x0,0x3933,0x2c86,0x3d39,0x0,0x0,0x3efa,0x0,0x4300,0x0,0x0,0x3f84,0x0,0x3b7c,0x0,0x0,0x3aa0,0x374c,0x1f532f52,0x0,0x0,0x0,0x2b22,0x0,0x0,0x3ffd,0x0,0x0,0x0,0x3bcd,0x2f20,0x0,0x3fcf,0x0,0x0,0x0,0x4bed,0x1647a745,0x0,0x0,0x0,0x0,0x0,0x1cc131d5]

private def p27 : Array ℕ := #[0x3d3a,0x0,0x0,0x2da5,0x0,0x0,0x30f7,0x4d5a,0x0,0x0,0x2cc7,0x492a,0x0,0x0,0x0,0x0,0x0,0x0,0x2f12,0x0,0x4e87,0x3032,0x0,0x0,0x0,0x2e34,0x0,0x0,0x0,0x0,0x4a2d,0x0,0x0,0x0,0x0,0x27fa3e4c,0x319f,0x4252,0x0,0x4bc4,0x2d6f,0x0,0x0,0x2e58,0x4b56,0x0,0x0,0x2a28,0x0,0x32cc,0x0,0x0,0x0,0x3136,0x0,0x0,0x295d,0x170e2d06,0x2d63,0x2661ae72,0x0,0x0,0x2b95,0x1224e073287f]

private def p28 : Array ℕ := #[0x3439,0x0,0x0,0x0,0x3009,0x0,0x0,0x0,0x17c4ae73,0x0,0x0,0x0,0x2b59,0x0,0x0,0x0,0x0,0x39bb,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2761,0x2b19,0x26d6,0x4dd9,0x0,0x0,0x0,0x0,0x279b,0x0,0x0,0x0,0x0,0x0,0x357b,0x28ce,0x0,0x0,0x4f46,0x0,0x0,0x0,0x4b16,0x0,0x38ea,0x0,0x0,0x0,0x0,0x3406,0x0,0x380c,0x0,0x0,0x0,0x0,0x0,0x0]

private def p29 : Array ℕ := #[0x3b10,0x3a57,0x0,0x0,0x36e0,0x3627,0x3573,0x321f,0x3979,0x0,0x3143,0x0,0x3549,0x0,0x466c,0x0,0x0,0x0,0x211e3a8f,0x1c26b6a0,0x0,0x0,0x0,0x0,0x0,0x2baa,0x3322,0x0,0x0,0x277a,0x2ef2,0x0,0x4102,0x10ea5dfe3455,0x2284380d,0x0,0x2a6b,0xdf31812a878,0x33dd,0x0,0x0,0x0,0x0,0x0,0x1473a79a,0x305f,0x0,0x426f,0x0,0x4675,0x0,0x3e3f,0x18c929e5,0x4245,0x0,0x0,0x0,0x0,0x0,0x2907,0x0,0x0,0x0,0x294d]

private def p30 : Array ℕ := #[0x4500,0x0,0x0,0x0,0x40d0,0x0,0x0,0x0,0x0,0x0,0x0,0x26b8,0x26b4,0x2a5d,0x2aba,0x0,0x0,0x0,0x0,0x423d,0x0,0x0,0x0,0x0,0x0,0x27984783,0x0,0x0,0x35f2,0x21a9a945,0x0,0x0,0x11d55381a668,0x4366,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x375f,0x44c0,0x4dcc,0x262c,0x1997a870,0x0,0x0,0x0,0x348e,0x0,0x0,0x0,0x305e,0x0,0x0,0x0,0x0,0x4f39,0x0,0x0,0x0]

private def p31 : Array ℕ := #[0x0,0x272f,0x0,0x0,0x0,0x0,0x1b20b1cb,0x0,0x0,0x0,0x3211,0x315d,0x0,0x3563,0x0,0x2d2d,0x0,0x1899a986,0x45e9,0x0,0x0,0x0,0x0,0x0,0x0,0x337e,0x0,0x0,0x0,0x0,0x174d26ed,0x0,0x19502af3,0x2d21,0x0,0x0,0x26c3,0x0,0x31b3,0x33f7,0x0,0x0,0x0,0x280cafc7,0x0,0x0,0x0,0x0,0x2e8e,0x0,0x0,0x0,0x1e87aa5e,0x3320,0x1373a656,0x0,0x0,0x2ef0,0x3134,0x0,0x0,0x0,0x0,0x0]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<1024 then (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0)))) else (if n<1536 then (if n<1280 then (if n<1152 then (if n<1088 then p16[n%64]?.getD 0 else p17[n%64]?.getD 0) else (if n<1216 then p18[n%64]?.getD 0 else p19[n%64]?.getD 0)) else (if n<1408 then (if n<1344 then p20[n%64]?.getD 0 else p21[n%64]?.getD 0) else (if n<1472 then p22[n%64]?.getD 0 else p23[n%64]?.getD 0))) else (if n<1792 then (if n<1664 then (if n<1600 then p24[n%64]?.getD 0 else p25[n%64]?.getD 0) else (if n<1728 then p26[n%64]?.getD 0 else p27[n%64]?.getD 0)) else (if n<1920 then (if n<1856 then p28[n%64]?.getD 0 else p29[n%64]?.getD 0) else (if n<1984 then p30[n%64]?.getD 0 else p31[n%64]?.getD 0)))))

private def marked (d : ℕ) : Bool :=
  let x := d-0
  inBucket (x/2048+1) 3 (packed (x%2048))

private def upperSums : List ℕ := [71180113, 70167725, 68200734, 70524004, 69511616, 67544625, 70550484, 68466675, 67454287, 65487296, 72309800, 69102567, 67018758, 66006370, 64039379, 71562265, 68355032, 66271223, 65258835, 63291844, 72312410, 64372520, 62288711, 61276323, 59309332, 53005902, 70725464, 68641655, 67629267, 65662276, 71875368, 68668135, 66584326, 65571938, 63604947, 71439839, 70427451, 67220218, 65136409, 64124021, 62157030, 70692304, 69679916, 66472683, 64388874, 63376486, 61409495, 70430061, 62490171, 60406362, 59393974, 57426983, 51123553, 72231647, 71219259, 68012026, 65928217, 64915829, 62948838, 70783730, 69771342, 66564109, 64480300, 63467912, 61500921, 72003186, 72120004, 70036195, 69023807, 65816574, 63732765, 62720377, 60753386, 69773952, 61834062, 59750253, 58737865, 56770874, 50467444, 71696525, 70693392, 70810210, 68726401, 67714013, 72446670, 64506780, 62422971, 61410583, 59443592, 72029666, 69945857, 70062675, 67978866, 66966478, 71699135, 63759245, 61675436, 60663048, 58696057, 71442894, 67716623, 59776733, 57692924, 56680536, 54713545, 48410115, 71594137, 70581749, 68497940, 68614758, 66530949, 65518561, 70251218, 62311328, 60227519, 59215131, 57248140, 69994977, 66268706, 58328816, 56245007, 55232619, 53265628, 46962198, 69247442, 65521171, 57581281, 55497472, 54485084, 52518093, 46214663, 42232151, 72174863, 68967630, 66883821, 65871433, 63904442, 71129922, 70117534, 66910301, 64826492, 63814104, 61847113, 71648996, 71765814, 69682005, 68669617, 65462384, 63378575, 62366187, 60399196, 70901461, 71018279, 68934470, 67922082, 64714849, 62631040, 61618652, 59651661, 72398498, 68672227, 60732337, 58648528, 57636140, 55669149, 49365719, 72440804, 70473813, 69461425, 66254192, 64170383, 63157995, 61191004, 71996020, 70992887, 71109705, 69025896, 68013508, 64806275, 62722466, 61710078, 59743087, 72329161, 70245352, 70362170, 68278361, 67265973, 71998630, 64058740, 61974931, 60962543, 58995552, 71742389, 68016118, 60076228, 57992419, 56980031, 55013040, 48709610, 70951079, 69938691, 72031755, 71019367, 68935558, 69052376, 66968567, 65956179, 70688836, 62748946, 60665137, 59652749, 57685758, 71284220, 70271832, 68188023, 68304841, 66221032, 65208644, 69941301, 62001411, 59917602, 58905214, 56938223, 69685060, 65958789, 58018899, 55935090, 54922702, 52955711, 46652281, 69836303, 68823915, 66740106, 66856924, 64773115, 63760727, 72219655, 68493384, 60553494, 58469685, 57457297, 55490306, 68237143, 64510872, 56570982, 54487173, 53474785, 51507794, 45204364, 67489608, 63763337, 55823447, 53739638, 52727250, 50760259, 44456829, 40474317, 72309123, 71561588, 70558455, 70675273, 68591464, 67579076, 72311733, 64371843, 62288034, 61275646, 59308655, 71126059, 70113671, 72206735, 71194347, 69110538, 69227356, 67143547, 66131159, 70863816, 62923926, 60840117, 59827729, 57860738, 71459200, 70446812, 68363003, 68479821, 66396012, 65383624, 70116281, 62176391, 60092582, 59080194, 57113203, 69860040, 66133769, 58193879, 56110070, 55097682, 53130691, 46827261, 71035721, 71152539, 69068730, 68056342, 70149406, 69137018, 67053209, 67170027, 65086218, 64073830, 68806487, 60866597, 58782788, 57770400, 55803409, 69401871, 68389483, 66305674, 66422492, 64338683, 63326295, 71785223, 68058952, 60119062, 58035253, 57022865, 55055874, 67802711, 64076440, 56136550, 54052741, 53040353, 51073362, 44769932, 67953954, 66941566, 64857757, 64974575, 62890766, 61878378, 70337306, 66611035, 58671145, 56587336, 55574948, 53607957, 66354794, 62628523, 54688633, 52604824, 51592436, 49625445, 43322015, 72275632, 65607259, 61880988, 53941098, 51857289, 50844901, 48877910, 42574480, 38591968, 72463421, 70379612, 70496430, 68412621, 67400233, 69493297, 68480909, 66397100, 66513918, 64430109, 63417721, 71876649, 68150378, 60210488, 58126679, 57114291, 55147300, 68745762, 67733374, 65649565, 65766383, 63682574, 62670186, 71129114, 67402843, 59462953, 57379144, 56366756, 54399765, 67146602, 63420331, 55480441, 53396632, 52384244, 50417253, 44113823, 67297845, 66285457, 64201648, 72258356, 64318466, 62234657, 61222269, 69681197, 65954926, 58015036, 55931227, 54918839, 52951848, 72367058, 65698685, 61972414, 54032524, 51948715, 50936327, 48969336, 42665906, 71619523, 64951150, 61224879, 53284989, 51201180, 50188792, 48221801, 41918371, 37935859, 65240516, 72168018, 64228128, 62144319, 70201027, 62261137, 60177328, 59164940, 67623868, 63897597, 55957707, 53873898, 52861510, 50894519, 71714547, 70309729, 63641356, 59915085, 51975195, 49891386, 48878998, 46912007, 40608577, 70967012, 69562194, 62893821, 59167550, 51227660, 49143851, 48131463, 46164472, 39861042, 35878530, 72402092, 69519095, 68114277, 61445904, 57719633, 49779743, 47695934, 46683546, 44716555, 38413125, 34430613, 33683078]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 72526302 := by decide +kernel
private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<0 ∨ 42808744≤q-156659319-u) || marked (q-156659319-u))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem none : P.all clearQ=true := by decide +kernel
private def downWeights : (List.range 51).map (fun i => v 50-v i)=[16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by decide +kernel

private def windowPlan : QueryBounds.Plan := [(0,[0,0,2482181,5425170,9682797,14762245,20236779,26470748,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(2482181,[0,2482181,5425170,9682797,14762245,20236779,26470748,34749942,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(2942989,[0,2942989,7200616,12280064,17754598,23988567,32267761,42271456,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(4257627,[0,4257627,9337075,14811609,21045578,29324772,39328467,49590915,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(5079448,[0,5079448,10553982,16787951,25067145,35070840,45333288,56090113,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(5474534,[0,5474534,11708503,19987697,29991392,40253840,51010665,62003426,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(6233969,[0,6233969,14513163,24516858,34779306,45536131,56528892,68594904,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(8279194,[0,8279194,18282889,28545337,39302162,50294923,62360935,74621353,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(10003695,[0,10003695,20266143,31022968,42015729,54081741,66342159,79147913,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(10262448,[0,10262448,21019273,32012034,44078046,56338464,69144218,82441425,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(10756825,[0,10756825,21749586,33815598,46076016,58881770,72178977,85775703,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(10992761,[0,10992761,23058773,35319191,48124945,61422152,75018878,89025348,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(12066012,[0,12066012,24326430,37132184,50429391,64026117,78032587,92404422,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(12260418,[0,12260418,25066172,38363379,51960105,65966575,80338410,94822750,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(12805754,[0,12805754,26102961,39699687,53706157,68077992,82562332,97544936,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(13297207,[0,13297207,26893933,40900403,55272238,69756578,84739182,99809393,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(13596726,[0,13596726,27603196,41975031,56459371,71441975,86512186,101823128,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(14006470,[0,14006470,28378305,42862645,57845249,72915460,88226402,103680491,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(14371835,[0,14371835,28856175,43838779,58908990,74219932,89674021,105532682,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(14484340,[0,14484340,29466944,44537155,59848097,75302186,91160847,107110713,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(14982604,[0,14982604,30052815,45363757,60817846,76676507,92626373,108618233,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(15070211,[0,15070211,30381153,45835242,61693903,77643769,93635629,109704692,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(15310942,[0,15310942,30765031,46623692,62573558,78565418,94634481,110738921,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(15454089,[0,15454089,31312750,47262616,63254476,79323539,95427979,111597132,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(15858661,[0,15858661,31808527,47800387,63869450,79973890,96143043,112419642,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(15949866,[0,15949866,31941726,48010789,64115229,80284382,96560981,112901263,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(15991860,[0,15991860,32060923,48165363,64334516,80611115,96951397,113327130,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16069063,[0,16069063,32173503,48342656,64619255,80959537,97335270,113754969,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16104440,[0,16104440,32273593,48550192,64890474,81266207,97685906,114118049,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16169153,[0,16169153,32445752,48786034,65161767,81581466,98013609,114467671,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16276599,[0,16276599,32616881,48992614,65412313,81844456,98298518,114778852,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16340282,[0,16340282,32716015,49135714,65567857,82021919,98502253,114989789,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16375733,[0,16375733,32795432,49227575,65681637,82161971,98649507,115154655,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16419699,[0,16419699,32851842,49305904,65786238,82273774,98778922,115296615,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16432143,[0,16432143,32886205,49366539,65854075,82359223,98876916,115400696,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16454062,[0,16454062,32934396,49421932,65927080,82444773,98968553,115494804,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16480334,[0,16480334,32967870,49473018,65990711,82514491,99040742,115570958,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16487536,[0,16487536,32992684,49510377,66034157,82560408,99090624,115624801,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16505148,[0,16505148,33022841,49546621,66072872,82603088,99137265,115672343,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16517693,[0,16517693,33041473,49567724,66097940,82632117,99167195,115704054,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16523780,[0,16523780,33050031,49580247,66114424,82649502,99186361,115723843,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16526251,[0,16526251,33056467,49590644,66125722,82662581,99200063,115737740,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16530216,[0,16530216,33064393,49599471,66136330,82673812,99211489,115749395,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16534177,[0,16534177,33069255,49606114,66143596,82681273,99219179,115757143,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16535078,[0,16535078,33071937,49609419,66147096,82685002,99222966,115760981,0,16538015,33075979,49613885,66151562,82689044,99225903,115760981]),(16536859,[0,16536859,33074341,49612018,66149924,82687888,99225903,1000000000,0,16538015,33075979,49613885,66151562,82689044,99225903,99225903]),(16537482,[0,16537482,33075159,49613065,66151029,82689044,1000000000,1000000000,0,16538015,33075979,49613885,66151562,82689044,82689044,82689044]),(16537677,[0,16537677,33075583,49613547,66151562,1000000000,1000000000,1000000000,0,16538015,33075979,49613885,66151562,66151562,66151562,66151562]),(16537906,[0,16537906,33075870,49613885,1000000000,1000000000,1000000000,1000000000,0,16538015,33075979,49613885,49613885,49613885,49613885,49613885]),(16537964,[0,16537964,33075979,1000000000,1000000000,1000000000,1000000000,1000000000,0,16538015,33075979,33075979,33075979,33075979,33075979,33075979]),(16538015,[0,16538015,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,0,16538015,16538015,16538015,16538015,16538015,16538015,16538015])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowPlanOk : QueryBounds.valid windowPlan=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem highPlanOk : WindowCheck.upperValid windowPlan=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro0 : WindowCheck.clear marked 0 36265117 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 36265117 38319904 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 38319904 39576517 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 39576517 40525877 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 40525877 41279985 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 41279985 41915111 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 41915111 42387861 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 42387861 42808744 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 0≤d) (ub : d<42808744) : marked d=false := by
  by_cases cut0 : d<36265117
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 0 36265117 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 0≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<36265117)) micro0
  by_cases cut1 : d<38319904
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 36265117 38319904 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 36265117≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<38319904)) micro1
  by_cases cut2 : d<39576517
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 38319904 39576517 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 38319904≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<39576517)) micro2
  by_cases cut3 : d<40525877
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 39576517 40525877 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 39576517≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<40525877)) micro3
  by_cases cut4 : d<41279985
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 40525877 41279985 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 40525877≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<41279985)) micro4
  by_cases cut5 : d<41915111
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 41279985 41915111 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 41279985≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<41915111)) micro5
  by_cases cut6 : d<42387861
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 41915111 42387861 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 41915111≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<42387861)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 42387861 42808744 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 42387861≤d)) (by simpa only [Nat.zero_add] using (ub : d<42808744)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (0 ≤ d ∧ d < 42808744) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,range,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 20236779≤d := RankMinimum.floorD l hl
  have minU : 33683078≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤59080002
    change q≤156659319+92763080 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<72526302; change q≤156659319+92763080 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u ∨ q-156659319-u<0 ∨ 42808744≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 0≤d := range.1
  have high : d<42808744 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<0 ∨ 42808744≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := RankAbsence.answer
