import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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

private def cheapD : Finset ℕ := (List.range' 48 3).toFinset
private def cheapU : Finset ℕ := (List.range' 51 3).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 3) :
    5425170 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 2942989 3 5425170 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 26).sublistsLen 3) :
    10314822 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 26) List.nodup_range' costUp 5279118 3 10314822 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum
namespace RankAbsence
open Sparse148Arithmetic
private abbrev cap : ℕ := 92763080
private abbrev rank : ℕ := 3
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([249070791,249422399] : List ℕ)

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap := by
  have alternatives : q=249070791 ∨ q=249422399 := by
    simpa only [P,List.mem_cons,List.not_mem_nil,or_false] using inside
  rcases alternatives with rfl | rfl <;> decide

private abbrev rowCap : ℕ := 82448258

private def p0 : Array ℕ := #[0x4b25,0x0,0x0,0x14901845,0x1e21,0x0,0x11138e77,0x47de,0x0,0x0,0x15a72787,0x0,0x17aa0f14,0x2d8b,0x131a,0x0,0xae4,0x4abc,0x15468eea,0x0,0x1b77af42,0x0,0x265d,0x0,0x2b12,0x0,0x0,0x0,0x0,0x0,0x0,0x10990c51,0x23a5,0x129c1057,0x1ca9,0x3c94,0x2c23,0x0,0x1879,0x163f8bcc,0x0,0x2760,0x0,0x0,0x4878,0x13c49fdc,0x2f01,0x0,0x0,0x1bac,0xafa,0x0,0x2a3f,0x19e6,0x0,0x0,0x0,0xa1f91b5,0x0,0x23cc,0x1549,0x0,0x0,0x0]

private def p1 : Array ℕ := #[0x1d19,0x0,0x0,0x146b,0x3a4a,0x1cb93912,0x0,0x0,0x0,0x0,0x3614,0x0,0x3a1a,0x0,0x31e4,0x0,0x273435ea,0xe84,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1bde,0x0,0x0,0x16ee,0x3351,0x2a0c,0x13f55c033757,0x0,0x10e51e061e8f,0x0,0x25d28b41,0x1861,0x3f64,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x21b1256d,0x0,0x14b994d3,0x0,0x0,0x0,0x0,0x40d1,0x4530,0x0,0x0,0x28a0,0x38db,0x2ca6,0x0,0x0,0x26edc62e,0x0,0x0]

private def p2 : Array ℕ := #[0x0,0x41fe,0x0,0xd18,0x0,0x0,0x0,0x0,0x0,0xfa0,0x0,0x176d,0x0,0x399c,0x0,0x0,0x436b,0x0,0x2975,0x0,0x0,0x0,0x0,0x42de,0x21cf,0x0,0x0,0x16c8,0x0,0x0,0x0,0x1298,0xd51,0x0,0x24ad,0x0,0x0,0x0,0x0,0x0,0x0,0x2158bc36,0x0,0x0,0x4c58,0x3e81,0x282f1405,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3fee,0x0,0x0,0x45f6]

private def p3 : Array ℕ := #[0x0,0x0,0x0,0x0,0x218b,0x0,0x26f6,0x0,0x2779134c,0x1a4d,0x22c6,0x2233,0x0,0x0,0x0,0x270a1e03,0x0,0x0,0x0,0x0,0x0,0x0,0x2512,0x1d8c14b9,0x0,0x2433,0x20e2,0x1b741089,0x2a3b,0x1225,0x1f70,0x0,0x2425,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x224f,0x3855,0x0,0x3259,0x2e87,0x118c,0x0,0x0,0x0,0x0,0x4f64,0x4b75,0x0,0x0,0x0,0x0,0x14bf,0x0,0x0,0x0,0x5242,0x13da4cb711c1,0x0]

private def p4 : Array ℕ := #[0x0,0xdae,0x259c8d91,0x0,0x0,0x0,0x1f21,0x0,0x1015,0x0,0x0,0x0,0x0,0x0,0x0,0x2040,0x0,0x994cbee92230efe,0x0,0x1c10,0x0,0x2016,0x2af7,0x4003,0x0,0x0,0x0,0x1de9b3ae,0x0,0x0,0x1280,0x2f7e,0x0,0x16eb13a4,0x21ee1d7d,0x31dc,0x23f12183,0x0,0x0,0x0,0x0,0x0,0x3d40,0x0,0x0,0x3877,0x30eb,0x1a379bf1,0x0,0x0,0x0,0x303f,0x2448,0x0,0x0,0x0,0x2018,0x0,0x1ca2,0x26fe,0x0,0x0,0xb83cc39121b,0x22ce]

private def p5 : Array ℕ := #[0x1621,0x0,0x31ac,0x0,0x0,0x0,0x3715,0x2185,0x0,0x1a85,0x0,0xfad9b849e8b,0x0,0x19df,0x243b,0x196c8afe,0x0,0x0,0x0,0x0,0x0,0x0,0xc0e,0x0,0x0,0x0,0x0,0x1254,0x2d0a,0x0,0x3446,0x0,0x2805,0x4cb6,0x48c7,0x1b5a,0x0,0x0,0x1e3912aa,0x0,0x0,0x0,0x0,0x1520,0x0,0x0,0x0,0x10f0,0x0,0x0,0x377d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d33,0x0,0x4139,0x31bb,0x125d,0x2d0c]

private def p6 : Array ℕ := #[0x0,0x0,0x0,0x0,0x0,0x2566,0x2fc2,0x296c,0x0,0x0,0x5317,0x0,0xcca12440fd2,0x0,0x0,0x295a,0x177c0c5f,0x0,0x0,0x252a,0x0,0x4a37,0x3fcd,0xb28,0x0,0x4607,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x134b99f5,0x2ffb,0x0,0x0,0x0,0x0,0x11dd139119f4,0x0,0xae8,0x0,0x15c4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbcd,0x0,0x1de4,0x0,0x0,0x0,0x0,0xfb11731,0x0,0x1d06,0x0,0x3462]

private def p7 : Array ℕ := #[0x0,0x0,0x0,0x0,0x3eaf,0xb67,0x42b5,0x4435,0x3a7f,0x0,0x3e85,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5269,0xffc,0x0,0x1f89,0x1df61106,0x0,0x3ff2,0x321e,0x1523,0x1b1218a7,0x0,0x0,0x0,0x297db4cf,0x18a01da1,0x0,0x0,0x0,0x0,0x0,0x0,0x1ebd31e8,0x0,0x0,0x0,0x2db8,0x0,0x52bf,0x0,0x1f0e,0x2674,0x0,0x22b8,0xd6f179b,0x135f13ac,0x0,0x0,0x0,0x0,0x21da,0x1792a952,0x0,0x33da,0x1585,0x0]

private def p8 : Array ℕ := #[0x0,0x0,0x0,0x4789,0x0,0x162d,0x1185,0x4359,0xd7d,0x11fd,0x0,0x2141,0x0,0x0,0x0,0x0,0x0,0x4b79,0x0,0x0,0x3250,0x0,0x22632474,0x0,0x1710136a,0x0,0x181f,0xaba,0x0,0x0,0x1d63,0x0,0x0,0x0,0x0,0x0,0x364e,0x0,0x0,0x2f8d,0x2a95,0x0,0x0,0x0,0x2665,0x0,0x18e0,0x0,0x0,0x0,0x3e9b,0x3aac,0x0,0x0,0x29749285,0x463c,0x0,0x0,0xf6cc72a8b6f,0x27d2,0x0,0x0,0x0,0x0]

private def p9 : Array ℕ := #[0x0,0x0,0x0,0x0,0x0,0x2ace,0x332c,0x0,0x0,0x134f0fc2,0x482c,0x0,0x0,0x0,0x504d,0x0,0x1ef1,0x0,0x0,0x1641,0x0,0x1a47,0x0,0x0,0x280b,0x0,0x0,0x1e3d,0x0,0x1a35,0x0,0x1d8a23c6,0x0,0x1f8d1605,0x0,0x4aaf,0x0,0x0,0x0,0x2c71,0x0,0x3f08,0x0,0x0,0x0,0x3ad8,0x0,0x0,0x1772,0x0,0x0,0x0,0xed7,0x4d3c,0xacf,0x0,0x11049a5c,0x24860bd9,0x0,0x0,0x1e22962c,0x0,0x0,0x0]

private def p10 : Array ℕ := #[0x0,0x1b49,0x2fa2,0x1f4f,0xebf,0x0,0x2b72,0x0,0x4a79,0x0,0x0,0x1799,0x0,0x0,0x10bd8dcb,0x4732,0x3392,0x4fd6,0x0,0x2147,0x2ea8,0x25d32cdf,0x126e,0x1d17,0x0,0x4a10,0xe3e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4d13,0x0,0x1e84,0x0,0x22f9,0x12460fab,0x26ff,0x0,0x2b77,0x1c14,0x0,0x0,0x0,0x135a17e4,0x0,0x0,0x47cc,0x0,0x25e92e55,0x0,0x0,0x0,0xa4e,0x0,0x0,0x0,0x0,0x0]

private def p11 : Array ℕ := #[0x1fd81951,0x1393,0x0,0x11901799,0x149d,0x2726,0x189098a3,0x0,0x0,0x0,0x2cf1,0x13bf,0x0,0x3866,0x0,0x3c6c,0x0,0x0,0x0,0x0,0x396e,0x0,0x51c4,0x0,0x26de353e,0x2e5e,0x0,0x0,0xdef,0x23f5,0x2a0b,0x0,0x0,0x1b32,0x0,0x0,0x0,0x0,0x0,0x13ca5b559659,0x2dff,0x3b60,0x0,0x257c8a95,0x29cf,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x28c7,0x24d8,0x0,0x0,0x2b3c,0x0,0x4484,0x4bfc,0x0]

private def p12 : Array ℕ := #[0x0,0x1c179e99,0x2bfa,0x0,0x0,0x134be2c11a69,0x0,0x0,0x0,0x4152,0x0,0xc6c,0x0,0x1072,0x0,0x0,0x0,0x39e5,0x0,0x16c1,0x1bd6,0x0,0x0,0x0,0x215fb907,0x0,0x28c9,0x0,0x0,0x0,0x0,0x21190c3a,0x0,0x0,0x0,0x109d161c,0x0,0x1a22,0x0,0x8f60f06,0xca5,0xaf90f18,0x0,0x0,0x0,0x0,0x0,0x0,0x15ab,0x2102bb8a,0x0,0x36c3,0x0,0x1eea9d4c,0x27d91359,0x0,0x175f,0x0,0x0,0x0,0x0,0x0,0x0,0x0]

private def p13 : Array ℕ := #[0x0,0x421f,0x0,0x0,0x1fa10f3f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x275d,0x0,0x264a,0x0,0x4e46,0x19a1,0x2926221a,0x2187,0x0,0x0,0x0,0x26b41d57,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2387,0x3a83,0x0,0x0,0x0,0x1b299ec4,0x0,0x2379,0x0,0x4f1b,0x0,0x0,0x0,0x0,0x0,0x22e6,0x0,0x0,0x0,0x31ad,0x37c0,0x10e0,0x0,0x2df2,0x0,0x0,0x0,0x4ac9,0x0,0x4ecf,0x1ec8]

private def p14 : Array ℕ := #[0x0,0x1413,0x0,0x1a98,0x0,0x0,0x4ebd,0x0,0x0,0x0,0x4a8d,0x0,0x0,0x0,0x0,0x0,0xf69,0x1e8c,0x1c05,0x0,0x0,0x1237,0x43f1,0x0,0x0,0x12fe9787239a,0x3fc1,0x3314,0x0,0x1f6a,0x2a4b,0x3f57,0x2367ae51,0x0,0x0,0x1d93b302,0x429f,0x0,0x0,0x2ed2,0x0,0x209712f8,0x0,0x3130,0x239b20d7,0x4347,0x0,0x0,0x0,0x0,0x3c94,0x440c,0x0,0x37cb,0x303f,0x0,0x0,0x0,0x0,0x0,0x27aa239c,0x0,0x0,0x0]

private def p15 : Array ℕ := #[0x1f6c,0x0,0x0,0x2652,0x0,0x1592,0x0,0x2222,0x1575,0x0,0x278c,0x0,0x0,0x0,0x3669,0x20d9,0x0,0x3a65,0x107e,0xf829b2e9ddf,0x0,0x0,0x11c78c4e,0x19168a52,0x0,0x0,0x0,0x0,0x0,0x0,0xb62,0x0,0x0,0x4cb5,0x0,0x0,0x2c5e,0xdbb,0x339a,0x1270,0x0,0x0,0x481b,0x142a67c99aae,0x4c21,0x0,0x3bc6,0x263c8aff,0x3fcc,0x1215,0x0,0x1474,0x0,0x0,0x0,0x1044,0x0,0x0,0x0,0x0,0x0,0x36e8,0x4de6,0x0]

private def p16 : Array ℕ := #[0x0,0x0,0x0,0x0,0x20a1c08d,0x0,0x11b1,0x2c60,0x3d13,0x3066,0x0,0x0,0x24f70fd1,0x0,0x2f16,0x28c0,0x22df331c,0x0,0x0,0x0,0x0,0x0,0x0,0x3e80,0xbb3,0x0,0x1b2d,0x0,0x0,0x1942,0x3f21,0x11cacb8e8a7c,0x4327,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1949,0x2f4f,0x0,0x0,0x0,0x0,0x2676,0x0,0xa3c,0x0,0x0,0x0,0x0,0x0,0x3ff6,0x0,0x0,0x0,0x3a94,0x0,0x1d38,0x0]

private def p17 : Array ℕ := #[0x213e,0x0,0x0,0xd4e,0x0,0x1c5a,0x1ecd,0x0,0x0,0x0,0x0,0x3c01,0x0,0xabb,0x4209,0x2503b7d1,0x0,0x0,0x21d03dd9,0x0,0x0,0x0,0x0,0x52b2,0x0,0x0,0x0,0x0,0x0,0x0,0x28ea4a27,0xf67,0x0,0x1fa31ef4,0x22fb9071,0x1477,0x3578,0x187d,0x0,0x0,0x0,0x1cf5,0x0,0x343a,0x0,0x0,0x0,0x27e5,0x313c,0x4764,0x0,0x0,0x2d0c,0x0,0x0,0x0,0x1e62,0x25c8,0xd23,0x0,0x1a32,0x13091300,0x0,0x1706]

private def p18 : Array ℕ := #[0x0,0x0,0x0,0x11e2173ca8a6,0x0,0x332e,0x0,0x4358,0x187f,0x0,0x0,0x0,0x0,0x1581,0x10d9,0x1b35,0x0,0x23a61151,0x0,0x2095,0x0,0x2862,0x44c5,0xc28,0x0,0x4acd,0x0,0x0,0x0,0x0,0x23c8,0x2b40,0x245c92be,0x0,0x1773,0x0,0x4489,0x0,0x0,0x0,0x0,0x52eb,0x1bf31e46,0x0,0x35a2,0x0,0x0,0x0,0x29e9,0x0,0x2def,0x0,0x25b9,0x0,0x29bf,0x0,0x0,0x3953,0x0,0x3a00,0x0,0x1f033523,0x0,0x0]

private def p19 : Array ℕ := #[0x0,0x292a11f0,0xac3,0x2726,0x0,0x15960dc0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2a22,0x3280,0x0,0x0,0x25f2,0x4780,0x0,0xf2d,0x3328,0x0,0x0,0x1e45,0x2ef8,0x1d64a24b,0x0,0x5010,0x199b,0x3699,0x0,0x275f,0x0,0x14ec,0x1d91,0x0,0x0,0x0,0x231a,0x3065,0x3e6e,0x351a,0x517d,0x0,0x3806,0x4a1a,0x2bc5,0x0,0x44da,0x0,0x0,0x0,0x40aa,0x0,0x0,0x0,0x0,0x0,0x0,0xe2b,0x36b3,0x0,0x0]

private def p20 : Array ℕ := #[0x0,0x0,0x0,0x25b4,0x4217,0x0,0x0,0x0,0x0,0x0,0x0,0x172f9ea3,0xd5a0e13,0x0,0x1219,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x32e6,0x4f2a,0x36ec,0x209b,0x0,0x4afa,0x0,0x1c6b,0x3bec,0x0,0x0,0x0,0x0,0x438d,0x0,0x0,0x0,0x0,0x0,0x0,0x4c67,0x0,0x1dd8,0x0,0x10e5,0x1608,0x2653,0x0,0x0,0xdb411d8,0x0,0x125b15712335,0x0,0x1738,0x0,0x1f05,0x261f,0x0,0x4b26,0x0]

private def p21 : Array ℕ := #[0x0,0x0,0x0,0x0,0x1345,0x0,0x0,0x0,0x1f8218a5,0x0,0x2072,0x16ed,0x1919,0x267a,0x183a97f7,0x0,0x14e9,0x0,0x2c45,0x0,0x0,0x0,0x0,0x3bc0,0x0,0xa64,0x0,0x0,0x0,0x0,0x5118,0x1656,0x0,0x2db2,0xc88,0x0,0xd43,0x2349,0x295f,0x0,0x2d65,0x0,0x0,0x0,0x0,0x5285,0x0,0x15ad,0x2d53,0x0,0x0,0x0,0x2923,0x0,0x0,0x0,0x0,0x0,0x0,0x29cb,0x1ecc,0x0,0x0,0x0]

private def p22 : Array ℕ := #[0x242c,0x0,0x15fca832,0x2a90,0xfbf,0x0,0x4b50,0x0,0xb8f,0x1ded,0x2b38,0x0,0x1bcd2fed,0x19bd,0x2708,0x0,0x2bbd,0x0,0x0,0x0,0x0,0xfc6,0x0,0x10ee8cfc,0x0,0x3939,0x1d54,0x3d3f,0x1b2a,0x0,0x1924,0x16950c77,0x385b,0x0,0x0,0x0,0x0,0x141a2087,0x0,0xb8e,0x0,0x1c57,0x0,0x208e,0x2aea,0xd489976,0x0,0xe5a,0x0,0x55189300e6c,0x0,0x0,0x0,0x0,0x0,0x0,0xee214ff,0x0,0x0,0x3617,0x3af5,0x1d0e9ca0,0x0,0x0]

private def p23 : Array ℕ := #[0x16b3,0x0,0x36bf,0x0,0x0,0x0,0x328f,0x0,0x0,0x20b98f2f,0x0,0x0,0xe93,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x13589799,0x33fc,0x2ab7,0x38b1,0x0,0x221f9f3a,0x51a0,0x0,0x190c,0x400f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2206a618,0x0,0x157e,0x0,0x0,0x39d7,0x0,0x417c,0x0,0x35a7,0x0,0x294b,0x0,0x4e6f,0x0,0x0,0x0,0x0,0x0,0x223a,0x0,0x0,0x0,0x0,0x3714,0x0,0x0]

private def p24 : Array ℕ := #[0x2d46,0x104b,0x0,0x0,0x0,0x3a47,0x4e23,0x1e1c,0x0,0x0,0x0,0x19ec,0x0,0x0,0x0,0x0,0x227a,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1de0,0x12ac1b59,0x0,0x0,0x118b,0x4345,0x0,0x0,0x0,0x3f15,0x3268,0x4d03,0x0,0x0,0x0,0x2311ada5,0x0,0x0,0x0,0x41f3,0x0,0x0,0x0,0x0,0x4082,0x0,0x0,0x0,0x429b,0x0,0x46a1,0x0,0x0,0x0,0x4360,0x2236,0x0,0x0,0x0]

private def p25 : Array ℕ := #[0x13f7,0x0,0x0,0x0,0x4ea8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x14e6,0x25bd,0x1de19564,0x0,0x0,0x1370218d,0x1bc99134,0x2ae6,0x12d0,0x0,0x0,0x0,0x39b9,0xfd2,0x0,0x0,0x0,0xba2,0x0,0x0,0x22fa,0x3900,0x0,0x0,0x2f32,0x0,0x0,0x0,0x4c09,0x0,0x500f,0x0,0xd0f,0x0,0x11c4,0x0,0x0,0x0,0x27fecee7,0x4b75,0x52ed,0xd0c926c,0x25e68a53,0x3f20,0x8b48e59,0xe3c,0x0,0x0,0x0,0x1fcc,0x0]

private def p26 : Array ℕ := #[0x0,0x0,0x0,0x0,0x0,0x363c,0x4d3a,0x20eb,0x0,0xfa9,0x0,0x1cbb,0x4097,0x0,0x0,0x0,0x3c67,0x2fba,0x0,0x0,0x24a10f25,0x0,0x132b,0x0,0x22893270,0x2e81,0x22439e28,0x0,0x0,0x0,0x0,0x3dd4,0x0,0x0,0x1a81,0x0,0x0,0x1896,0x0,0x8cfed468e4e1671,0x427b,0x0,0x0,0x30ea,0x0,0x0,0x0,0x0,0x0,0x0,0x1d4d,0x0,0x0,0x0,0xbae8c8e92c6,0x0,0x0,0x0,0x3257,0x0,0x0,0x0,0x0,0x0]

private def p27 : Array ℕ := #[0x3f4a,0x1b30,0x0,0x0,0x39e8,0x1a8a,0x0,0x0,0x2092,0x0,0x0,0xca2,0x0,0x0,0x1e21,0x0,0x0,0x0,0x0,0x1daa92ff,0x0,0x0,0x0,0x24adb725,0x28b0,0x4d61,0x42f4,0x0,0x0,0x0,0x1355,0x5206,0x0,0x0,0x0,0x0,0x0,0x0,0x2894497b,0xebb,0x0,0x1e48,0x1152dc140fc5,0x0,0x0,0x17d1,0x0,0x0,0x0,0x0,0x3dde,0x338e,0x0,0x3266,0x0,0x2739,0x0,0x46b8,0x0,0x0,0x0,0x2611,0x0,0x0]

private def p28 : Array ℕ := #[0x0,0x0,0xc77,0x0,0xcf4d299907d,0x0,0x0,0x1502965a,0x2fa3,0x0,0x0,0x236e25d5,0x0,0x4ae2,0x0,0x42ac,0x17d3,0x46b2,0x0,0x0,0x0,0x0,0x0,0x1a89,0x0,0x46a0,0x2742,0x0,0x0,0x27b6,0x4419,0xb7c,0x240f9a9f,0x0,0x0,0x0,0x166f,0x0,0x0,0x2a94,0x480d,0x0,0x0,0x0,0x21ee8c78,0x0,0x0,0x0,0x0,0x523f,0x1b9d1d9a,0x100697dc,0x0,0x0,0x0,0x350d,0x0,0x0,0x2d43,0x0,0x3f5a,0x0,0x2913,0x44e0]

private def p29 : Array ℕ := #[0x3b2a,0x38a7,0x0,0x0,0x0,0x1ead3477,0x0,0x0,0x0,0x28d41144,0x0,0x5314,0x10a7,0x15400d14,0x2034,0x1e4b91b1,0x0,0x0,0x32c9,0x0,0x1952,0x0,0x0,0x0,0x298ab57a,0x31eb,0x0,0x0,0xe81,0x327c,0x0,0x0,0x3e25,0x2e4c,0x1d0ea19f,0x0,0x4f64,0x0,0x35ed,0x0,0x0,0x0,0x1440,0x2363,0x1846,0x0,0x0,0x0,0x2fb9,0x0,0x1a372285,0x50d1,0x0,0x375a,0x24b71630,0x0,0x0,0x442e,0x0,0x4834,0x0,0x3ffe,0x0,0x4404]

private def p30 : Array ℕ := #[0xe28,0x0,0x0,0x0,0x0,0x3607,0x0,0x0,0x0,0x0,0x0,0x2508,0x20b5b2fb,0x0,0x4571,0x0,0x2ecb,0x0,0x0,0x16d98b65,0x1a08,0x0,0xf07116d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3038,0x0,0x0,0x3640,0x0,0x0,0x0,0x198b,0x0,0x3b40,0x0,0x3f46,0x0,0x0,0x42e1,0x1330,0x46e7,0x0,0x0,0x1f2f0f00,0x0,0x0,0x0,0x0,0x0,0x1039,0x155c,0x0,0x0,0x0,0x112c,0x0,0x1230151b2289]

private def p31 : Array ℕ := #[0x0,0x106d,0x0,0x1e59,0x2573,0x0,0x50f8,0x0,0x0,0x0,0x0,0x16ec,0x1299,0x0,0x0,0x0,0x0,0x0,0x1fc6,0x0,0x186d,0x1ae0,0x0,0x3bbf,0x143d,0x16b0,0x0,0x4b5a,0x0,0x0,0x0,0x0,0x0,0x1fd989b8,0x0,0x0,0x0,0x3b83,0x0,0x15aa,0x181d,0x0,0xbdc,0x0,0x0,0x4de7,0xb7a,0x0,0xb2e515a1b07,0x24db8c84,0x0,0x0,0x1e7816d7,0x0,0x0,0x0,0x0,0x1bf4,0x304d,0x0,0x0,0x0,0x2c1d,0x0]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<1024 then (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0)))) else (if n<1536 then (if n<1280 then (if n<1152 then (if n<1088 then p16[n%64]?.getD 0 else p17[n%64]?.getD 0) else (if n<1216 then p18[n%64]?.getD 0 else p19[n%64]?.getD 0)) else (if n<1408 then (if n<1344 then p20[n%64]?.getD 0 else p21[n%64]?.getD 0) else (if n<1472 then p22[n%64]?.getD 0 else p23[n%64]?.getD 0))) else (if n<1792 then (if n<1664 then (if n<1600 then p24[n%64]?.getD 0 else p25[n%64]?.getD 0) else (if n<1728 then p26[n%64]?.getD 0 else p27[n%64]?.getD 0)) else (if n<1920 then (if n<1856 then p28[n%64]?.getD 0 else p29[n%64]?.getD 0) else (if n<1984 then p30[n%64]?.getD 0 else p31[n%64]?.getD 0)))))

private def marked (d : ℕ) : Bool :=
  let x := d-0
  inBucket (x/2048+1) 4 (packed (x%2048))

private def upperSums : List ℕ := [86193766, 82467495, 85181378, 81455107, 83097569, 79371298, 71431408, 83214387, 79488116, 81130578, 77404307, 69464417, 86786563, 80118190, 76391919, 68452029, 66368220, 84850847, 84984148, 83579330, 76910957, 73184686, 85783336, 82900339, 81495521, 74827148, 71100877, 63160987, 84770948, 81887951, 80483133, 73814760, 70088489, 62148599, 60064790, 87316079, 82803957, 79920960, 78516142, 71847769, 68121498, 60181608, 58097799, 57085411, 80868335, 83884633, 81001636, 79596818, 72928445, 69202174, 86312946, 81800824, 78917827, 77513009, 70844636, 67118365, 59178475, 85300558, 80788436, 77905439, 76500621, 69832248, 66105977, 58166087, 56082278, 83333567, 78821445, 75938448, 74533630, 67865257, 64138986, 56199096, 54115287, 53102899, 83408531, 77030137, 72518015, 69635018, 68230200, 61561827, 57835556, 49895666, 47811857, 46799469, 44832478, 86789173, 80120800, 83137098, 80254101, 78849283, 72180910, 68454639, 85565411, 81053289, 78170292, 76765474, 70097101, 66370830, 58430940, 84553023, 80040901, 77157904, 75753086, 69084713, 65358442, 57418552, 55334743, 82586032, 78073910, 75190913, 73786095, 67117722, 63391451, 55451561, 53367752, 52355364, 82660996, 76282602, 71770480, 68887483, 67482665, 60814292, 57088021, 49148131, 47064322, 46051934, 44084943, 83744117, 78678484, 72300090, 67787968, 64904971, 63500153, 56831780, 53105509, 45165619, 43081810, 42069422, 40102431, 33799001, 86746074, 85341256, 78672883, 86201303, 81689181, 78806184, 77401366, 70732993, 67006722, 84117494, 79605372, 76722375, 75317557, 68649184, 64922913, 56983023, 83105106, 78592984, 75709987, 74305169, 67636796, 63910525, 55970635, 53886826, 81138115, 76625993, 73742996, 72338178, 65669805, 61943534, 54003644, 51919835, 50907447, 86278712, 81213079, 74834685, 70322563, 67439566, 66034748, 59366375, 55640104, 47700214, 45616405, 44604017, 42637026, 82296200, 77230567, 70852173, 66340051, 63457054, 62052236, 55383863, 51657592, 43717702, 41633893, 40621505, 38654514, 32351084, 86864741, 81548665, 76483032, 70104638, 65592516, 62709519, 61304701, 54636328, 50910057, 42970167, 40886358, 39873970, 37906979, 31603549, 27621037, 87010198, 84688745, 83283927, 76615554, 84143974, 79631852, 76748855, 75344037, 68675664, 64949393, 82060165, 77548043, 74665046, 73260228, 66591855, 62865584, 54925694, 81047777, 76535655, 73652658, 72247840, 65579467, 61853196, 53913306, 51829497, 85459180, 79080786, 74568664, 71685667, 70280849, 63612476, 59886205, 51946315, 49862506, 48850118, 84221383, 79155750, 72777356, 68265234, 65382237, 63977419, 57309046, 53582775, 45642885, 43559076, 42546688, 40579697, 85554947, 80238871, 75173238, 68794844, 64282722, 61399725, 59994907, 53326534, 49600263, 41660373, 39576564, 38564176, 36597185, 30293755, 84807412, 79491336, 74425703, 68047309, 63535187, 60652190, 59247372, 52578999, 48852728, 40912838, 38829029, 37816641, 35849650, 29546220, 25563708, 87046686, 83359495, 78043419, 72977786, 66599392, 62087270, 59204273, 57799455, 51131082, 47404811, 39464921, 37381112, 36368724, 34401733, 28098303, 24115791, 23368256, 86354089, 86915633, 84032636, 82627818, 75959445, 83487865, 78975743, 76092746, 74687928, 68019555, 64293284, 81404056, 76891934, 74008937, 72604119, 65935746, 62209475, 54269585, 86770062, 80391668, 75879546, 72996549, 71591731, 64923358, 61197087, 53257197, 51173388, 84803071, 78424677, 73912555, 71029558, 69624740, 62956367, 59230096, 51290206, 49206397, 48194009, 83565274, 78499641, 72121247, 67609125, 64726128, 63321310, 56652937, 52926666, 44986776, 42902967, 41890579, 39923588, 84898838, 79582762, 74517129, 68138735, 63626613, 60743616, 59338798, 52670425, 48944154, 41004264, 38920455, 37908067, 35941076, 29637646, 84151303, 78835227, 73769594, 67391200, 62879078, 59996081, 58591263, 51922890, 48196619, 40256729, 38172920, 37160532, 35193541, 28890111, 24907599, 86390577, 82703386, 77387310, 72321677, 65943283, 61431161, 58548164, 57143346, 50474973, 46748702, 38808812, 36725003, 35712615, 33745624, 27442194, 23459682, 22712147, 84333248, 80646057, 75329981, 70264348, 63885954, 59373832, 56490835, 55086017, 48417644, 44691373, 36751483, 34667674, 33655286, 31688295, 25384865, 21402353, 20654818, 19206901, 85876558, 84471740, 85033284, 82150287, 80745469, 74077096, 81605516, 77093394, 74210397, 72805579, 66137206, 62410935, 85900101, 79521707, 75009585, 72126588, 70721770, 64053397, 60327126, 52387236, 84887713, 78509319, 73997197, 71114200, 69709382, 63041009, 59314738, 51374848, 49291039, 82920722, 76542328, 72030206, 69147209, 67742391, 61074018, 57347747, 49407857, 47324048, 46311660, 86999001, 81682925, 76617292, 70238898, 65726776, 62843779, 61438961, 54770588, 51044317, 43104427, 41020618, 40008230, 38041239, 86703680, 83016489, 77700413, 72634780, 66256386, 61744264, 58861267, 57456449, 50788076, 47061805, 39121915, 37038106, 36025718, 34058727, 27755297, 85956145, 82268954, 76952878, 71887245, 65508851, 60996729, 58113732, 56708914, 50040541, 46314270, 38374380, 36290571, 35278183, 33311192, 27007762, 23025250, 84508228, 80821037, 75504961, 70439328, 64060934, 59548812, 56665815, 55260997, 48592624, 44866353, 36926463, 34842654, 33830266, 31863275, 25559845, 21577333, 20829798, 82450899, 78763708, 73447632, 68381999, 62003605, 57491483, 54608486, 53203668, 46535295, 42809024, 34869134, 32785325, 31772937, 29805946, 23502516, 19520004, 18772469, 17324552, 81794790, 78107599, 72791523, 67725890, 61347496, 56835374, 53952377, 52547559, 45879186, 42152915, 34213025, 32129216, 31116828, 29149837, 22846407, 18863895, 18116360, 16668443, 14611114, 87001721, 84118724, 82713906, 83275450, 80392453, 78987635, 72319262, 86226076, 79847682, 75335560, 72452563, 71047745, 64379372, 60653101, 84142267, 77763873, 73251751, 70368754, 68963936, 62295563, 58569292, 50629402, 83129879, 76751485, 72239363, 69356366, 67951548, 61283175, 57556904, 49617014, 47533205, 86228521, 81162888, 74784494, 70272372, 67389375, 65984557, 59316184, 55589913, 47650023, 45566214, 44553826, 85241167, 79925091, 74859458, 68481064, 63968942, 61085945, 59681127, 53012754, 49286483, 41346593, 39262784, 38250396, 36283405, 84945846, 81258655, 75942579, 70876946, 64498552, 59986430, 57103433, 55698615, 49030242, 45303971, 37364081, 35280272, 34267884, 32300893, 25997463, 84198311, 80511120, 75195044, 70129411, 63751017, 59238895, 56355898, 54951080, 48282707, 44556436, 36616546, 34532737, 33520349, 31553358, 25249928, 21267416, 82750394, 79063203, 73747127, 68681494, 62303100, 57790978, 54907981, 53503163, 46834790, 43108519, 35168629, 33084820, 32072432, 30105441, 23802011, 19819499, 19071964, 86444658, 80693065, 77005874, 71689798, 66624165, 60245771, 55733649, 52850652, 51445834, 44777461, 41051190, 33111300, 31027491, 30015103, 28048112, 21744682, 17762170, 17014635, 15566718, 85788549, 80036956, 76349765, 71033689, 65968056, 59589662, 55077540, 52194543, 50789725, 44121352, 40395081, 32455191, 30371382, 29358994, 27392003, 21088573, 17106061, 16358526, 14910609, 12853280, 83906200, 78154607, 74467416, 69151340, 64085707, 57707313, 53195191, 50312194, 48907376, 42239003, 38512732, 30572842, 28489033, 27476645, 25509654, 19206224, 15223712, 14476177, 13028260, 10970931, 10314822]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 87337911 := by decide +kernel
private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<0 ∨ 43602255≤q-156659319-u) || marked (q-156659319-u))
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
private theorem micro0 : WindowCheck.clear marked 0 28306208 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 28306208 32285602 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 32285602 34598827 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 34598827 36235473 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 36235473 38071416 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 38071416 40127813 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 40127813 42349892 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 42349892 43602255 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 0≤d) (ub : d<43602255) : marked d=false := by
  by_cases cut0 : d<28306208
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 0 28306208 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 0≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<28306208)) micro0
  by_cases cut1 : d<32285602
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 28306208 32285602 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 28306208≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<32285602)) micro1
  by_cases cut2 : d<34598827
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 32285602 34598827 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 32285602≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<34598827)) micro2
  by_cases cut3 : d<36235473
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 34598827 36235473 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 34598827≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<36235473)) micro3
  by_cases cut4 : d<38071416
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 36235473 38071416 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 36235473≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<38071416)) micro4
  by_cases cut5 : d<40127813
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 38071416 40127813 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 38071416≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<40127813)) micro5
  by_cases cut6 : d<42349892
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 40127813 42349892 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 40127813≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<42349892)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 42349892 43602255 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 42349892≤d)) (by simpa only [Nat.zero_add] using (ub : d<43602255)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (0 ≤ d ∧ d < 43602255) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,range,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 5425170≤d := RankMinimum.floorD l hl
  have minU : 10314822≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤82448258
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<87337911; change q≤156659319+92763080 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u ∨ q-156659319-u<0 ∨ 43602255≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 0≤d := range.1
  have high : d<43602255 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<0 ∨ 43602255≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := RankAbsence.answer
