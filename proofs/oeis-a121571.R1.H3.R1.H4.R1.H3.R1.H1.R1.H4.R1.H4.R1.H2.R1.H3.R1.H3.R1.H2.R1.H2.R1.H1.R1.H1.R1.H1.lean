import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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

private def cheapD : Finset ℕ := (List.range' 46 5).toFinset
private def cheapU : Finset ℕ := (List.range' 51 5).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 5) :
    14762245 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 5079448 5 14762245 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 26).sublistsLen 5) :
    24242605 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 26) List.nodup_range' costUp 7992556 5 24242605 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum
namespace RankAbsence
open Sparse148Arithmetic
private abbrev cap : ℕ := 92763080
private abbrev rank : ℕ := 5
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([249070791,249422399] : List ℕ)

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap := by
  have alternatives : q=249070791 ∨ q=249422399 := by
    simpa only [P,List.mem_cons,List.not_mem_nil,or_false] using inside
  rcases alternatives with rfl | rfl <;> decide

private abbrev rowCap : ℕ := 68520475

private def p0 : Array ℕ := #[0x0,0x392e,0x145ea2f5,0x1e9a1e6d,0x0,0x1d45,0x1bfa9ec5,0x0,0x35b0,0x0,0x33c5,0x2d27,0x304e,0x312d,0x3129,0x0,0x3a9b,0x0,0x1f50acf9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d05,0xde8192b31bb,0x0,0x0,0x0,0x18602d8b,0x1f16,0x0,0x395a,0x16481c3a,0x1fe3,0x0,0x0,0x0,0x0,0x317f,0x33c3,0x0,0x0,0x0,0x11e39ff0af93,0x0,0x0,0x0,0x7762ba396fe9ea9,0x0,0x22af,0x0,0x0,0x0,0x1e7f,0x0,0x2e7c,0x29f4,0x3282,0x28cc,0x21be2a4c,0x1d9f]

private def p1 : Array ℕ := #[0x23c12e52,0x3d1e,0x1fa62219,0x0,0x4352,0x1be6,0x1fa53cb0,0x1fec,0x40b6,0x0,0x25143880,0x0,0x1e432a39,0x2bb9,0x0,0x17dfa06b,0x1304a456,0x40b9,0x0,0x112fcf8b1c3b,0x1b87,0x205ba31c,0x1f8d,0x0,0x0,0xf21dcf69eec,0x0,0x1ef9a7c1,0x3874,0x2bc7,0x1bee,0x2391,0x0,0x1e832797,0xfd293719da8,0x238f,0x0,0x1e1c,0xec691599c53,0x0,0x2059,0x1cca,0x3984,0x39e1,0x3d8a,0x1d5b,0x24fe,0x48626b62a6f510820fa,0xf9cd4821e21,0x31a9,0x24fc,0x1b881de0,0x3a43,0xf21d2101c73,0x12bfa0cc,0x32e0,0x0,0x0,0x2da0,0x0,0x0,0x0,0x24e7a97d,0x2b73]

private def p2 : Array ℕ := #[0x0,0x0,0x1167d2a69f4d,0x0,0x0,0x26ec,0x344d,0x1da31dc9,0x0,0xbc3515e21cf,0x0,0x33df,0x0,0x156e9c6d,0x0,0x17d7a802,0x4465,0x240726ba,0x486b,0x497a,0x0,0x0,0x0,0x21c3a095,0x0,0x0,0x0,0x1c65,0x1dda,0x0,0xc4714b79fb7,0x2d18,0x24bdabe0,0x2851,0x253f,0x4568,0x0,0x28e2,0x0,0x4138,0x348b,0x1e9824b2,0x112298419dd2,0x4136,0x0,0x17d3a7fa,0x202d2c53,0x19d6ac00,0x0,0x11e51cf4,0x0,0x2310a7d0,0x27cc,0x0,0x42a5,0x0,0x1f4ea61f,0x1d73,0x2151aad4,0x2485,0x1d36b662,0x1071d939adc0,0x1fea3e73,0x0]

private def p3 : Array ℕ := #[0x19192537,0x2e43,0x293d,0x0,0x0,0x2763,0x0,0x28cf,0x3630,0x3241,0x25f2,0x249f,0x0,0x0,0x21c2,0x339f,0x17d82a66,0x0,0x0,0x0,0x14b0a8d0,0x0,0x1e51b4f6,0x0,0x8152e3f1298a4a0,0x0,0x1863260c,0x2419,0x34cc,0x3418,0x0,0x0,0x251f,0x2fe8,0x1492a33b,0x0,0x0,0x0,0x0,0x269e,0x0,0x1919a87b,0x0,0x3639,0x19a99d03,0x0,0x3759,0x268c,0x3155,0x2a92,0x1f29,0x225c,0x0,0x2662,0x49fa,0x0,0x0,0x0,0x34c4,0x1a601e70,0x4573,0x38c6,0x0,0x3090]

private def p4 : Array ℕ := #[0x0,0x3496,0x3179,0x0,0x357f,0x1c66,0x2d49,0x1f93209c,0x1af6b14f,0x0,0x0,0x0,0x1a2b9bd9,0x0,0x385d,0x0,0x189eb027,0x18422490,0x1a16b193,0x0,0x0,0x175b2060,0x0,0x1bad32bc,0x0,0x0,0x0,0x332a,0x0,0x0,0x0,0x19553194,0x0,0x359a,0x0,0x1070173d2959,0x21cd,0x0,0x0,0x0,0x3cdc,0x1b0ca1d7,0x2071294f,0x1ca2,0x0,0x31e9,0x0,0x0,0x0,0x2a82,0x0,0x29f7,0x0,0x444d,0x0,0x25c7,0x2344,0x200eaabc,0x0,0x1e7b,0x19ab1f14,0x13f6a68c,0x0,0x2bf3]

private def p5 : Array ℕ := #[0x2bef,0x27eb,0x26b3,0x0,0x13dfa012,0x11dda121,0x139a2283,0x2527,0x418a,0x1e059d66,0x0,0x1f85,0x0,0x0,0x1bb8,0x3e43,0x3b2d,0x488e,0x0,0x0,0x2528,0x23f0,0x0,0xf8c54612115,0x3d78,0x108de090a4ba,0x20f2,0x1d009ce5,0xe5216aa25a7,0x1f03a08a,0x1aa01cc2,0x3c9a,0x127edca32177,0x0,0x2d05,0x386a,0x0,0x498d,0x0,0x0,0x0,0x22aebdb0,0xedb98819e52,0x0,0xfdd114421f7,0x1f72,0x2cd3,0x22e4,0x17659c95,0xd90d7391dc5,0x32d1,0x0,0x154da276,0xc84d5211dee,0xba8533e2566,0x0,0x8d94fc75bbb1e46,0x4829,0x1dbe224c,0x0,0x3aed668cae6506fa0a4,0x2e40,0x1ba62f9f,0x0]

private def p6 : Array ℕ := #[0x1caf,0x0,0x0,0xb02155d9d98,0x3380,0x300e,0x273f,0x1fb3,0x24cb2b45,0x23b9,0x273d,0xd2cd683234e,0x22b330af,0x1c5cb10c,0x230d,0x146b1f1e,0x0,0x2cdc,0x2c28,0x0,0x0,0x0,0x163727f8,0x4821,0x44cd,0x20dd,0x47e0,0x43f1,0x0,0x247a,0x208b,0x0,0x0,0x0,0x29d9,0x0,0x16bf25d1,0x2ddb,0x18c229d7,0x463a,0x140e21a1,0x929ae7e54d5a8fb,0x1157961125a7,0x420a,0x0,0x35c9,0x0,0x0,0x4aa4,0x0,0x0,0x0,0x233a2c66,0x39c7,0x4a7a,0x129d94c4a30e,0x2836,0x16c7a714,0x0,0x2559,0x3736,0x1dcaa95f,0x0,0x0]

private def p7 : Array ℕ := #[0x0,0x2f40,0x0,0x47e1,0x0,0x11101e49a94d,0x0,0x29a3,0x0,0x3863,0x37af,0x0,0x3bb5,0x0,0x19bfa65c,0x0,0x3785,0x0,0x0,0x0,0x0,0x18009e81,0x0,0x0,0xe7415282489,0x209a,0x1fda,0x0,0x2620,0x1cb134ec,0x0,0x1c79215f,0x0,0x3532,0x0,0x0,0x3884,0x45e5,0x0,0x12fb1bf4,0xd151653a207,0x24851ffa,0x1c28,0x13c6a1c6,0x1dd7,0x0,0x0,0x0,0x369f,0x1c8b329b,0x0,0x0,0x0,0x34e6,0x0,0x1ae0ae14,0x0,0x2395,0x0,0x29e4,0x1d37,0x1a6a1f65,0x0,0x38da]

private def p8 : Array ℕ := #[0x0,0x0,0x0,0x0,0x3653,0x0,0x0,0x0,0x0,0x0,0x0,0x4030,0x1b20a0d2,0x15041cce,0xe91cead9cca,0x0,0x3211,0x0,0x3617,0x0,0x0,0x0,0x256e,0x223cace6,0x2974,0x0,0x20cea730,0x0,0x15ba9d1f,0x0,0x1eb6b5c0,0x317d,0x2745,0x0,0x0,0x198a2d4d,0x0,0x26db,0x2e53,0x2ae1,0x2212,0x22ab,0xace5511a618,0x13589e8c,0x1de2,0x0,0x201ca1e8,0x20a4399b,0x1de0,0x0,0x2eba,0x356b,0x28be,0x24ec,0x0,0x0,0x0,0x0,0x0,0xfa79bb0,0x10acd20723ae,0x2355,0x0,0x1f4d]

private def p9 : Array ℕ := #[0x0,0x20b0,0x36d8,0x182424b6,0x162ca4ac,0x1c80,0x22e72851,0x1c822086,0x162ba07c,0x0,0x106792109c74,0x1108123f23ce,0x1413a07a,0x0,0x0,0x1ff81f9e,0x0,0x0,0x0,0x0,0x1ded,0x0,0x48f4828ee9c515121f3,0x21e9,0x1153571826a8,0x10c2d2c71de1,0x3641,0x14ca21e7,0x2a00,0x1d53,0x210b,0x1b341db7,0x0,0x0,0x36c0,0x191c2a13,0x16ff1d49,0x2530c2b4,0x0,0x235d25e3,0x0,0x3e84,0x0,0x21452b6d,0x0,0x0,0x0,0x251e,0x210e212f,0x382d,0x33a5,0x10771eb6,0x18651cff,0x19feaedc,0x2750,0x156a1be7,0x2c9a,0x247e9fed,0x0,0x13ad26a4,0x0,0x0,0x20f3,0x4389]

private def p10 : Array ℕ := #[0x0,0x0,0x225b,0x7eb2c014f361d63,0x0,0x0,0x2474,0x205c2e07,0x0,0x0,0xbc9d463a811,0x3c88,0x0,0x11301c99,0x117e16bd2497,0x0,0x0,0x1e30,0x20e43172,0x1a8dad6e,0x0,0x3081,0x16a12c92,0x293e,0x0,0x25513094,0x3df5,0x0,0x0,0x163224b7,0x0,0x0,0x1d9c,0x4335,0x0,0x1b7a31aa,0x0,0x3afa,0x2aab,0x0,0x1e6a,0x0,0x0,0x2a3d,0x0,0x0,0x0,0x260d,0x0,0x0,0x3317,0x0,0x0,0x0,0x2ee7,0x0,0x0,0x0,0x2de2,0x0,0x2203,0x0,0x277a,0x398e]

private def p11 : Array ℕ := #[0x1dd3,0x0,0x110c1f3f,0x0,0x31d6,0x16f3a820,0x0,0x0,0x236b2da6,0x29b7,0x0,0x0,0x42a6,0x0,0x0,0x1f40,0x400a,0x3c1b,0x497c,0x0,0x1ded298d,0x1bf5b03e,0x0,0x17899fbf,0x1592255d,0x0,0x0,0x22099b8f,0x1dd3,0x2270,0xf709e81,0x0,0x0,0x1e40,0x0,0x1ea39cf5,0xe561be431ab,0x2b1b,0x0,0x0,0x2d7b,0x26eb,0x1f4f1cfc,0x2660,0x42a4,0x0,0x3a6e,0x0,0xf9d0fd69d87,0x1c1e,0x0,0x3935,0x3cde,0x0,0x0,0x3505,0xa160eba9cc6,0x0,0x217b,0x0,0x3114,0x3bdb,0x12699d4b,0x3fe1]

private def p12 : Array ℕ := #[0x0,0x0,0x0,0x0,0x0,0x0,0x28d1,0x2ac7,0x0,0x0,0x24a1,0x0,0x0,0x13201eb8,0x0,0x3a9a,0x0,0x11082123,0xf251d34,0x0,0x0,0x1bc1,0x0,0x2ed0,0x0,0x260e,0x23dfa76d,0x48ce,0x0,0x0,0x0,0x1fe9,0x0,0x23ef,0x0,0x1bb9,0x11899d2e,0x1d161fbf,0x1f0b,0x0,0x2b34,0x146d27a5,0x0,0x44bc,0x0,0x246124aa,0x0,0x408c,0xcf7d4269f6a,0x4492,0x21ef1d26,0x408a,0xf26d20ea12c,0x0,0x3fae,0x1980ab54,0x0,0xe6c9c48,0x0,0x22baa724,0x0,0x0,0x41f9,0x0]

private def p13 : Array ℕ := #[0x45ff,0x1cc7,0x20fba1a5,0x7c1096290669fb7,0x0,0x1046d8e3aa3f,0x1ee39d75,0xe761ae69c9d,0x0,0x2d97,0x2891,0x319d,0x0,0x0,0x4678,0x2823,0x0,0x18caa0e0,0x4248,0x1acda3f3,0x0,0x1ee2,0x1e0a,0x0,0x178229ba,0x0,0x330a,0x0,0x28b5,0x116cd3871f61,0x0,0x0,0x7ffae141242a24d,0x21dab461,0x2560,0x26bf,0x1a101e1d,0x3031,0x0,0x0,0x0,0x0,0x2879,0x2abd,0x23902cb3,0x0,0x0,0x1346a5f2,0x21781c9e,0x27cf,0x282c,0x1ac6abd5,0x18cf1c57,0x0,0x1b56a3fc,0x0,0x0,0x29e6,0x0,0x0,0x0,0x25b6,0x24a727fa,0x0]

private def p14 : Array ℕ := #[0x0,0x0,0x3418,0x1dc4,0x44c7,0x381a,0x0,0x0,0x0,0x33ea,0x0,0x0,0x34d3,0x1534a133,0x2991,0x0,0x1aa0b0a3,0x1d03,0x1f48b947,0x0,0x0,0x0,0x37b1,0x0,0x0,0x2fd8,0x19c0b0e7,0x0,0x34ed,0x0,0x0,0x1b573210,0x23b09e70,0x3ab4,0x0,0x327e,0x0,0x3684,0x0,0x0,0x0,0x34ee,0x33b3,0x4114,0x0,0x0,0x2f83,0x22d6,0x0,0x356d,0x201b28a3,0x1bf6,0x0,0x313d,0x3381,0x0,0x0,0x0,0x0,0x294b,0x0,0x10e858782d51,0x0,0x251b]

private def p15 : Array ℕ := #[0x0,0xfdc55082921,0x0,0x0,0x32aa,0x25e0,0x1de6,0x2b47,0x0,0x0,0x2607,0x0,0x0,0x0,0x134421d7,0x247b,0x10379547208c,0x1daf9cba,0x0,0x1fb2a0c0,0x0,0x0,0x0,0x3d97,0x3a81,0x463b,0x0,0x0,0x0,0x2105a344,0x0,0x140b2069,0x3ccc,0x20c5c075,0x40d2,0x1c39,0x389c,0x3d5b,0x3ca2,0x3bee,0x389a,0x0,0x0,0x37be,0x4378,0x0,0x0,0x0,0x0,0x0,0x1da6,0x0,0xfb21e8da1dc,0x1ec6,0x0,0x0,0x0,0x1acb9d19,0x3225,0x399d,0x0,0x3167,0xb7d52e824ba,0x1ab6a1e1]

private def p16 : Array ℕ := #[0x0,0x477d,0x1d6821a0,0x1f441db1,0x2033,0x0,0x1b502ef3,0x3a58,0x1b0a9c03,0x0,0x0,0x1cec,0x32d4,0x2f62,0x1b6d2786,0x0,0x24752a99,0x9aa9186a160,0x11ab1f1e,0x22a2,0x44ba,0xe03583026a8,0x0,0x1e72,0x1ecf,0x16182278,0x0,0x0,0x0,0x0,0x2414abc2,0x4775,0x2210a2cd,0x24c3,0x0,0x4345,0x1e9d,0x474b,0x1fdf,0x0,0x23e5,0x0,0x292d,0x0,0x2527ad33,0x24cb2d2f,0x186c292b,0x22c7253c,0x2464,0x147fa84f,0x112c95bb24fb,0x20af210c,0x245c2034,0x0,0x0,0x0,0x0,0x0,0x0,0x4a0f,0x2bba,0x3c6d,0x24e72fc0,0x45df]

private def p17 : Array ℕ := #[0x278a,0x1671a668,0x127855c82279,0x21a1,0x0,0x1d74a8b3,0x4261,0x0,0x0,0x2e94,0x0,0x0,0x3dda,0x21ca3be7,0x474c,0x28f7,0x1cd52a56,0x1bdbacfd,0x0,0x0,0x3b09,0x0,0x25b0,0x0,0xdb6572a29b6,0x0,0x0,0x0,0x2a24,0x1dd5,0x0,0x2bc3,0xe4917b629a4,0x1fee,0x1f2e,0x13c9a3f4,0x2574,0x38b6,0x0,0xf2f1c2320b3,0x0,0x3486,0x0,0x1c462b91,0x37d8,0x0,0x0,0x0,0xcea15fda15b,0x242f1f4e,0x2561,0x26e1,0x1d2b,0x0,0x2131,0x0,0x1af9a48e,0x1c3531ef,0x39f9,0x0,0x205e,0x343a,0x0,0x1a8aad68]

private def p18 : Array ℕ := #[0x0,0x22e9,0x0,0x2938,0x24b09c8b,0x1eb9,0x0,0x1c171e2e,0x2298ba72,0x3884,0x0,0x21cb,0x1b2135a7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2026,0x14ae1c22,0x1ccd9caf,0x234f2d62,0x0,0x0,0x356b,0x37af,0x0,0x0,0x0,0x21e6ac3a,0x28c8,0x3040,0x0,0x0,0x15649c73,0x0,0x2ecf,0x0,0x2699,0x0,0x18742a9f,0x3268,0x0,0x366e,0x16d3acb8,0x2a35,0x31ad,0x0,0x8b00aa354bba56c,0x13029de0,0x2d7d,0x0,0x1fc6a13c,0x204e38ef,0x0,0x22513cf5,0x0,0x34bf,0x2812,0x1c62ae25,0x0,0x0]

private def p19 : Array ℕ := #[0x2457,0x0,0x0,0x0,0x2302,0x22a9,0x138421da,0x0,0x0,0x4090,0x362c,0x240a,0xe8c95d6a400,0x3c60,0x114897d9a806,0x1c2c1fda,0x15d59fd0,0x0,0x207923d6,0x10cd91e92322,0x13bd9fce,0x2347,0x0,0x1ef2,0x0,0x1f17,0x0,0x0,0x3dcd,0x0,0xe959ce2a147,0x213d,0x2250a5fc,0x212fa543,0x1b133595,0x1474213b,0x0,0x0,0x126aa05f,0x1ade1d0b,0x3d34,0x0,0x1b0a20a5,0x18c62967,0xe869c821c9d,0x0,0x0,0x23072537,0x0,0x3793,0x347d,0x41de,0x0,0x0,0x0,0x0,0x20b82083,0x1bc0a212,0xcbe52449e0e,0xee1dd389e0a,0x180f1c53,0x19a8ae30,0x13522059,0x3757]

private def p20 : Array ℕ := #[0x2bee,0x24289f41,0x0,0x26ae,0x45b9,0x2ab4,0x2047,0x42dd,0x2481,0x0,0x0,0x7d5abd64ee01cb7,0x0,0x19afa1c6,0x0,0x2d5b,0x0,0x0,0x173da81b,0x0,0x24aa2c21,0x21b4,0x1153166723eb,0x0,0x24a927f1,0x18651d84,0x208e30c6,0x105e5a37acc2,0x229134cc,0x0,0x164b2be6,0x2892,0x184e2fec,0x2fe8,0x0,0x0,0x0,0x15dc240b,0x0,0x0,0x1cf0,0x4289,0x2002215f,0x468f,0x0,0x1d271c9e,0x188aa9ff,0x0,0x0,0x2d99,0x0,0x23872991,0x0,0x2d97,0x0,0x216f2561,0x165da50e,0x20b8a967,0x0,0x0,0x20de,0x1ea0b282,0x0,0x0]

private def p21 : Array ℕ := #[0x0,0x2e52,0x0,0x4a34,0x0,0x2d4d,0x2225a6ce,0x38e2,0x2ad4,0x3ce8,0x10b61e93,0x224b,0x1bd42572,0x2d3b,0x0,0x3141,0x3378,0x290b,0x0,0x2d11,0x4053,0x0,0x0,0x0,0x3c23,0x3b6f,0x0,0x3f75,0x0,0xdcfd7c9226f,0x0,0xed15a72b398,0x2a78,0x1e3f,0x2e7e,0x0,0x1d27,0x0,0x128f50969dd5,0x3d90,0x21db,0x0,0x0,0x11199c49,0xe2b187f9dab,0x495f,0x1e593505,0x3733,0x16679fac,0x0,0x30d5,0x25b4,0x41f8,0x3e09,0x0,0x3067,0x1ee41cdb,0x39d9,0x23a0,0x1f18,0x0,0x0,0x1c501f70,0x0]

private def p22 : Array ℕ := #[0x1b2d9c1a,0x0,0x1a3820cf,0x2dd2,0x187cb068,0x0,0x18ea1c9f,0x3f35,0x3b46,0x0,0x2da4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1db0,0x3266,0x0,0x1e0c,0x0,0x18b5ae36,0x0,0x0,0xe814ecf1c88,0x169d9ce5,0x208e,0x0,0x0,0x2e24,0x0,0x322a,0x26c1,0x0,0x0,0x0,0x241cc08c,0x0,0x0,0x2343,0xf1717541f54,0x0,0x2267,0x1cc01f13,0x0,0x0,0x0,0x282e,0x2f27,0x2a9f,0x0,0x240b23fe,0x2213aaf7,0x1e4a,0x13d09ebe,0x21f33dc9,0x1ffba2c4,0x0,0xefbd1b8a080,0x1c91,0x1ffabd5b,0x0]

private def p23 : Array ℕ := #[0x0,0x1c2d,0x392b,0x0,0x0,0x2c64,0x0,0x0,0x22a9a501,0x4164,0x20f9,0x3d5c49bc8084fe09f0b,0x1c32,0x20b12993,0x1cc9,0xe4b1a909bf1,0x0,0x1e993a98,0x0,0x1878a86c,0x0,0x0,0x22e61c99,0x243c,0x0,0x1ed8a034,0x20ce278e,0x1a77a43a,0x0,0xf639e36,0x8d78eaf1cfe,0x0,0x0,0x0,0x1d17b25e,0x0,0x0,0x8a0e9988f5a9e06,0x25a9,0x921aa9a115da1a5,0x1f8f21a1,0x10c259dab254,0x25a7,0xdeed3099e8b,0x1d771d71,0xbe152659d1e,0x2177,0x338b,0x0,0x0,0x2e4b,0x2a11,0x233a2c07,0x0,0x4a7a,0x25e1,0x21221bf2,0x0,0x119293c01ff8,0x2b29,0x30f2,0x0,0x1a7c2350,0x1e74]

private def p24 : Array ℕ := #[0x0,0x2fb8,0x0,0x348a,0x0,0x2b88,0x274e,0x182d28ad,0x4510,0x48b9,0x0,0x0,0x0,0x0,0x0,0x4432,0x0,0x0,0x0,0x0,0x0,0x14dea087,0xc71d50d28e5,0x2dc3,0x4a26,0x1c57,0xf795c4da5ea,0x0,0x0,0x298d,0x0,0x0,0x0,0x1eeda55d,0x312e,0x0,0x3441,0x182928a5,0x2cfe,0x0,0x235a9dc4,0x1d042475,0x0,0x0,0x2877,0x35d8,0x0,0x0,0x1fa426ca,0x0,0x1983ab7f,0x2530,0x1d8c370d,0x2e6b,0x203faed7,0x222a,0x196ea5e2,0x0,0x0,0x0,0x0,0x280e,0x32d5,0x0]

private def p25 : Array ℕ := #[0x36db,0x0,0x269d,0x0,0x0,0x18222ca5,0x226d,0x344a,0x0,0x2875,0x0,0x0,0x297b,0x0,0xf539ad09d3a,0x0,0x254b,0x0,0x3171,0x24c4,0x0,0x34c3,0x0,0x0,0xa7892e51fe0,0x3093,0x23e6,0x1f5ca014,0x0,0x0,0x0,0x0,0x0,0x22c7b2de,0x0,0x0,0x33fe,0x415f,0x0,0x2737,0x3200,0x0,0x20131fd4,0x2307,0x0,0x0,0x3bf6,0x0,0x0,0x0,0x0,0x356b,0x42cc,0x0,0x0,0x313b,0x0,0x0,0x3224,0x0,0x3c6f,0x1d11,0x2df4,0x1fe8a147]

private def p26 : Array ℕ := #[0x0,0x0,0x0,0x38f1,0x1a811c84,0x0,0x0,0x1a60a135,0x18f430d2,0x253b,0x0,0x1eee1d05,0x0,0x17b0a10b,0x0,0x39ac,0x3569,0x0,0x0,0x0,0x0,0x0,0x1b1726da,0x19aab23f,0x0,0x12ff20b4,0x11551e72,0x1792aa04,0x2278,0x25fc,0x0,0x0,0x1ec39e23,0x114121cc,0x0,0x0,0x0,0x0,0x477d,0x0,0x2221,0x1596a417,0x0,0x0,0x1df1,0x469f,0x0,0x0,0x11f7a339,0x0,0x0,0x1f26,0x16439fbf,0x24752898,0x0,0x2490,0x164d23b8,0x2896,0x0,0x2060,0x9018a1a905e9f88,0x123321cc,0x0,0x0]

private def p27 : Array ℕ := #[0x0,0x0,0x0,0x24b1a030,0x0,0x3bc1,0x178a1c63,0x4533,0x0,0x4939,0x124d557221cd,0x20f5,0x25d3,0x0,0x41b5,0x3edc,0x0,0x2565,0x219d,0x3aac,0xf4b96ffa652,0x2135,0x11a81af59d6d,0x0,0x954ce3f94d52222,0x2c51,0x2db0,0x0,0x0,0x4a38,0x0,0x0,0x16d4290a,0x23043e5b,0x1e0cb1ae,0x0,0x14bc22a2,0x0,0x2d7e,0x158ba38f,0xbdd97601d40,0x2f1d,0x0,0x1373a348,0x15a32321,0x15769e99,0x0,0x3c10,0x8eeaff21c109ef1,0x0,0x0,0x1bf02ae5,0x7730cfc5622214f,0x2eeb,0x0,0x0,0x0,0x0,0x24b5,0x1659ab66,0x0,0x0,0x13f52085,0x205e]

private def p28 : Array ℕ := #[0x23e2,0x0,0x1ca6a7e8,0x1aaf2db1,0x18ad1fb2,0x0,0x23b8,0x2981,0x0,0x0,0x2cd3,0x0,0x48b5,0x0,0x28a3,0x1d82,0x2242b9c6,0x1bec2188,0x488b,0x211f,0x3596,0x25262525,0x0,0x0,0x0,0x0,0x0,0x0,0x1714a67c,0x0,0x0,0x22f92cb6,0x1463a24c,0x24fc3aa4,0x0,0x3703,0x0,0x3674,0x0,0x0,0x0,0x2f94,0x0,0x0,0x471f,0x3a72,0x2e23,0x151a23b9,0x0,0x0,0x181e29f3,0x2604,0x37e1,0x35c2,0x2c0c,0x0,0x3101,0x0,0x44d4,0x488c,0x2cd1,0x29f8,0x0,0x0]

private def p29 : Array ℕ := #[0x0,0x21fb3c49,0x385a,0x0,0x0,0x1c0cad79,0x342a,0x0,0x23ab,0x0,0x0,0x0,0x0,0x30ac,0x132e212e,0x0,0x2534,0x3fe4,0x0,0x0,0x3986,0x1dda3597,0x1783a75a,0x0,0x0,0x0,0x232a,0x428a,0x0,0x2348229b,0x0,0x13509c9f,0x0,0x1e6b,0x1cd3,0x2271,0x3d21,0x0,0x39aa,0x0,0x0,0x2497,0x357a,0x0,0x0,0x0,0x2429,0x0,0x3c88,0x0,0x1ff9,0x0,0x1cb73858,0x357f,0x0,0x0,0x0,0x36e7,0x33d1,0x0,0x0,0x0,0x0,0x0]

private def p30 : Array ℕ := #[0x0,0x2166,0x11ee9d62,0x1036dd6db9c5,0x36ec,0x0,0xfd69d75,0x36ab,0x32bc,0x0,0x0,0x0,0x450d,0x2a08,0x2619,0x0,0x23d5,0x0,0x212427db,0x0,0x0,0x1959a11a,0x1f0c366b,0x3228,0x0,0x0,0x0,0x2df8,0x24542b75,0x2786,0x0,0x0,0x122993a2a2bd,0x180f2356,0x0,0x40cd,0x111d9a101e8d,0x0,0x0,0x0,0xbfc17a01e8b,0x0,0x2f65,0x0,0x0,0x2597,0x0,0x0,0x0,0x0,0x1fac20b3,0x1178cffd1c5b,0x21af24b9,0x1bf2,0x3069,0x1ff8,0x0,0x1676a15b,0x0,0x233130f3,0x0,0x16759d2b,0x28fc,0x4232]

private def p31 : Array ℕ := #[0x1607a462,0x2062a8bb,0x12661d1f,0x44cb,0x2032,0x1e4ab1d6,0x0,0x409b,0x0,0x2da6,0x0,0x0,0x1e98,0x2ca1,0x933f0e7e0f9234d,0x0,0x176daa28,0xf0f131c9e8c,0x0,0x219f,0xdbf1555a4c6,0x1dfe,0x0,0x3095,0x32cc,0x0,0x0,0x2c65,0x1fd3aea9,0x435f,0x0,0x0,0x3b77,0x3f2f,0x0,0x1f64ac18,0x0,0x21c3,0x0,0x7532d0e597625c9,0x0,0x1d93,0x2dd2,0x2199,0x0,0x0,0x24c8a081,0xf3915bf9c92,0x212f,0x0,0x0,0x13a7a187,0x1cff,0x48b3,0x1e033459,0x3687,0x1f00,0x0,0x1814a306,0x0,0x0,0x3d5d,0x251f,0x20b1afbb]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<1024 then (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0)))) else (if n<1536 then (if n<1280 then (if n<1152 then (if n<1088 then p16[n%64]?.getD 0 else p17[n%64]?.getD 0) else (if n<1216 then p18[n%64]?.getD 0 else p19[n%64]?.getD 0)) else (if n<1408 then (if n<1344 then p20[n%64]?.getD 0 else p21[n%64]?.getD 0) else (if n<1472 then p22[n%64]?.getD 0 else p23[n%64]?.getD 0))) else (if n<1792 then (if n<1664 then (if n<1600 then p24[n%64]?.getD 0 else p25[n%64]?.getD 0) else (if n<1728 then p26[n%64]?.getD 0 else p27[n%64]?.getD 0)) else (if n<1920 then (if n<1856 then p28[n%64]?.getD 0 else p29[n%64]?.getD 0) else (if n<1984 then p30[n%64]?.getD 0 else p31[n%64]?.getD 0)))))

private def marked (d : ℕ) : Bool :=
  let x := d-0
  inBucket (x/2048+1) 5 (packed (x%2048))

private def upperSums : List ℕ := [77726280, 76713892, 76278363, 75265975, 77497819, 77614637, 75530828, 74518440, 76611504, 75599116, 73515307, 73632125, 71548316, 70535928, 75268585, 67328695, 65244886, 64232498, 62265507, 76188025, 76304843, 74221034, 73208646, 77524299, 75440490, 75557308, 73473499, 72461111, 74554175, 73541787, 71457978, 71574796, 69490987, 68478599, 76937527, 73211256, 65271366, 63187557, 62175169, 60208178, 77088770, 76076382, 73992573, 74109391, 72025582, 71013194, 73106258, 72093870, 70010061, 70126879, 68043070, 67030682, 75489610, 71763339, 63823449, 61739640, 60727252, 58760261, 72358723, 71346335, 69262526, 77319234, 69379344, 67295535, 66283147, 74742075, 71015804, 63075914, 60992105, 59979717, 58012726, 77427936, 70759563, 67033292, 59093402, 57009593, 55997205, 54030214, 47726784, 77615725, 75531916, 75648734, 73564925, 72552537, 77880578, 76868190, 74784381, 74901199, 72817390, 71805002, 73898066, 72885678, 70801869, 70918687, 68834878, 67822490, 76281418, 72555147, 64615257, 62531448, 61519060, 59552069, 76432661, 75420273, 73336464, 73453282, 71369473, 70357085, 72450149, 71437761, 69353952, 77410660, 69470770, 67386961, 66374573, 74833501, 71107230, 63167340, 61083531, 60071143, 58104152, 71702614, 70690226, 68606417, 76663125, 68723235, 66639426, 65627038, 74085966, 70359695, 62419805, 60335996, 59323608, 57356617, 76771827, 70103454, 66377183, 58437293, 56353484, 55341096, 53374105, 47070675, 77582565, 74375332, 73362944, 71279135, 71395953, 69312144, 68299756, 70392820, 77320322, 69380432, 67296623, 75353331, 67413441, 65329632, 64317244, 72776172, 69049901, 61110011, 59026202, 58013814, 56046823, 77585175, 69645285, 76572787, 68632897, 66549088, 74605796, 66665906, 64582097, 63569709, 72028637, 68302366, 60362476, 58278667, 57266279, 55299288, 76119316, 74714498, 68046125, 64319854, 56379964, 54296155, 53283767, 51316776, 45013346, 76137258, 68197368, 75124870, 67184980, 65101171, 76884150, 73157879, 65217989, 63134180, 62121792, 77249093, 70580720, 66854449, 58914559, 56830750, 55818362, 53851371, 77554396, 74671399, 73266581, 66598208, 62871937, 54932047, 52848238, 51835850, 49868859, 43565429, 76806861, 73923864, 72519046, 65850673, 62124402, 54184512, 52100703, 51088315, 49121324, 42817894, 38835382, 76745764, 75733376, 73649567, 73766385, 71682576, 70670188, 75998229, 74985841, 72902032, 73018850, 70935041, 69922653, 72015717, 71003329, 68919520, 76976228, 69036338, 66952529, 65940141, 74399069, 70672798, 62732908, 60649099, 59636711, 57669720, 77757545, 74550312, 73537924, 71454115, 71570933, 69487124, 68474736, 70567800, 77495302, 69555412, 67471603, 75528311, 67588421, 65504612, 64492224, 72951152, 69224881, 61284991, 59201182, 58188794, 56221803, 77760155, 69820265, 76747767, 68807877, 66724068, 74780776, 66840886, 64757077, 63744689, 72203617, 68477346, 60537456, 58453647, 57441259, 55474268, 76294296, 74889478, 68221105, 64494834, 56554944, 54471135, 53458747, 51491756, 45188326, 77784025, 75700216, 72492983, 71480595, 69396786, 77453494, 69513604, 67429795, 66417407, 76450361, 68510471, 75437973, 67498083, 65414274, 77197253, 73470982, 65531092, 63447283, 62434895, 77562196, 70893823, 67167552, 59227662, 57143853, 56131465, 54164474, 77786635, 75702826, 67762936, 74690438, 66750548, 64666739, 76449718, 72723447, 64783557, 62699748, 61687360, 76814661, 70146288, 66420017, 58480127, 56396318, 55383930, 53416939, 77119964, 74236967, 72832149, 66163776, 62437505, 54497615, 52413806, 51401418, 49434427, 43130997, 76338718, 77981180, 74254909, 66315019, 76968792, 73242521, 65302631, 63218822, 75001801, 71275530, 63335640, 61251831, 60239443, 76771562, 75366744, 68698371, 64972100, 57032210, 54948401, 53936013, 51969022, 75672047, 72789050, 71384232, 64715859, 60989588, 53049698, 50965889, 49953501, 47986510, 41683080, 74924512, 72041515, 70636697, 63968324, 60242053, 52302163, 50218354, 49205966, 47238975, 40935545, 36953033, 77127916, 75044107, 71836874, 70824486, 68740677, 76797385, 68857495, 66773686, 65761298, 77878061, 75794252, 67854362, 74781864, 66841974, 64758165, 76541144, 72814873, 64874983, 62791174, 61778786, 76906087, 70237714, 66511443, 58571553, 56487744, 55475356, 53508365, 77130526, 75046717, 67106827, 77760600, 74034329, 66094439, 64010630, 75793609, 72067338, 64127448, 62043639, 61031251, 77563370, 76158552, 69490179, 65763908, 57824018, 55740209, 54727821, 52760830, 76463855, 73580858, 72176040, 65507667, 61781396, 53841506, 51757697, 50745309, 48778318, 42474888, 75682609, 77325071, 73598800, 65658910, 76312683, 72586412, 64646522, 62562713, 74345692, 70619421, 62679531, 60595722, 59583334, 76115453, 74710635, 68042262, 64315991, 56376101, 54292292, 53279904, 51312913, 75015938, 72132941, 70728123, 64059750, 60333479, 52393589, 50309780, 49297392, 47330401, 41026971, 74268403, 71385406, 69980588, 63312215, 59585944, 51646054, 49562245, 48549857, 46582866, 40279436, 36296924, 77351551, 73625280, 75267742, 71541471, 63601581, 74255354, 70529083, 62589193, 60505384, 72288363, 68562092, 60622202, 58538393, 57526005, 76941121, 74058124, 72653306, 65984933, 62258662, 54318772, 52234963, 51222575, 49255584, 77470731, 72958609, 70075612, 68670794, 62002421, 58276150, 50336260, 48252451, 47240063, 45273072, 38969642, 76723196, 72211074, 69328077, 67923259, 61254886, 57528615, 49588725, 47504916, 46492528, 44525537, 38222107, 34239595, 75275279, 70763157, 67880160, 66475342, 59806969, 56080698, 48140808, 46056999, 45044611, 43077620, 36774190, 32791678, 32044143, 74987930, 73975542, 71891733, 72008551, 69924742, 68912354, 77447628, 74240395, 73228007, 71144198, 71261016, 69177207, 68164819, 70257883, 77185385, 69245495, 67161686, 75218394, 67278504, 65194695, 64182307, 72641235, 68914964, 60975074, 58891265, 57878877, 55911886, 75999711, 72792478, 71780090, 69696281, 77752989, 69813099, 67729290, 66716902, 76749856, 68809966, 75737468, 67797578, 65713769, 77496748, 73770477, 65830587, 63746778, 62734390, 77861691, 71193318, 67467047, 59527157, 57443348, 56430960, 54463969, 76002321, 68062431, 74989933, 67050043, 64966234, 76749213, 73022942, 65083052, 62999243, 61986855, 77114156, 70445783, 66719512, 58779622, 56695813, 55683425, 53716434, 77419459, 74536462, 73131644, 66463271, 62737000, 54797110, 52713301, 51700913, 49733922, 43430492, 77038579, 76026191, 73942382, 70735149, 77662651, 69722761, 67638952, 75695660, 67755770, 65671961, 64659573, 76776336, 74692527, 66752637, 77406410, 73680139, 65740249, 63656440, 75439419, 71713148, 63773258, 61689449, 60677061, 77209180, 75804362, 69135989, 65409718, 57469828, 55386019, 54373631, 52406640, 76028801, 77671263, 73944992, 66005102, 76658875, 72932604, 64992714, 62908905, 74691884, 70965613, 63025723, 60941914, 59929526, 76461645, 75056827, 68388454, 64662183, 56722293, 54638484, 53626096, 51659105, 75362130, 72479133, 71074315, 64405942, 60679671, 52739781, 50655972, 49643584, 47676593, 41373163, 74580884, 76223346, 72497075, 64557185, 75210958, 71484687, 63544797, 61460988, 73243967, 69517696, 61577806, 59493997, 58481609, 77896725, 75013728, 73608910, 66940537, 63214266, 55274376, 53190567, 52178179, 50211188, 73914213, 71031216, 69626398, 62958025, 59231754, 51291864, 49208055, 48195667, 46228676, 39925246, 77678800, 73166678, 70283681, 68878863, 62210490, 58484219, 50544329, 48460520, 47448132, 45481141, 39177711, 35195199, 76382470, 75370082, 73286273, 70079040, 77006542, 69066652, 66982843, 75039551, 67099661, 65015852, 64003464, 76120227, 77762689, 74036418, 66096528, 76750301, 73024030, 65084140, 63000331, 74783310, 71057039, 63117149, 61033340, 60020952, 76553071, 75148253, 68479880, 64753609, 56813719, 54729910, 53717522, 51750531, 75372692, 77015154, 73288883, 65348993, 76002766, 72276495, 64336605, 62252796, 74035775, 70309504, 62369614, 60285805, 59273417, 75805536, 74400718, 67732345, 64006074, 56066184, 53982375, 52969987, 51002996, 74706021, 71823024, 70418206, 63749833, 60023562, 52083672, 49999863, 48987475, 47020484, 40717054, 77651046, 73924775, 75567237, 71840966, 63901076, 74554849, 70828578, 62888688, 60804879, 72587858, 68861587, 60921697, 58837888, 57825500, 77240616, 74357619, 72952801, 66284428, 62558157, 54618267, 52534458, 51522070, 49555079, 77770226, 73258104, 70375107, 68970289, 62301916, 58575645, 50635755, 48551946, 47539558, 45572567, 39269137, 77022691, 72510569, 69627572, 68222754, 61554381, 57828110, 49888220, 47804411, 46792023, 44825032, 38521602, 34539090, 75593717, 71867446, 73509908, 69783637, 61843747, 72497520, 68771249, 60831359, 58747550, 77198902, 70530529, 66804258, 58864368, 56780559, 55768171, 75183287, 72300290, 70895472, 64227099, 60500828, 52560938, 50477129, 49464741, 47497750, 75712897, 71200775, 68317778, 66912960, 60244587, 56518316, 48578426, 46494617, 45482229, 43515238, 37211808, 74965362, 70453240, 67570243, 66165425, 59497052, 55770781, 47830891, 45747082, 44734694, 42767703, 36464273, 32481761, 73517445, 69005323, 66122326, 64717508, 58049135, 54322864, 46382974, 44299165, 43286777, 41319786, 35016356, 31033844, 30286309, 76467112, 74500121, 73487733, 71403924, 76136581, 68196691, 75124193, 67184303, 65100494, 76883473, 73157202, 65217312, 63133503, 62121115, 77964149, 74237878, 75880340, 72154069, 64214179, 74867952, 71141681, 63201791, 61117982, 72900961, 69174690, 61234800, 59150991, 58138603, 77553719, 74670722, 73265904, 66597531, 62871260, 54931370, 52847561, 51835173, 49868182, 77216614, 73490343, 75132805, 71406534, 63466644, 74120417, 70394146, 62454256, 60370447, 72153426, 68427155, 60487265, 58403456, 57391068, 76806184, 73923187, 72518369, 65849996, 62123725, 54183835, 52100026, 51087638, 49120647, 77335794, 72823672, 69940675, 68535857, 61867484, 58141213, 50201323, 48117514, 47105126, 45138135, 38834705, 75768697, 72042426, 73684888, 69958617, 62018727, 72672500, 68946229, 61006339, 58922530, 77373882, 70705509, 66979238, 59039348, 56955539, 55943151, 75358267, 72475270, 71070452, 64402079, 60675808, 52735918, 50652109, 49639721, 47672730, 75887877, 71375755, 68492758, 67087940, 60419567, 56693296, 48753406, 46669597, 45657209, 43690218, 37386788, 75140342, 70628220, 67745223, 66340405, 59672032, 55945761, 48005871, 45922062, 44909674, 42942683, 36639253, 32656741, 73711368, 69985097, 71627559, 67901288, 59961398, 77283544, 70615171, 66888900, 58949010, 56865201, 76721371, 75316553, 68648180, 64921909, 56982019, 54898210, 53885822, 77813060, 73300938, 70417941, 69013123, 62344750, 58618479, 50678589, 48594780, 47582392, 45615401, 73830548, 69318426, 66435429, 65030611, 58362238, 54635967, 46696077, 44612268, 43599880, 41632889, 35329459, 73083013, 68570891, 65687894, 64283076, 57614703, 53888432, 45948542, 43864733, 42852345, 40885354, 34581924, 30599412, 71635096, 67122974, 64239977, 62835159, 56166786, 52440515, 44500625, 42416816, 41404428, 39437437, 33134007, 29151495, 28403960, 73055259, 69328988, 77639823, 70971450, 67245179, 59305289, 76627435, 69959062, 66232791, 58292901, 56209092, 76065262, 74660444, 67992071, 64265800, 56325910, 54242101, 53229713, 77156951, 72644829, 69761832, 68357014, 61688641, 57962370, 50022480, 47938671, 46926283, 44959292, 73174439, 68662317, 65779320, 64374502, 57706129, 53979858, 46039968, 43956159, 42943771, 40976780, 34673350, 72426904, 67914782, 65031785, 63626967, 56958594, 53232323, 45292433, 43208624, 42196236, 40229245, 33925815, 29943303, 77357381, 70978987, 66466865, 63583868, 62179050, 55510677, 51784406, 43844516, 41760707, 40748319, 38781328, 32477898, 28495386, 27747851, 75300052, 68921658, 64409536, 61526539, 60121721, 53453348, 49727077, 41787187, 39703378, 38690990, 36723999, 30420569, 26438057, 25690522, 24242605]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 78000836 := by decide +kernel
private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<0 ∨ 39159179≤q-156659319-u) || marked (q-156659319-u))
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
private theorem micro0 : WindowCheck.clear marked 0 31506538 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 31506538 33999923 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 33999923 35398297 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 35398297 36514664 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 36514664 37346554 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 37346554 38055059 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 38055059 38582777 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 38582777 39159179 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 0≤d) (ub : d<39159179) : marked d=false := by
  by_cases cut0 : d<31506538
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 0 31506538 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 0≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<31506538)) micro0
  by_cases cut1 : d<33999923
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 31506538 33999923 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 31506538≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<33999923)) micro1
  by_cases cut2 : d<35398297
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 33999923 35398297 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 33999923≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<35398297)) micro2
  by_cases cut3 : d<36514664
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 35398297 36514664 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 35398297≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<36514664)) micro3
  by_cases cut4 : d<37346554
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 36514664 37346554 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 36514664≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<37346554)) micro4
  by_cases cut5 : d<38055059
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 37346554 38055059 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 37346554≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<38055059)) micro5
  by_cases cut6 : d<38582777
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 38055059 38582777 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 38055059≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<38582777)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 38582777 39159179 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 38582777≤d)) (by simpa only [Nat.zero_add] using (ub : d<39159179)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (0 ≤ d ∧ d < 39159179) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,range,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 14762245≤d := RankMinimum.floorD l hl
  have minU : 24242605≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤68520475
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<78000836; change q≤156659319+92763080 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u ∨ q-156659319-u<0 ∨ 39159179≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 0≤d := range.1
  have high : d<39159179 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<0 ∨ 39159179≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := RankAbsence.answer
