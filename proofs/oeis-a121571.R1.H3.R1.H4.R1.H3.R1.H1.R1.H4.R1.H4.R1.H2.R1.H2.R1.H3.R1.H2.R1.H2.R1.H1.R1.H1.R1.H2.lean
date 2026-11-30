import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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

def trim (v cap : ℕ) := if v >>> (cap + 1) = 0 then v else v % (1 <<< (cap + 1))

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
private abbrev cap : ℕ := 91053164
private abbrev rank : ℕ := 5
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([240632958,240656125,240726048,240870921,240905032,240954693,241100864,241270423,242153916,242171067,242181177,242187551,242238807,242302025,242323242,242329173,242536286,242548781,242586232,242611114,242614701,242633174,242830333,242846583,243656529,243714163,243722640,243920035,244036723,244382949,244478863,245019507,245109037,245599301,245613074,246198845,246349011,247712483] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 66810559

private def p0 : Array ℕ := #[0x3e8,0x14ab,0x2f5813c0223,0x50e010d,0x10761d9e1d0c3538524,0x417,0x53a897c,0xcd9,0x64f85bf,0x499,0x0,0x260e35146570ba210fe18242e300d7,0x7978e2e,0xd48,0x28004c388650ad7,0x1161133814481b50247,0xb9c0d8e124c2288256,0xab288c2,0x24e,0x29063d8078900a1,0xaba,0x3cc025080ca,0x98109fb,0x17ae2dcc28483c3,0x81e8a4d,0x0,0x12f924c42de82398242,0x193,0x12fc,0x8458f8a,0xac60ff607380d1002d,0x474c63d8a05,0x8db0e7617542a401e60342,0x47a0802,0x655,0x20dc25143328090,0x57e016a,0x7d78d57,0x87b0406,0x88e,0x95390bb1c44357836282c9,0x7f6,0x6fb8321,0x41683bf8424,0x3128377,0x116c0bc210681b58328,0x0,0x54548af0980,0x11f80bd00a8,0x37d04dd8081,0x1df223ac363813f,0x1471222e42c043507ce,0x2f500a2,0x0,0x7210cd7,0x9990c7913b4240c43e8057,0x24b,0x7b68961,0xdcd,0x6420b1f0f360c581390252,0x9ce,0x532417581b0,0x157a,0x14940de805f]

private def p1 : Array ℕ := #[0x4ea02f1854f,0xa110e9f,0x6c10a0c,0x5cf0656,0x2e8,0xa91928b,0x36504b2860b,0x42883ce,0x78a885e,0xd9b,0x869907e1c3a38204130772,0x93c8844,0x54ac5640764,0x6de0c17,0x15b2184c0bc0013,0xb97160615b428a01b9,0x0,0x36085370002,0x0,0x3b1,0x2b0a4d4446b0009,0x0,0x1c8438141a600a2,0x709093d,0x50b82bd,0x2c241e18113,0x47e88ec8df8,0x1dac2c0030a,0x8e58aa8,0x2e3857209fa0c4417e00a6,0x52cc3b68119,0x3a183c2,0xe521820158010b,0x0,0x4f1c4b283f3,0x3a284b90938,0x13b021c,0x9fb1177,0xef1,0x25b84388845,0x85e86c7,0xa1c0098,0x347c2e00293,0x29aa41705f78285,0xa958622,0x6cd,0xcf7,0x33745de0967,0x52b879886f4,0x35a04d3896c,0x7930dbf,0x34243e8036b,0x4a284c7,0x0,0x8188f2217580df819480b3,0x0,0x526892e8f03,0x0,0x3e68628881d,0x1e5,0x42247388729,0x16462a88266802d,0x8e889c9,0xa8814e5275632a050f88fc]

private def p2 : Array ℕ := #[0x4c707900bcc,0x500c25283e1,0x25ac48f8903,0x3be46af8425,0x10,0xc0e,0x6830b68,0x0,0x4d246a08069,0x2d38525,0x0,0x284a3374624054509380fdc0788045,0xe42,0x711048e,0x4a347e980f8,0x460070500da,0x2d1,0x9bf0f1f1c901b142bf8177,0x2d6412101cd,0xa601337,0x137e,0x111c,0x145f2520252037e850d,0x1e96100013b81f4,0x56803bc,0x93d8f40,0x50c08fe11ba1f7e2be4352839f,0x235,0x13d6,0x6ac,0x4f3073608c20c9813fc135013c,0x157a247c4428336,0x72b,0xa54921e225844345dd8781,0x0,0x1423,0x2b781ae,0x77e0ac107d2061c0af004d,0x7ba09dc136820ac3b30245,0x4b80363,0xa5c8cdd,0x202c373051f0953,0x44d4855843f,0x927,0x328,0x12481ab825982a7,0x8b10ed3,0xa2c0678,0x8b79011,0x2b2a54045a0061a,0x29004da,0x2c8c5000398,0x141e26744940712,0xa940479,0x2ad843805038917,0x55d0a8d811c,0x4e007f90aa0,0x62d0468,0x20,0x1d1,0x4c88528850a,0x1a34314859f,0xc2c,0x0]

private def p3 : Array ℕ := #[0x2f385d10262,0xdc0,0xaac0fb41b9830f84a608b7,0x0,0x4d8c7530afb,0x215a3eec6228683,0x6d0,0x415078c814b,0x0,0x128e24de48f068d092d107a175009e80c5,0x4d3077a8cc9,0x87582d7,0xc41,0x10481c80264817c,0x3d343ef015b,0x40b002b,0x50bc9ba0b30,0x56e89c0109f1dd839ac7148ca0,0xaa8,0x0,0x329c61b88c1,0x15ad149820e816000fa,0xa6690a416d423e02c70275,0x10a81cd01b4,0x259c3b846f88d7c1a4e2ac442d8767,0x14a925ac49f40dd8019,0x40d,0x33c,0x7820e60174c107015a,0x88d0be310800fa410b01bd,0x2ef829d,0x368051583ef,0x13dd,0x5610969,0x5f4,0x248c40c0024,0x4d2498e844e,0x44785a10b38,0x0,0x26604b6c8328e0f1a08243422a812f,0x2a842e68289,0x598,0x73a0ca3,0xb87,0x232e405c5e587ca,0x9220851,0x15c11fbe31a41f00077,0x0,0x78e860e,0x27a031105d40b6d,0x37303bb8501,0xe011a4c2e2c5010972,0x11da,0x6d884e7,0x1412266813100d1,0x83d,0x46602f0,0x0,0x1249,0x0,0x8518a76,0x6658994,0x0,0x855014b]

private def p4 : Array ℕ := #[0x77e8738,0xfbb1a562ad449c036b,0x1e4c2688441001d,0xefc,0x4d944620138,0x7a70685,0xccc17580bd410d007f,0x1adc26201a3015a,0x310c3f602a5,0x0,0x8400f9,0x102a1ffc14b817d02b8,0x0,0x0,0x1af234982da0077,0x14b1,0x156f1dd839185b30479,0x0,0x29601fc82d3831c,0x0,0x6b1897a,0xa90932322c044946f50dae,0x79e09ea,0x23ee45f46d00072,0xc80,0x164c13bc23d0263,0x118415c421b01310114,0xbd,0xfab,0x4b68532862b,0xf581a802c100c4,0x4fe85e40a2d,0x7328d6b,0x1b4c168c136805c,0x693,0x8ec0d1d118c0d9819d01c5,0xe4c,0x7cf0c5e,0x626,0xbde,0x10ce1b2e28b840b8619,0x700035d,0x36a8671,0x0,0x40645130822,0x1ac0217433c0461,0x2c6,0x28323b1c455049f,0xb57,0x8a20c47,0x22c43bc8503,0x1ac8019,0x94a,0x2858312,0x27ec4c30211,0x5fa,0x4b30152,0x1f9232c42248299,0x38c,0xfda17721438225028b,0x12891c22285435d02f4,0xc6a,0x51ec72f0b58,0x0]

private def p5 : Array ℕ := #[0x0,0x732852d,0x35c047e,0x4d0c8d40efe,0xaa208f2,0xf3a17881f5c23f009c,0x5d70614,0x78d00e8,0x9ee1166,0x4a006ce,0x8b68fcb158427f82d3837b,0x7ba8c6e,0x90f045f,0x2b0a519088608cb,0x3b4873d,0x9278fb5,0x3f1c570815e,0x31b047b071d,0x7aa07a4,0x569875300e1,0xd8b184c2f444ad8042,0xbc8,0x34e019a,0x28383b9451c0794,0x21e0438421700b8,0x55fc0d080c0,0x1529,0x19fe284c46a835c,0x0,0x55406788270,0x24d21f6420e0342,0x4e488148262,0x241433444ac0715,0x39186ac09e2,0x34a84a9,0x47688c28f0f,0xa1b,0x42944608448,0xa4c93dd,0x8a90e1809e80f5008d00c5,0x674,0x56149b90817,0x26523a24488031d,0x0,0x6fe8b06,0x1b1a335c50b88f6,0x9808269,0x7020cc9,0x4fe8522041d,0x0,0x241,0x481c7e78106,0xe75,0x7628463,0x2aa04c40436,0x8df,0x25f045242cc831a,0x9a188d1,0x991830c,0x50fc85d0260,0x29c049a853c85db,0x20743e90283,0x178c2a0033c01ff,0x1029]

private def p6 : Array ℕ := #[0x7e581cb,0x273c3fa859d,0x14ac1ae80e2819f,0xaac93691f582ea00f900d4,0x144c15da240437a85a4,0x359045e83f7,0x9b5,0x8a0,0x38c,0x1d4,0x14a1,0xa5410d4218c356c31e81c6,0x6c30837,0x616031b,0x0,0x1138014,0x1f0630342d004f8,0x8050c58,0x55548070ea911281e98344051d,0x10a11d6a12fc11000c3,0x98c0e71,0x3da450b8469,0x259a395042e809c,0x940,0xe28,0x0,0x2a144c3c8818a1b,0x7238895,0x1085,0xa890117,0xa09904116361f6c2e40043,0x63789db,0x0,0x39207148ad1,0x97a,0x402,0x1f9628744a3014c,0xb24,0x2588456c71a8663,0x73e008a,0xab206cc,0x36383010346,0x290a4fec07700c7,0x1ae231801a48084,0x4ff07d280d8,0x86790a31e5c32e02fb85c8,0x0,0x12cd1b7018502bc8203,0x0,0x13a70ade0f000a5000f,0x29be20c020e80bb,0x0,0x64c,0x1738143,0x28603c84520063e,0x11ca,0x226640bc5cc0018,0x13681948264,0x9928c21,0x1559289c2e7c52c065c,0x14e224d814b00dc8073,0xc33,0x13ed26d8158813281ab,0x49d083d8fa9]

private def p7 : Array ℕ := #[0x164610880d600b3,0x6f209d1,0x1eac34ec5a287c1,0x1dd80da0052,0x44d86a4,0x7fa0d5c,0x73a8b61,0x934914c,0x0,0x41a86418415,0x22a641c840d86be,0x15c0189c29180b6,0x2aa04a8492591e7,0xb16,0x5fe064e,0xa28054f,0x92011bc0c58127,0x2e6c58d094f,0x53f8768,0x363c62c08e2,0x13101c1c25583a482d8,0x50a43c5044a,0x4fc,0x5d48049,0x5348a530250,0x1b9e33101b48120,0x50b8683,0x0,0x412,0xa3511b01c94317860109f3,0x1470069,0x522073f,0x229e3c0c7398bfd,0x16e00f0,0x26864ac87108944,0x78505d2,0x34f85e18b9d124e148c047800e,0x114c,0x283,0x0,0x10ab,0x56907e58c370cd00fd8123808c,0xa3f009d,0x271815d8265,0x15ab27fc48487d381b8,0x2b1a4ff861c8bc4,0xe39,0x509c8d88d83,0x60c033e,0x0,0x3c8877b0b86,0xac0117722a23b6c55e0789,0x10860b80119c22181c4,0x2b043d300f2,0xcea,0x27604c0,0x138a222830703fd8640,0x0,0x8c30d01,0x244e2ad42cf80cb,0x1178,0x27da25e84b90879,0x0,0x473058a86c9]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0)))

private def marked (d : ℕ) : Bool :=
  let x := d-39159179
  inBucket (x/512+1) 9 (packed (x%512))

private def upperSums : List ℕ := [76278363, 75265975, 75530828, 74518440, 75599116, 73515307, 73632125, 71548316, 70535928, 75268585, 67328695, 65244886, 64232498, 62265507, 76188025, 74221034, 73208646, 75440490, 75557308, 73473499, 72461111, 74554175, 73541787, 71457978, 71574796, 69490987, 68478599, 73211256, 65271366, 63187557, 62175169, 60208178, 76076382, 73992573, 74109391, 72025582, 71013194, 73106258, 72093870, 70010061, 70126879, 68043070, 67030682, 75489610, 71763339, 63823449, 61739640, 60727252, 58760261, 72358723, 71346335, 69262526, 69379344, 67295535, 66283147, 74742075, 71015804, 63075914, 60992105, 59979717, 58012726, 70759563, 67033292, 59093402, 57009593, 55997205, 54030214, 47726784, 75531916, 75648734, 73564925, 72552537, 74784381, 74901199, 72817390, 71805002, 73898066, 72885678, 70801869, 70918687, 68834878, 67822490, 76281418, 72555147, 64615257, 62531448, 61519060, 59552069, 75420273, 73336464, 73453282, 71369473, 70357085, 72450149, 71437761, 69353952, 69470770, 67386961, 66374573, 74833501, 71107230, 63167340, 61083531, 60071143, 58104152, 71702614, 70690226, 68606417, 68723235, 66639426, 65627038, 74085966, 70359695, 62419805, 60335996, 59323608, 57356617, 70103454, 66377183, 58437293, 56353484, 55341096, 53374105, 47070675, 74375332, 73362944, 71279135, 71395953, 69312144, 68299756, 70392820, 69380432, 67296623, 75353331, 67413441, 65329632, 64317244, 72776172, 69049901, 61110011, 59026202, 58013814, 56046823, 69645285, 68632897, 66549088, 74605796, 66665906, 64582097, 63569709, 72028637, 68302366, 60362476, 58278667, 57266279, 55299288, 76119316, 74714498, 68046125, 64319854, 56379964, 54296155, 53283767, 51316776, 45013346, 76137258, 68197368, 75124870, 67184980, 65101171, 73157879, 65217989, 63134180, 62121792, 70580720, 66854449, 58914559, 56830750, 55818362, 53851371, 74671399, 73266581, 66598208, 62871937, 54932047, 52848238, 51835850, 49868859, 43565429, 73923864, 72519046, 65850673, 62124402, 54184512, 52100703, 51088315, 49121324, 42817894, 38835382, 75733376, 73649567, 73766385, 71682576, 70670188, 75998229, 74985841, 72902032, 73018850, 70935041, 69922653, 72015717, 71003329, 68919520, 69036338, 66952529, 65940141, 74399069, 70672798, 62732908, 60649099, 59636711, 57669720, 74550312, 73537924, 71454115, 71570933, 69487124, 68474736, 70567800, 69555412, 67471603, 75528311, 67588421, 65504612, 64492224, 72951152, 69224881, 61284991, 59201182, 58188794, 56221803, 69820265, 68807877, 66724068, 74780776, 66840886, 64757077, 63744689, 72203617, 68477346, 60537456, 58453647, 57441259, 55474268, 74889478, 68221105, 64494834, 56554944, 54471135, 53458747, 51491756, 45188326, 75700216, 72492983, 71480595, 69396786, 69513604, 67429795, 66417407, 68510471, 75437973, 67498083, 65414274, 73470982, 65531092, 63447283, 62434895, 70893823, 67167552, 59227662, 57143853, 56131465, 54164474, 75702826, 67762936, 74690438, 66750548, 64666739, 72723447, 64783557, 62699748, 61687360, 70146288, 66420017, 58480127, 56396318, 55383930, 53416939, 74236967, 72832149, 66163776, 62437505, 54497615, 52413806, 51401418, 49434427, 43130997, 74254909, 66315019, 73242521, 65302631, 63218822, 75001801, 71275530, 63335640, 61251831, 60239443, 75366744, 68698371, 64972100, 57032210, 54948401, 53936013, 51969022, 75672047, 72789050, 71384232, 64715859, 60989588, 53049698, 50965889, 49953501, 47986510, 41683080, 74924512, 72041515, 70636697, 63968324, 60242053, 52302163, 50218354, 49205966, 47238975, 40935545, 36953033, 75044107, 71836874, 70824486, 68740677, 68857495, 66773686, 65761298, 75794252, 67854362, 74781864, 66841974, 64758165, 72814873, 64874983, 62791174, 61778786, 70237714, 66511443, 58571553, 56487744, 55475356, 53508365, 75046717, 67106827, 74034329, 66094439, 64010630, 75793609, 72067338, 64127448, 62043639, 61031251, 76158552, 69490179, 65763908, 57824018, 55740209, 54727821, 52760830, 73580858, 72176040, 65507667, 61781396, 53841506, 51757697, 50745309, 48778318, 42474888, 75682609, 73598800, 65658910, 72586412, 64646522, 62562713, 74345692, 70619421, 62679531, 60595722, 59583334, 76115453, 74710635, 68042262, 64315991, 56376101, 54292292, 53279904, 51312913, 75015938, 72132941, 70728123, 64059750, 60333479, 52393589, 50309780, 49297392, 47330401, 41026971, 74268403, 71385406, 69980588, 63312215, 59585944, 51646054, 49562245, 48549857, 46582866, 40279436, 36296924, 73625280, 75267742, 71541471, 63601581, 74255354, 70529083, 62589193, 60505384, 72288363, 68562092, 60622202, 58538393, 57526005, 74058124, 72653306, 65984933, 62258662, 54318772, 52234963, 51222575, 49255584, 72958609, 70075612, 68670794, 62002421, 58276150, 50336260, 48252451, 47240063, 45273072, 38969642, 72211074, 69328077, 67923259, 61254886, 57528615, 49588725, 47504916, 46492528, 44525537, 38222107, 34239595, 75275279, 70763157, 67880160, 66475342, 59806969, 56080698, 48140808, 46056999, 45044611, 43077620, 36774190, 32791678, 32044143, 74987930, 73975542, 71891733, 72008551, 69924742, 68912354, 74240395, 73228007, 71144198, 71261016, 69177207, 68164819, 70257883, 69245495, 67161686, 75218394, 67278504, 65194695, 64182307, 72641235, 68914964, 60975074, 58891265, 57878877, 55911886, 75999711, 72792478, 71780090, 69696281, 69813099, 67729290, 66716902, 68809966, 75737468, 67797578, 65713769, 73770477, 65830587, 63746778, 62734390, 71193318, 67467047, 59527157, 57443348, 56430960, 54463969, 76002321, 68062431, 74989933, 67050043, 64966234, 73022942, 65083052, 62999243, 61986855, 70445783, 66719512, 58779622, 56695813, 55683425, 53716434, 74536462, 73131644, 66463271, 62737000, 54797110, 52713301, 51700913, 49733922, 43430492, 76026191, 73942382, 70735149, 69722761, 67638952, 75695660, 67755770, 65671961, 64659573, 74692527, 66752637, 73680139, 65740249, 63656440, 75439419, 71713148, 63773258, 61689449, 60677061, 75804362, 69135989, 65409718, 57469828, 55386019, 54373631, 52406640, 76028801, 73944992, 66005102, 72932604, 64992714, 62908905, 74691884, 70965613, 63025723, 60941914, 59929526, 75056827, 68388454, 64662183, 56722293, 54638484, 53626096, 51659105, 75362130, 72479133, 71074315, 64405942, 60679671, 52739781, 50655972, 49643584, 47676593, 41373163, 74580884, 76223346, 72497075, 64557185, 75210958, 71484687, 63544797, 61460988, 73243967, 69517696, 61577806, 59493997, 58481609, 75013728, 73608910, 66940537, 63214266, 55274376, 53190567, 52178179, 50211188, 73914213, 71031216, 69626398, 62958025, 59231754, 51291864, 49208055, 48195667, 46228676, 39925246, 73166678, 70283681, 68878863, 62210490, 58484219, 50544329, 48460520, 47448132, 45481141, 39177711, 35195199, 75370082, 73286273, 70079040, 69066652, 66982843, 75039551, 67099661, 65015852, 64003464, 76120227, 74036418, 66096528, 73024030, 65084140, 63000331, 74783310, 71057039, 63117149, 61033340, 60020952, 75148253, 68479880, 64753609, 56813719, 54729910, 53717522, 51750531, 75372692, 73288883, 65348993, 76002766, 72276495, 64336605, 62252796, 74035775, 70309504, 62369614, 60285805, 59273417, 75805536, 74400718, 67732345, 64006074, 56066184, 53982375, 52969987, 51002996, 74706021, 71823024, 70418206, 63749833, 60023562, 52083672, 49999863, 48987475, 47020484, 40717054, 73924775, 75567237, 71840966, 63901076, 74554849, 70828578, 62888688, 60804879, 72587858, 68861587, 60921697, 58837888, 57825500, 74357619, 72952801, 66284428, 62558157, 54618267, 52534458, 51522070, 49555079, 73258104, 70375107, 68970289, 62301916, 58575645, 50635755, 48551946, 47539558, 45572567, 39269137, 72510569, 69627572, 68222754, 61554381, 57828110, 49888220, 47804411, 46792023, 44825032, 38521602, 34539090, 75593717, 71867446, 73509908, 69783637, 61843747, 72497520, 68771249, 60831359, 58747550, 70530529, 66804258, 58864368, 56780559, 55768171, 75183287, 72300290, 70895472, 64227099, 60500828, 52560938, 50477129, 49464741, 47497750, 75712897, 71200775, 68317778, 66912960, 60244587, 56518316, 48578426, 46494617, 45482229, 43515238, 37211808, 74965362, 70453240, 67570243, 66165425, 59497052, 55770781, 47830891, 45747082, 44734694, 42767703, 36464273, 32481761, 73517445, 69005323, 66122326, 64717508, 58049135, 54322864, 46382974, 44299165, 43286777, 41319786, 35016356, 31033844, 30286309, 74500121, 73487733, 71403924, 76136581, 68196691, 75124193, 67184303, 65100494, 73157202, 65217312, 63133503, 62121115, 74237878, 75880340, 72154069, 64214179, 74867952, 71141681, 63201791, 61117982, 72900961, 69174690, 61234800, 59150991, 58138603, 74670722, 73265904, 66597531, 62871260, 54931370, 52847561, 51835173, 49868182, 73490343, 75132805, 71406534, 63466644, 74120417, 70394146, 62454256, 60370447, 72153426, 68427155, 60487265, 58403456, 57391068, 73923187, 72518369, 65849996, 62123725, 54183835, 52100026, 51087638, 49120647, 72823672, 69940675, 68535857, 61867484, 58141213, 50201323, 48117514, 47105126, 45138135, 38834705, 75768697, 72042426, 73684888, 69958617, 62018727, 72672500, 68946229, 61006339, 58922530, 70705509, 66979238, 59039348, 56955539, 55943151, 75358267, 72475270, 71070452, 64402079, 60675808, 52735918, 50652109, 49639721, 47672730, 75887877, 71375755, 68492758, 67087940, 60419567, 56693296, 48753406, 46669597, 45657209, 43690218, 37386788, 75140342, 70628220, 67745223, 66340405, 59672032, 55945761, 48005871, 45922062, 44909674, 42942683, 36639253, 32656741, 73711368, 69985097, 71627559, 67901288, 59961398, 70615171, 66888900, 58949010, 56865201, 75316553, 68648180, 64921909, 56982019, 54898210, 53885822, 73300938, 70417941, 69013123, 62344750, 58618479, 50678589, 48594780, 47582392, 45615401, 73830548, 69318426, 66435429, 65030611, 58362238, 54635967, 46696077, 44612268, 43599880, 41632889, 35329459, 73083013, 68570891, 65687894, 64283076, 57614703, 53888432, 45948542, 43864733, 42852345, 40885354, 34581924, 30599412, 71635096, 67122974, 64239977, 62835159, 56166786, 52440515, 44500625, 42416816, 41404428, 39437437, 33134007, 29151495, 28403960, 73055259, 69328988, 70971450, 67245179, 59305289, 69959062, 66232791, 58292901, 56209092, 76065262, 74660444, 67992071, 64265800, 56325910, 54242101, 53229713, 72644829, 69761832, 68357014, 61688641, 57962370, 50022480, 47938671, 46926283, 44959292, 73174439, 68662317, 65779320, 64374502, 57706129, 53979858, 46039968, 43956159, 42943771, 40976780, 34673350, 72426904, 67914782, 65031785, 63626967, 56958594, 53232323, 45292433, 43208624, 42196236, 40229245, 33925815, 29943303, 70978987, 66466865, 63583868, 62179050, 55510677, 51784406, 43844516, 41760707, 40748319, 38781328, 32477898, 28495386, 27747851, 75300052, 68921658, 64409536, 61526539, 60121721, 53453348, 49727077, 41787187, 39703378, 38690990, 36723999, 30420569, 26438057, 25690522, 24242605]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 76290920 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<39159179 ∨ 42011002≤q-156659319-u) || marked (q-156659319-u))

private def pts0 : List ℕ := [240632958, 240656125, 240726048]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [240870921, 240905032, 240954693]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [241100864, 241270423, 242153916]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [242171067, 242181177, 242187551]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [242238807, 242302025, 242323242]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [242329173, 242536286, 242548781]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [242586232, 242611114, 242614701]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [242633174, 242830333, 242846583]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [243656529, 243714163, 243722640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [243920035, 244036723, 244382949]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [244478863, 245019507, 245109037]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [245599301, 245613074, 246198845]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [246349011, 247712483]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private theorem none : P.all clearQ=true := by

  change (pts0 ++ pts1 ++ pts2 ++ pts3 ++ pts4 ++ pts5 ++ pts6 ++ pts7 ++ pts8 ++ pts9 ++ pts10 ++ pts11 ++ pts12).all clearQ = true

  simp only [List.all_append,clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,clear11,clear12,Bool.true_and]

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
private theorem micro0 : WindowCheck.clear marked 39159179 39628767 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 39628767 40020926 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 40020926 40373306 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 40373306 40719394 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 40719394 41041134 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 41041134 41370210 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 41370210 41698629 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 41698629 42011002 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 39159179≤d) (ub : d<42011002) : marked d=false := by
  by_cases cut0 : d<39628767
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 39159179 39628767 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 39159179≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<39628767)) micro0
  by_cases cut1 : d<40020926
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 39628767 40020926 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 39628767≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<40020926)) micro1
  by_cases cut2 : d<40373306
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 40020926 40373306 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 40020926≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<40373306)) micro2
  by_cases cut3 : d<40719394
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 40373306 40719394 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 40373306≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<40719394)) micro3
  by_cases cut4 : d<41041134
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 40719394 41041134 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 40719394≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<41041134)) micro4
  by_cases cut5 : d<41370210
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 41041134 41370210 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 41041134≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<41370210)) micro5
  by_cases cut6 : d<41698629
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 41370210 41698629 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 41370210≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<41698629)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 41698629 42011002 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 41698629≤d)) (by simpa only [Nat.zero_add] using (ub : d<42011002)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (39159179 ≤ d ∧ d < 42011002) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,range,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 14762245≤d := RankMinimum.floorD l hl
  have minU : 24242605≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤66810559
    change q≤156659319+91053164 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<76290920; change q≤156659319+91053164 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u ∨ q-156659319-u<39159179 ∨ 42011002≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 39159179≤d := range.1
  have high : d<42011002 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<39159179 ∨ 42011002≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := RankAbsence.answer
