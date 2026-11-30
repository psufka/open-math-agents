import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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

private def cheapD : Finset ℕ := (List.range' 47 4).toFinset
private def cheapU : Finset ℕ := (List.range' 51 4).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 4) :
    9682797 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 4257627 4 9682797 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 26).sublistsLen 4) :
    16250049 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 26) List.nodup_range' costUp 5935227 4 16250049 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum
namespace RankAbsence
open Sparse148Arithmetic
private abbrev cap : ℕ := 91053164
private abbrev rank : ℕ := 4
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([240632958,240656125,240726048,240870921,240905032,240954693,241100864,241270423,242153916,242171067,242181177,242187551,242238807,242302025,242323242,242329173,242536286,242548781,242586232,242611114,242614701,242633174,242830333,242846583,243656529,243714163,243722640,243920035,244036723,244382949,244478863,245019507,245109037,245599301,245613074,246198845,246349011,247712483] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 74803115

private def p0 : Array ℕ := #[0x3e1a598054109f3,0x58749630954,0x1587297e4c50322026f,0x13321a702eb438e8697,0x4e3,0x36e26644a5f9395264445085c88aa1,0x194e,0x1f733df05914a2a135e,0x3f20512,0x657cbab8c0f,0x2ca64f145e682b6,0x32864ed84b68287,0x1f77247030b85b30a52,0x7d30421826b,0x3cce7858bf401a6,0x2bd4556c1ec007b,0x6a50bd5051f,0x79f0ed7998b23583a5c58587f6,0x4c40700827d,0xa85104b1b0a31744d508f5,0x1efd3d1479e4ce68c1a,0x15d7,0x7ef0ea31b0c,0xf8f,0x194830365ddc8b7113c1f1c34cc55e009e,0xe7f1b1a1e96350c6488120,0x5e08a6a8e3413d4256c2610081,0xfa09da03ada5e589c490f5,0x3d70453020c,0x2e1a3b406870af8,0x491c7a0089f,0x1574210e257c41a87f3,0x36cc67b4b25954926bc46cc51b0934,0x1f87282637943ff01ae,0xc7697c5,0x1b312f0447046d38192,0x4eb07148108,0x2bd04410518090d,0x921,0x1cd639486bd8d06196228ec51546f103b5,0xd5998ab313a50486440155,0x1cb827a0003,0x874058c,0x1ae81ce43698330,0x5f44b6d0f940dcc14081a00045,0xed78431,0x60149ce936a263233f03cf06f2,0x3d20746cdfd970f,0x52608f300f5,0xf4d0afc,0x3a52376c55c85dc,0x33225a6c978129812b60e640f18033,0x355e5660ac20ef7,0xa448595,0x142f,0xa2b0aae,0x3a3,0x1bfc,0x950848b,0xfa11ba12d543aa05d68285,0x5e1cb4e90e6,0x1ed23d026e1c7f686d4,0x1a1b,0xea70b30]

private def p1 : Array ℕ := #[0x2f385990af7135e,0xeac9d012c4245107010916,0x1e0036c46c58cb0162a291a3c046a58a15,0x1c27,0x18ef292e398447107c0,0x92403d8,0x4768895,0x10ac1e1613d024b8273,0x8880d4,0x1917,0x7b10a3f83e4,0x389c6d9099d0da4,0x48f09048dc2,0x9f511f9,0xf4f1b64162414481aa,0x52c06e3,0x7a28cb5147e27f04b246ee85ea,0x16bf24b02aa82018359,0x7430e758095,0x994109c13f6256c2dd0184,0x3b601d040500048,0x2cd852549fe920b0a9413f81a40012,0x19f02448376c30781c8,0x18512f343bb061e0a91,0x0,0x920106,0x1ea2333a6430c379657153e25c024200c1,0x1d71,0x7cd06ed,0x1a06323453046f886aa,0x58f4ae0124b1a6624dc2a603a1,0x1ba03546592caf00cf0194228d83da83bf,0x0,0x2a603af,0x1dd33a6e558c8910055,0x67685d801d1,0x3ae669c0b5000a7,0x3b184ba01220053,0xd2a16c12bf24ecc7ac0925,0xfc69814,0xcad956020080f681628252,0x3cc86744b0394d81fd83d981ec0397,0x3a8c1c20239,0xf351255,0x789ccc41212,0x39185ec4a4f8f091bfc28601578257,0x6024b52131d,0x6f78cf518b22cce3f243558597,0x3c5c52d03ee,0x4cb461d0bbd,0xe869c23329c55d88500d390bc016202458033,0x3994542c4e201e7,0xf281be333825f406d60bbb,0x14b41c922d8038f807e,0x102f,0xfaa1a42339e3d087168dfa1b74327445084a5,0x77f885e,0x360251007760555,0xfe382d4,0x26c03d60300809e,0x1f9c21303eb0563,0x4a0,0x1ca2365c5a1c9098852,0x2b84203c1b80063]

private def p2 : Array ℕ := #[0x35f65e889449101,0x57845278191,0x54b075785c6,0x66e05738479,0x92a,0xdcb930a24401bd43058336,0x1962300a4b1c80686b2,0x47801d481b8,0x7a988ea8446,0xd568e3c,0xf64181b2fd25e44aa88c06127822483d4042a07ee0f401db83a6,0x1b36292a4fc099f0c88,0x2748273,0xc94030e,0xc2f828d,0x56c8701,0x0,0x342e321028b029a,0x593c7d7063f,0x761cdc804e3,0x3b1075108b9804c,0x34762cf05948488,0x7520b538fb5,0x3a7a50587e78f2a,0x1a49,0x3d546d34d919a1829484fe89880f5f1e703c386fb8a62,0x31925fc08a78f9b,0x6ed81ed,0x35165da0ba08e76,0xfd48de61b1c083c10181d1,0x1e7e2c8249a487e09ed,0x1bfa,0xea69a172fd85d087010d4e,0x3b786a648d38e5c,0x675,0x6fc885f8a9e,0xb7916a4,0x1b1d328a51f052308e10b5615681240057,0x7378d9b9496270846347a88e3c,0x268238803b803c7,0x3e46556834c8256,0xd81808f,0x322437a45098527,0x108d,0x18f624aa454455089f70a6a142c2000356,0x38c83b183a60145,0x6cc8697,0x18b61aca2c8c2398129,0xdd019c4,0x23ba219837c81c5,0x709c8fb9183,0x6b549a503ff,0x5244a2490961e961e902f78103,0x73d4d5c9654,0x368847bc79788fc,0x0,0x1e8416701968043,0x32a24ac0549854e,0x365041d,0x6c38a900b57,0xd170cad,0x396a6404a289260,0x36386334b4585f0,0x67d874e]

private def p3 : Array ℕ := #[0x28be498449b072d,0x1d5f35225af8882897f,0xf591c81302235cc337857b,0x6ff8aae88a1,0x72a8d2389e8,0x1d5728c8183c2b28079,0x10d2,0xe8c924e220829184d00548,0x216c285410c003c,0x1e4734de48c87a6852c,0x679c1ea02dd,0x3594565093f,0x19ad28ae3ae0456841a,0x16a028283e146020312,0x1fc830c64d446cd0cb0,0x3d545aac94a8d57,0xa7392f62564293842e86d5,0x75148f4829e,0x6e98ce897102cc84cc052780bc,0x445867f0a5c,0x1eb633b8423838100a6,0x15e324fc21f833481f9,0xea69054,0x1a41332a3600380062c,0x2bc,0x0,0xc6694a71bd42e384ce884b0e281c041500060,0x68807c108e1,0x176c1ab42284417818e,0x7ae4c0c03cf,0x36c,0x786888d8904,0xea89ba3,0x3ebe7a60ae28c2417a426c01cb82ad,0x1c7e2bba22481aa009a,0x1ea33c966fd87a60a60,0x7798d551342,0x7648dde151b23463434496804c,0x46505798401,0x6d90a598a1f,0xec98150,0x7a44a8294a7269449f07320735,0x40f8476037d,0x1409,0xf32,0x7e58aa513f5212e2eac55203e7,0x4d589651151,0x1d16,0xe9a1b662e745a2470a8200,0x1208,0x1d973a486ad0ae40718,0x3d5425581378098,0xf2b1d0b2ab852544a381cf,0x3bf64b2c8f30f691bbe2f68464039d,0x12ac222c2ec8028,0x3b8e633465c0492,0x9c78f9c16301fd43bd05a0,0x515007800a2,0x71d801c,0xf2f00c4,0x3eba456c6ed0c6f154829f443c8461,0x1cb9,0xd420a06,0x582c63f89bb]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0))

private def marked (d : ℕ) : Bool :=
  let x := d-44498634
  inBucket (x/256+1) 14 (packed (x%256))

private def upperSums : List ℕ := [80538740, 79652425, 78640037, 76556228, 81288885, 73348995, 80276497, 72336607, 70252798, 78309506, 70369616, 68285807, 67273419, 80871881, 78904890, 77892502, 75808693, 80541350, 72601460, 79528962, 71589072, 69505263, 81288242, 77561971, 69622081, 67538272, 66525884, 78642647, 80285109, 76558838, 68618948, 79272721, 75546450, 67606560, 65522751, 77305730, 73579459, 65639569, 63555760, 62543372, 79075491, 77670673, 71002300, 67276029, 59336139, 57252330, 56239942, 54272951, 79423964, 77456973, 76444585, 74360776, 81177242, 79093433, 71153543, 78081045, 70141155, 68057346, 79840325, 76114054, 68174164, 66090355, 65077967, 80921001, 77194730, 78837192, 75110921, 67171031, 77824804, 74098533, 66158643, 64074834, 75857813, 72131542, 64191652, 62107843, 61095455, 80510571, 77627574, 76222756, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 80173466, 76447195, 78089657, 74363386, 66423496, 77077269, 73350998, 65411108, 63327299, 75110278, 71384007, 63444117, 61360308, 60347920, 79763036, 76880039, 75475221, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 80292646, 75780524, 72897527, 71492709, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 77366635, 75399644, 74387256, 72303447, 79119913, 80762375, 77036104, 69096214, 79749987, 76023716, 68083826, 66000017, 77782996, 74056725, 66116835, 64033026, 63020638, 78863672, 75137401, 76779863, 73053592, 65113702, 75767475, 72041204, 64101314, 62017505, 80468857, 73800484, 70074213, 62134323, 60050514, 59038126, 78453242, 75570245, 74165427, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 78116137, 74389866, 76032328, 72306057, 64366167, 75019940, 71293669, 63353779, 61269970, 81126140, 79721322, 73052949, 69326678, 61386788, 59302979, 58290591, 77705707, 74822710, 73417892, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 78235317, 73723195, 70840198, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 76668220, 72941949, 81252784, 74584411, 70858140, 62918250, 80240396, 73572023, 69845752, 61905862, 59822053, 79678223, 78273405, 71605032, 67878761, 59938871, 57855062, 56842674, 80769912, 76257790, 73374793, 71969975, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 76787400, 72275278, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 76039865, 71527743, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 76710526, 74743535, 73731147, 71647338, 78463804, 80106266, 76379995, 68440105, 79093878, 75367607, 67427717, 65343908, 77126887, 73400616, 65460726, 63376917, 62364529, 78207563, 74481292, 76123754, 72397483, 64457593, 75111366, 71385095, 63445205, 61361396, 81217566, 79812748, 73144375, 69418104, 61478214, 59394405, 58382017, 77797133, 74914136, 73509318, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 77460028, 73733757, 75376219, 71649948, 63710058, 81032204, 74363831, 70637560, 62697670, 60613861, 80470031, 79065213, 72396840, 68670569, 60730679, 58646870, 57634482, 77049598, 74166601, 72761783, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 77579208, 73067086, 70184089, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 76012111, 72285840, 80596675, 73928302, 70202031, 62262141, 80989105, 79584287, 72915914, 69189643, 61249753, 59165944, 79022114, 77617296, 70948923, 67222652, 59282762, 57198953, 56186565, 80113803, 75601681, 72718684, 71313866, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 76131291, 71619169, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 75383756, 70871634, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 80623155, 73954782, 70228511, 79944164, 78539346, 71870973, 68144702, 60204812, 78931776, 77526958, 70858585, 67132314, 59192424, 57108615, 79847782, 76964785, 75559967, 68891594, 65165323, 57225433, 55141624, 54129236, 78056474, 73544352, 70661355, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 80452356, 74073962, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 79704821, 73326427, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 78256904, 71878510, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 74828177, 80801076, 72861186, 79788688, 71848798, 69764989, 80307726, 76581455, 78223917, 74497646, 66557756, 77211529, 73485258, 65545368, 63461559, 75244538, 71518267, 63578377, 61494568, 60482180, 76325214, 72598943, 80909778, 74241405, 70515134, 62575244, 81302208, 79897390, 73229017, 69502746, 61562856, 59479047, 79335217, 77930399, 71262026, 67535755, 59595865, 57512056, 56499668, 80426906, 75914784, 73031787, 71626969, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 75577679, 71851408, 80162243, 73493870, 69767599, 61827709, 80554673, 79149855, 72481482, 68755211, 60815321, 58731512, 78587682, 77182864, 70514491, 66788220, 58848330, 56764521, 55752133, 79679371, 75167249, 72284252, 70879434, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 75696859, 71184737, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 80798135, 74129762, 70403491, 80119144, 78714326, 72045953, 68319682, 60379792, 79106756, 77701938, 71033565, 67307294, 59367404, 57283595, 80022762, 77139765, 75734947, 69066574, 65340303, 57400413, 55316604, 54304216, 78231454, 73719332, 70836335, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 80627336, 74248942, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 79879801, 73501407, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 80012323, 80145624, 78740806, 72072433, 68346162, 80944812, 78061815, 76656997, 69988624, 66262353, 58322463, 79932424, 77049427, 75644609, 68976236, 65249965, 57310075, 55226266, 77965433, 75082436, 73677618, 67009245, 63282974, 55343084, 53259275, 52246887, 76174125, 71662003, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 78570007, 72191613, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 77822472, 71444078, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 76374555, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 79356214, 79489515, 78084697, 71416324, 67690053, 80288703, 77405706, 76000888, 69332515, 65606244, 57666354, 79276315, 76393318, 74988500, 68320127, 64593856, 56653966, 54570157, 77309324, 74426327, 73021509, 66353136, 62626865, 54686975, 52603166, 51590778, 75518016, 71005894, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 77913898, 71535504, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 77166363, 70787969, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 80784079, 75718446, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 78726750, 73661117, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 81010233, 73070343, 81127051, 79043242, 71103352, 78030854, 70090964, 68007155, 78549892, 74823621, 76466083, 72739812, 64799922, 75453695, 71727424, 63787534, 61703725, 80155077, 73486704, 69760433, 61820543, 59736734, 58724346, 81235753, 74567380, 70841109, 80556762, 79151944, 72483571, 68757300, 60817410, 79544374, 78139556, 71471183, 67744912, 59805022, 57721213, 80460380, 77577383, 76172565, 69504192, 65777921, 57838031, 55754222, 54741834, 78669072, 74156950, 71273953, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 80488218, 73819845, 70093574, 79809227, 78404409, 71736036, 68009765, 60069875, 78796839, 77392021, 70723648, 66997377, 59057487, 56973678, 79712845, 76829848, 75425030, 68756657, 65030386, 57090496, 55006687, 53994299, 77921537, 73409415, 70526418, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 80317419, 73939025, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 80311818, 80445119, 79040301, 72371928, 68645657, 81244307, 78361310, 76956492, 70288119, 66561848, 58621958, 80231919, 77348922, 75944104, 69275731, 65549460, 57609570, 55525761, 78264928, 75381931, 73977113, 67308740, 63582469, 55642579, 53558770, 52546382, 76473620, 71961498, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 78869502, 72491108, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 78121967, 71743573, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 78254489, 81270787, 78387790, 76982972, 70314599, 66588328, 79186978, 76303981, 74899163, 68230790, 64504519, 56564629, 78174590, 75291593, 73886775, 67218402, 63492131, 55552241, 53468432, 80719721, 76207599, 73324602, 71919784, 65251411, 61525140, 53585250, 51501441, 50489053, 80794685, 74416291, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 76812173, 70433779, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 81130271, 76064638, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 79682354, 74616721, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 77598380, 80614678, 77731681, 76326863, 69658490, 65932219, 78530869, 75647872, 74243054, 67574681, 63848410, 55908520, 77518481, 74635484, 73230666, 66562293, 62836022, 54896132, 52812323, 80063612, 75551490, 72668493, 71263675, 64595302, 60869031, 52929141, 50845332, 49832944, 80138576, 73760182, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 81221697, 76156064, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 80474162, 75408529, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 79026245, 73960612, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 76968916, 71903283, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 75716031, 78732329, 75849332, 74444514, 67776141, 64049870, 81160642, 76648520, 73765523, 72360705, 65692332, 61966061, 54026171, 80148254, 75636132, 72753135, 71348317, 64679944, 60953673, 53013783, 50929974, 78181263, 73669141, 70786144, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 78256227, 71877833, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 79339348, 74273715, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 78591813, 73526180, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 77143896, 72078263, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 80402643, 75086567, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 79746534, 74430458, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 81370368 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<44498634 ∨ 46585237≤q-156659319-u) || marked (q-156659319-u))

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
private theorem micro0 : WindowCheck.clear marked 44498634 44835439 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 44835439 45134400 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 45134400 45415927 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 45415927 45663570 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 45663570 45892403 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 45892403 46146123 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 46146123 46349563 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 46349563 46585237 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 44498634≤d) (ub : d<46585237) : marked d=false := by
  by_cases cut0 : d<44835439
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 44498634 44835439 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 44498634≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<44835439)) micro0
  by_cases cut1 : d<45134400
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 44835439 45134400 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 44835439≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<45134400)) micro1
  by_cases cut2 : d<45415927
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 45134400 45415927 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 45134400≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<45415927)) micro2
  by_cases cut3 : d<45663570
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 45415927 45663570 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 45415927≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<45663570)) micro3
  by_cases cut4 : d<45892403
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 45663570 45892403 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 45663570≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<45892403)) micro4
  by_cases cut5 : d<46146123
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 45892403 46146123 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 45892403≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<46146123)) micro5
  by_cases cut6 : d<46349563
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 46146123 46349563 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 46146123≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<46349563)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 46349563 46585237 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 46349563≤d)) (by simpa only [Nat.zero_add] using (ub : d<46585237)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (44498634 ≤ d ∧ d < 46585237) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,range,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 9682797≤d := RankMinimum.floorD l hl
  have minU : 16250049≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤74803115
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<81370368; change q≤156659319+91053164 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u ∨ q-156659319-u<44498634 ∨ 46585237≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 44498634≤d := range.1
  have high : d<46585237 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<44498634 ∨ 46585237≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := RankAbsence.answer
