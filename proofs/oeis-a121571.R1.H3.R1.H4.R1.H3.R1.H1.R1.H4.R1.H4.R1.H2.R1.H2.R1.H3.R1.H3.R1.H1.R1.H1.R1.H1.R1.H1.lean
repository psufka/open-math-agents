import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private abbrev cap : ℕ := 91053164
private abbrev rank : ℕ := 6
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([240632958,240656125,240726048,240870921,240905032,240954693,241100864,241270423,242153916,242171067,242181177,242187551,242238807,242302025,242323242,242329173,242536286,242548781,242586232,242611114,242614701,242633174,242830333,242846583,243656529,243714163,243722640,243920035,244036723,244382949,244478863,245019507,245109037,245599301,245613074,246198845,246349011,247712483] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 57370086

private def p0 : Array ℕ := #[0x81c8fb29bf0,0xb5014f0,0x25b447c881b0e43,0x30d051849a00e93,0x27003c867534a311246,0x4b5a6e54d968e78,0xd330fda,0x360468d4b28145c,0xe159395,0x8e54f6e1d4b322a5f308ff0e3e,0xeb29944309c5a6ca0313f6,0xc508d72,0x107f9b16,0x7310d9998642b684a1c8b50fe6,0x117e9af3338c60209bb10d1,0xecd9120,0x7370cf39743,0x18d52d1e59308958f52,0x73a8d08196531b6601c99d90b0,0xb5c1137,0x358858648b40fb8,0x8668dbd0f13,0x7b48d69182b2e9a57bc8d70e98,0x47908064e029048,0x0,0x7e08e7b9cd32598410478b0f04,0xb0990c8,0x10d820563c0267b48230f49,0xa8c8ee6,0x3e145898889109f,0x37dc56b492b0e48,0x0,0x42f28474c219301,0x3c3273c8a0713a6,0x125b,0x62709e1121f,0x162b26c04cf07eb0d6e,0x139318f32eaa54d0a6c1449,0xf671d17,0x1007,0x942cc881600,0x250e422a57d08619086,0xe131ae1,0x181f,0x117993e8,0x5b947ad8eab,0x341c6324ab193a4,0x79b8ba89307,0x1833,0x8594a668d43,0x5b8c8c6106d,0x46888074e2b1c41312454e490b0f8b,0x1d2d,0x7d34e398ef4,0x447c7b88e869be62adc462c835103e,0x10961f7f3efc78148650fe9,0xe171a2729084f609190d92,0x82a8c4b8eac,0x39946bd4b2b9356,0xeb39c9321903e8479e8eb2,0x83d4dee926c23be470085e101a,0x4af679cccf81896,0x9250eca,0x239534f652f89688eb0]

private def p1 : Array ℕ := #[0x0,0x8d8ce2d98982fb059f8a580edb,0x243a326c4e406d58cb2,0x42fa4f109a291d2,0x3ad65ddc8948e79,0x1680,0xb8f1262,0x4dd889a899791ac,0xf15,0xb5810f2,0x6b6ca86942e,0x8f1d02917052dce4a0c88b8fdf,0xbfc1477,0x19de2ca852609780eda,0x10be1f7135ac630ca3c92f5,0x1bbd341e4fbc9f00e3e,0x38b66aacc0414b8,0x1a7034d852e4a4f1069,0x3ec862f89308ff0,0x8640bfb8f48,0xcb792a0,0x20a840807c08c2c18542e964a849431016,0xdd8,0x3ef07cb4ede8f8e,0xbba15cc,0x13afa08a3c5054cc96b8da8,0x41e07c14e991225,0x84f8e499ba5,0x43e855709740fce,0x79c8e349828,0x7b60d8d100d,0x22e634f6585c9601110,0x12fe2371469a7f708d6111c,0x419e5d08b0811a8,0x4da056608060ebf,0x6b8c8d6118a,0x119e2159426a528c88e8efb,0x1134152a298447f47948e83,0x49707488c2190bb,0x9e5c91d10ad,0x8baca80925c,0x8140bf612aa,0x1f16361467d4cc01360,0x12bf9ca5336c4fa087b9061,0xda915e0,0x47225f50aea0d17,0x39fc5da093090ca,0xf261a092f3c4d508e80e49,0x71b8c9d12bb,0x21793d4e6444c5c92f1,0x28423e8a667cb6593ba,0x113c,0x34ac549494d0e23,0x26d7391e640cb7c9029,0x42a874b48d11011,0x3c086ff49bc8fff,0x69b4a921082,0xb739541246442fc850905a,0x1b1c,0x0,0x22ed378c4c308408f34,0xa2e0c0296e4299e4ca47750ea7,0xc820fda,0xcff1013]

private def p2 : Array ℕ := #[0x106a9dd82cf04d588589032,0x9a80ce815ed299850b48ed91c2,0xbdf95b7,0x5cd8b4a122e,0xa3013d9,0x14f0261a48548c98fc3,0x41ea4e7c92f8f3f,0x2e3c54788509016,0x22d53d0e73e0e1e963e,0x5d4099610f5,0x468266fcb1a107d,0x1df130b65900a4c123b,0x6894a13121f,0xc6e1414,0x42525e9caaf930f,0x6f64b21917b,0x1b65,0x16c4,0x20fb3afe5e44b2c9347,0x1e723176500897f8f63,0x194d,0x23a8,0xf291b6735326968a20910c,0x47668494f411c5a2d4647a88738f5f,0xba914ad,0x1d1031b641f87ae8ef8,0x6108ae10ef4,0x114a1fe93e1a71a88928e04,0x12be21a842c27b38c800ef1,0x35f067acafb9452,0x9d5103f,0xee89095,0x23643e9261b09d210c2,0x4afe66c0be994bb,0xc581308,0x5a68b168e7d,0x56208c60eaa,0x12a923672f3058e0b03150d23d641147f70edf,0xa0e4faa9c913274543091c10f0,0x1415,0x0,0x73d8b43156b2a3250808aa8eef,0x9d20f3d9a792e4455c8a6d92cd,0xf7e,0x24a244c88548f7f,0x35bc51b898091c9,0x96191d0,0x4f3c6358b759134,0x1659,0x2184,0x1dce,0xe2d16fb2d925af88cc8e42,0x7938e271acc357c4e448ed1160,0x0,0xa6190f8,0x348464d4a588f81,0x1c36339a65acc53122322f241a47e10f48,0x100c9d45,0x38865ed8b460f73,0x171d,0x23093ae65d4c832100b,0x23a73c026cb4c0e0ef8,0x247e33e66478a6913d4,0x32da4a8c8070dcb]

private def p3 : Array ℕ := #[0x28ae,0x13c0,0x226643b25f6c8de112b,0x330c5beca730f7e,0x12e119a3,0x3efc4e589898eff,0x81e0b468ec9,0x48a45cacb5614e3,0xa810d3f,0x467e48848eb90fb,0x49aa7980a3a9446,0x88e8d6d18e12a265250a198db2,0x36d46034b1e954a,0xe031322,0x6cccb8d8e5b,0x312060ec981121b,0xee51c5e32a45b1cb5195f5,0x110a,0x6c48c8d9503,0x827cd5010ea,0x6ec8ca891e4,0x9e8cec095be,0x22a03e9263e89498fae,0xe63,0x41547e50e27,0x5ef07a20d15,0x473e8220e989a31250e49b083d9051,0x41487f1cd6b191f,0x7324a1a0e3d,0x12662113,0x103d1d1d2ec247f0853906f,0x364e690880d0f74,0xd58921c,0x250c45687becab711fd,0x129b,0xa088c87956b278a45ac7948e02,0x10b920db26b4494490d90b5,0x5bc8b710f48,0x7b10ca3926e,0x130525c326a646b47b40edf,0xf26949a,0x6ad8d30,0x2e5e53dc8478e72,0x38045fb8aee127f,0x7848dc39643,0x0,0x77c4d479a14,0x265133d460bcbc8925f,0x1be5353465bcc8e11dd,0x73f4ca38f2f,0x627cbff95f8,0x8abcafc9579,0x8560ce6997b308649988630fc5,0x172f2d3249d88729052,0x5eb8af393e0,0x37466dd89f09179,0x58ac9a70eb0,0x1224198c211e417876f8ecd,0xb4b9596,0xcaf0cf2,0xf0e1076,0x46e688c0eee8e77,0x3656537099b0cfa,0x3e407a7cb71963c]

private def p4 : Array ℕ := #[0x38084c349778e5e,0x22bd3a0c54d08e6107f,0x42424b1092e111e,0x6de4b6f14cb,0xfe8,0x8294fcc1aee30c651b48368fb4,0x1f092cf059d0ade90c1,0x5318a3d91d8,0xd1d0eaf,0xec01255,0x39606c28a30145c26a648b47c40ea9,0x0,0x6cd4c1114b7,0xac691b3,0x113b,0xce58e72,0x189b,0x1ac0,0x113a9f5b,0xbd9977a,0x27a145006228b41951e,0xc540fdb,0xea1934a,0x116c11a0,0x206835525bac82a0f35,0x1f953e8876a0e03904c,0x867489910ca,0x41807f2cfc419ab,0x2196,0x3de672a4a7f9109,0x8618eb2,0x76ccac413b7,0x10449f7e3c6c56f888d0f7c,0x270247565bd497391e8,0x1f992bb049f08538eed,0x2348296e4dc08cf8ffa,0x1c1e34a863209d31315,0x30ec51109e20ec3,0x20bc3b0254648320e8f,0x24b54256808cee38fc2,0xc3b90fd,0x19152d9a5978a84920d,0x8b7cf52150b,0x4eaa7528dd798952e5e479c8bc0daa,0x7570b2f958e,0xb7e8ff5,0x304e5f50a340ca9,0x94f4e79167d2a2e485c7b00ef4,0x368863f8a4d1105,0x3b526994a7612bb,0x1c56,0x39da6d44d6d151f,0x8de8dc5,0x4b508518f5e,0x1a3e,0xd6a91bf,0x11029048,0x3e326f9c96991bf,0xdf98ed8,0x7d38e67,0x0,0x1d0138c2673cc22906f,0x221d41ec60487df8f34,0xce4152a]

private def p5 : Array ℕ := #[0x7aa8a319291,0x3a2258b49ed0e59,0x8014fec0da7,0x5ec09891167,0x48ae78dce491341236a41e476a8d83,0x6be4bb691c2,0x4a3257d89be129f,0x227e330e6404a6c1261,0x13eaa23f3a7073e8ac71205,0x8edcbcc1555,0x118093e4,0x6968bb796802cc44b4894b9049,0x332c5c2cb739376,0x4b0670dca34935a,0xc8c1016,0xfde144a,0x40b4633ca7994cf,0x43086b58d0f9602,0x9510b8015f3,0x1b31,0x97cc95511b1,0xfb613ea,0x58e49ed92b0,0xc8c94b8,0x47b685ace189092,0x10be,0x1e2d3be86c689201098,0x3e0843247200da3,0x79fcdce9260,0x84cc9208dbf,0x1bdc257045cc8140f4a,0x10919cec25e045e88718eb1,0x96f914096c6,0x10291fcc3d7076d8d3a,0xbaf94ee,0x7c2c9cb91f1,0x8e9903494de295c4bcc7f80ec9,0x90e0cc3,0x46025d4ca540eb6,0x12fc19d6,0x9158c311687295a4b449630f60,0x7148b631567,0x9481191,0x7d088ab10cb,0x347c5928a9e948728de45c887010b9,0xd1d19fd2dc852b89a78d6a,0x84c0e6c,0x74a8bbb8f3e,0xfbf9c3b304c4c949378f6b,0xcbd9414,0x88a4b15959e291e51dca120e80,0x339e5dd8a459294,0x9118b378d53,0x13a09203,0x57689c30fc8,0xfcb1f783e205edcaaf1166,0x13a5,0xfeb,0x44ec8550dcc8f1b,0x3afc7580e389295,0x23873c6e4ccc95a0db9,0x110a,0x853ccc08f3e,0x8374d629a5926e4475083e904e]

private def p6 : Array ℕ := #[0x329a60e488d909c,0x86b8bb91742,0x180e,0x13e699c62e7652fc9c59323243847948ad0fbc,0x20492e6a5884a6c0f0a,0x55689678f3f,0x17ee,0x25b53e1c782cb17152327064a9c8859004,0xe53954229a64b0073b0cf2,0x2ab25084a060f76,0x57588e30eb5,0x118616f328d2513c8b58e9b,0xa294a7612bb,0x21d238e067d8c8c9362,0x5950a3793c4,0x237441e85bc89288e74,0xe561bcf,0x3cb46960c9c98d12fbc5c04a9b914a,0x8350e7d191128784bbc92b902b,0x10ae14da,0x281932045cbcb148dd5,0x16b92d204c7c8480f90,0xf5e1d6235c45be4a091176,0x673c9128ea3,0x1517,0x800cebd1ce3314451e08980f62,0x0,0x3598553c89f900d,0xe0110b2,0x34aa5a28a8f0f18,0xf31,0x99b918a21fe41207da0f27,0x19ea2e7049008f20fe8,0x8650d11924b,0x0,0x127ca2172c3847a48218f72,0x5480a1b9141,0xfbe19322fda5a889d98de5,0xaa7952b,0x26dd45c27ffc8e88fd1,0xb519660,0xeec971a2baa512c937919b,0x15d02a544cdc9508ced,0x0,0x5df8a24133d,0x6f04919914a,0x1028194d2ae64ee09890f22,0x8350d93929f,0x6570ab31200,0x47fe7544c059318,0x3c706794b379412,0x193a321e5fb0b9990e4,0x23b540bc7578d941aa7,0x31bc5b64af994e6,0x2b70515c8fd116a,0x456a63a4aea0ecc,0xdbf1b46,0x6bc4a7d12ce,0xbea9075,0x104e93cd,0x65988de1083,0x34006364b211133,0x12c51e3137b061e88680eac,0x28a84372687ca418e35]

private def p7 : Array ℕ := #[0x10bd,0x29b450a888d90bf,0x8fe11b91b9c356a58e881d8eb8,0x443e601c8a68d29,0x36cc5c60ae993bc,0x1408,0x834cb641422,0x79f48298e70,0x49d64eec8d20ff7,0x3d10524896611f0,0x18c930be52c08d890b7,0x99c11c4,0x23762ef85b90adc91c5,0x71c0c530cfc,0x9620dce9647,0x3b4a6ef08900fac,0x37a66450aeb95642998515c9d08fad,0x7140c2d12f1,0x46e07894d649155,0xdb319b633485c3496c0fab,0x66ec91f8fbf,0x77f0e489a3e,0x1ba5319662c497e8f3d,0x329c61e8bcf14f527d047807fa0e84,0xfd99f503c1a5f108d60f21,0xdf21826,0x3e626d509348fcc,0x40167df0e5199eb2cc44a608e80ef5,0x1d9b3a6670acdfa99cf,0x265047b851fc84b902a,0x547496a8f85,0x77cceb21a8b,0x46ba88d8ca917b729e44cdc7848e4c,0x87109338e12,0x9829131,0x9ee10ac,0x8514e82111f,0x1701,0x19b12d8458b88ea90f4,0x8190c2f12ec,0x209d,0x5c349c99146,0x36b05af4af614aa282c418076e0eb0,0x31aa5918a898fc7,0x7a14b49144c,0x38a2595c86310a0,0x184b2fde592ca5d94a9294a3b6c7240d8e,0x16bd,0xec0,0xe479a39287e4cc87570e88,0xd8819092c66575c9e512a3,0x1cfe,0x5f109ad91b3,0xcc6111a,0x9d38c8c904a,0x7f58df0187a,0x8f2cdcd16d02b584fc09240ecf,0x817cc82989a,0x94d91559701,0x21213b7c59888ff0ea7,0x10d99f583aa66f588ec10e0,0x20073d6a791cd689a50,0x1fbf28844e808bf90ad,0x1f09]

private def p8 : Array ℕ := #[0x7500d9d8e9f,0x1e4f2b3c550898990a9,0x6424a15122a,0x7f80e9e1949,0x1ed2,0x8134e1b94d727a64b7887d8e91,0x14199afd2de2559c914920a,0x1731,0x5ce4a981120,0x4f928858f1a9387251a46ec7590db9,0x986cc7297c7269e43108340ff2,0xec90eb8,0xa909318,0x12d89ffe3c0e75ccd4e149d,0x15af,0x36f468d4b388eaa,0x1b0c,0x7808bd28e18,0x74eca2b1455,0xcf5984f2fc851649b11060,0xc7a142e,0x12ce,0x59e491f1130,0x13ec1e6d368c6668c9a9367,0x7b508af10f6,0x927c85b0ee5,0x1625,0x7c24e2a908c,0x72f086a0ede,0x8a1d10f95b7251e42d47b40dff,0x7efcf0c1b6f30b450349d31339,0x8779087,0x112f1344,0x400e591883b8d7a,0x206539b86128b211121,0x89bcf6d0e6f,0x332848948960ef4,0x2531370e57fca1712b3,0x91b4f269040,0x3c62582ca63107f,0x575ca46100d,0x1337204e27ce49dc8c7109b,0x5a08af11146,0x9570d62,0x6c609df9244,0x122b0f76,0x32cc4f289bc1240,0x5f287f48ee6,0xec3902c,0x7e3cb1b9573,0x4e105d38b209028,0x3a185b64ad90cce,0x1b6f,0x1b232aaa53089ad9312,0x26743b6c74dcba69429,0xeb81af4,0x20b33b1e54a08638f93,0x218a38a26474c8594c1267a47788701039,0x1428,0x0,0xeaf,0x7dc8acb951e2552452886d8ec8,0x18de,0xc611214]

private def p9 : Array ℕ := #[0x211b3efe7c50cc69071,0x1256937f260c43d07618e78,0x30f05484a1b9128,0x5aa883b8ffc,0x4a5e8328f819d6739f85dd481d8e50,0x131c9152,0x6988b3015ed2a824c2490f90c2,0x1519,0x118b9eb2,0x2421307e4f209359231,0x476c5670aa39298,0x196a297a4c0480d0ff0,0xcac161b,0x1d6b3146589c8d8114a,0x433c79a4ed59c0b29544a1c8400d38,0x12a5,0x125798352e805acca018d47,0x38aa622cb71168b2c5654b46e70cba,0x71449490f81,0x1992,0x139f,0x142aa748415668f4a651306,0x162b,0x30325a9896e0dd6,0xf0f9187,0x12981d86,0x8194c198fbb,0x10c4,0x11729c072f1a49e87ea8e90,0x73cc9558fa7,0x1faf3c9a6784b0d8e77,0xdec9622,0x0,0xf591adb2f883f407a28efa,0x1222a2cf3b2e6534be49274,0x31684cc0989117b,0x1cdc32065cbc8748f93,0x4c867c98ad60db8,0x801ccac973529dc41707c58f20,0x87d100b,0x151727e848908e88d7b,0x179b,0x14e9293a4b847460d23,0x200e2f4c51dca110ee9,0xb2991dc,0xc038f1c,0x16f926124a148c69102,0x3bec6d9cb438cd1,0x141ca6c82e5850ec95d8f82,0x1cfc,0xc5794e1257043c47ba8eea,0x10c91a39329e5a18af2101d,0x24b02d3057c09460d6a,0xd7213a3,0x10a0,0x1f7a39166ca0b5e96a628dc4f309210d82,0x1e27,0x156c,0x3a2e70b0dd59348,0x24fa32205c38b14902a,0x67548230f69,0x83ccee3929f,0x23ea383051b89a3926e,0x9024a7b1467]

private def p10 : Array ℕ := #[0xfa8,0x1baf35444e1097f12c9,0x43a45cd492b112f,0x87c49278d69,0xc9197c4,0xc4511ff23be45b083e905f,0x10ac,0x8e18e66,0x484867e4bb7163f2b584c548880ebf,0x8f38e47,0x1676,0x95f4ef7984d29a65328a0b1378,0x3e825f30aab0ff0,0xfc09c6737766854aba952e,0x7fc0ab21486,0x341652749591160,0x1c1331565e10ada0ea0,0xd2799a32ffa4c589400ccc,0x7f90eec134c,0x178a,0xf891ca133f660a8b4995b3,0xc8090fa,0xee61c93,0x1211,0xdd399b5,0x11659f5a33886430b749225,0x6e509f510c3,0x9650ff9,0x82dcd89198f,0x7294972100d,0x3d264c548e90eab,0x5d8096290b2,0x31f454308a8111b,0xd469380,0xe3d925f,0x164f218642c48568f64,0x474058848288f19,0x8f99168,0x11299c9c312e50ec79d0e84,0x13a397d3286e4bc88708eab,0xa048e7c,0x53809471174,0x1193203b3e5c6a10bfc9223,0x46ac56ecaa98e11,0x12d01c2629185208a191408,0x3fa676bc9e612d8,0x1e5c3a2c6174bc9150d,0x1469a13e320452447648d12,0x471051c49350f00,0x1dbb3596656c9ce91b4,0x1c0f357a51b49960da2,0x9aecf888d87,0x774cacb1420,0x6730cc798ff2fdc5d0c9111185,0xec20cb1,0x0,0x37765c40aa8937e,0x7ca4f011ada2ed657bca8f100a,0x3f926780b861236,0x113f,0x343a624099c90e6,0x439477b8e889a3f27ae4f0c89c0fea,0xd741a46237e40787c78e63,0x8760f9796ee]

private def p11 : Array ℕ := #[0x7ae8ec99805295e47ac7670e94,0x11129fb2232c40ac7d58f20,0x1f8a39465a908f20f3f,0xe051a44,0x262f394460109750fd3,0x401a4ad08780f12,0x8a88d45938c,0x2728379e6e74a3e141727e64c58973105e,0x194328ae45d48668fc5,0x67a8c2617a9,0x1fc5,0x4a207598cc2926423fe476c87f0e46,0x979d1f0172b2dee54f49870cec,0xcfe,0xc1e9026,0x0,0x29be43d87078da4,0x150e,0x7b1cb128e3c,0x3cee5ddc9ff129f,0x0,0xd801894,0x72bcbed1624,0x6e2ca291087,0x79dcd710f4d,0x12291d6a377863a0ace0feb,0xf041e0439ba599489a8ebb,0x963103a9c2d,0x1213,0x19a4,0x6fb0a2690a3,0x46e86854b7111ea,0x4ba880f8d0f0f28,0x106d1f6a,0x1041,0x10b1156e29d04e4c7e90e48,0x11de1e2632bc4f4882a8f34,0x7548cc793f9,0x45ec6b38d3a,0x1f7426ac49248bd8e7e,0x2e8c4bc88dd0f70,0xbbb8e6b,0xb959359,0x227c31de4d549041031,0x30da445086d106c,0xe48133723d2466c8980d02,0x175b2e805494a8990a8,0xb6b937b26f443588180ee3,0x19082caa3a4472a0d98,0x2a044f9c9730fd1,0x1c35379a550c74b8e90,0x360c6a08a730ef7,0x7548dd116f0,0x13c4272c3f046e1cdb19595,0xfbe19b5,0x35d663b8c35103f,0x34cc6504c171277,0x433e84dcffc9bb632de652ca0e137d,0xf0d9d64,0x6998c698e27,0xf34144e,0xf8f9204,0xe0196d2288e4d188e58fd0,0x265e446a7628d580f7e]

private def p12 : Array ℕ := #[0xe2810c5,0x1223,0x1ee838344ce89178fb3,0xdb919b327be49389038ee0,0x91a105c926e,0x60e485d100b,0x1d73246643847db0fa4,0x4f069034d9492a3,0x98b11281ea12c4a56688371056,0x5884adc8f86,0x23643f507870ec9,0x118e21f53cfc6444b2692f6,0xdb318222bf050347720e56,0x340c638c9d08ffb,0x0,0xe33143b,0x503076b0ccc,0x9c10c6597ee2d9641d87410e0e,0x7ffc8e08fe7,0xddb9223,0xbf0922a,0xfcf1a0833605a809f40c95,0x13cc,0x409a667caeb0e7c,0x52f09150f1a,0x3b0c5fc0a440cf1,0x224b,0x5ab0a2210f6,0x1f0e,0x7654e4f1329,0x88c11029701,0x245843c48530f72,0x11f21cf6382c4eb885f902b,0x9208d43125b,0x7fb49ea9150,0x1af5275e48ac8850e8e,0x21cc403c67f8bb7944d22d444a485d0ea7,0x91051352196358e54909691043,0x11bd,0xec0,0x27542aae47b07a90ea2,0x3efc4c3093f90ba,0x48ec82b0f4b,0x9cb0b3412ea,0x94f11e61f7e34ba624ca5a92ae,0xc239520,0xa7c1174,0x4a2875a8c1a17b3,0x8408a3213e5262c4a749081096,0x33a6577493b91c9,0xce792e0,0x142e9302,0x1185124c,0x37d45eec82f8d17,0x136f1d512f6e5d40b5512df,0x14ce,0x107917e9,0xc4c150a,0x54e0a490fa5,0x221c,0xc2495d1,0x3c0e62a09a30fef,0x153e,0x838100210e5]

private def p13 : Array ℕ := #[0x1339a2303f8a6988cfb8fe8,0x37de6b889ea112e,0x20e037124c988be9136,0x10e31ec8,0x48b68060cb191b9,0x44fa6700c6511bc,0x42547b208db8e88,0xfd712c5,0x59fcad90fa1,0x8a50d8d18a92f5050c88dd906e,0x1f1234b26320a848d7b,0x10ad,0x11c312a2,0x23ed40f87f98b49924c,0x42de6104b5816692b984bc492b1248,0xaa190ac,0x11129076,0x97fd0ea98592f36550c96011bd,0x274240f87918eec,0x3d3853409c20eb8,0x9a090069765,0x8f9ce1e9641,0xe8b96f7,0x1c84350c533c8b60fb4,0xfa29d452a9a522092b8d36,0x1229,0x6bfcc3a1850,0xf2d9da0314861b895b9043,0x1d2d34c45170938103f,0x1011,0x5e0c9c890e8,0x1f2e3c0c710cd9b176b2d1854b08950e2b,0x480079a8c25115b,0x182e267440407f78ec3,0xfd4,0x1a64323c4e6898a0ec2,0x14192408470484f9099,0x1122,0xaf092d2,0x1075,0x7d749b192cb,0x291a471c8909028,0x42de6294bc213c9,0xcc617a3,0x420a452c859903e,0x18372e304c6086b0faf,0x3eae6828b46956c27fc4dcc93111f7,0x1bd12b3a562c98a0ebf,0x1451a5f840e25cd09670e26,0xb129500,0xe71178c2c8e4eb48f30fdf,0x41ae59389c28dc7,0x1ec137346cdcbdf10b6,0x7c9cccd940d,0x3c5a6b28bf81195,0x13be1ebf34be645cc450dec,0xe549bc133046048b7012db,0x446e503095f8f55,0x14091c27382a65f09c50ebc,0x4ac87aa8c239672,0x5e9478f0eee,0x1959,0xd9419f02ec8504c9bf1172,0x10cd9bcd]

private def p14 : Array ℕ := #[0x7c48cad958d,0xba08f16,0x5f608fd9166,0x38966ce4a22923c,0x24533e4473e8ba18f99,0x31d04bd07bd0cfe,0x0,0x1662297848b487d1024,0x466889a4e851a7f2f5051447538e9a,0x6680bf4903f,0xa4e1232,0x48d47acca2512a42458437c7d58f2a,0x1f44,0x8b10e27,0x4c505bdcaad94f0,0x1129214539f2726cd0818e5,0x8650c1a973a,0x58a09c28f4a,0xf7416a6,0x7fd4f969ae1,0x1f7c3a1a587497512b7,0xe2314ec,0x7388dde9726,0x13f416f0,0x6bd4c9d101e,0x37dc68b8b5c16372acc4bc48a4901f,0x6694a870d93,0x268745be71b4a6c1270,0xe5d9722,0xeb8934e,0x3f9e5f989800fa9,0x6f1cd2a9923,0x14f7,0x21793ddc7b28dac9475,0x241a326262609008df1,0x9a41198,0x4b7c7c18e9a,0x141e9dfd39ac72c8d0592c324ba40807b70e74,0x25a8440477948850d7a,0xbea8f50,0x168a,0xdf2995a2fe655908559084,0x2390446c6f34bb59129,0x6a4cade9572,0xd0696f328e44d0c92a10ae,0x5524a1b134c,0x1da73802554c992103d,0x975cd11987b,0x179b2b0c536c81e101e,0x13311a43,0x6890a1b0e25,0x477e6b08c05972d2a383da47a70f37,0x6648b5c16292b06484c6a28cdd,0x1ef7,0xc06120c,0x4dd67344d7818aa,0x36f46750cc0977a2c2a48a87fd8e56,0x1e0639826180af510a1,0x33fe51047fa0f20,0x12699699,0x80548090d70,0x79a8e7f1bee35525d0c9168e89,0x270448a48e08d08,0x447681fcd609481]

private def p15 : Array ℕ := #[0x77f4d43157b,0x1c522edc480080a8e9a,0x25243c4247d48b50fa9,0x2023,0x186e242241cc7818e7c,0x2fd841a880a0ec7,0x461847247f20e8a,0x121f9e0e380e599099390f1,0x19bf,0x7948dba9875,0x21b32c204aa08c08fb1,0x108d1ebe3b7a513094e110f,0x196e,0xcae921e,0x1f9b2d3c4fe08481082,0x1ca6,0x1756,0xd8b0ef9,0xcce991e314c56909d90fe8,0x655c9871309,0xac88f7f,0xeb898fe,0x1466231541145a389c60dd0,0xef21616,0x394467fcc470fb7,0x1b5920aa35c86988cc2,0x969cf39112c,0xf489bcc,0x26f136cc6a28bf392ff,0x8d70e6f19bc,0x3b3a40787e78e87,0x1698,0x11a79cb1329c5a6484a0ef2,0x42886b18b329166,0x4c588940e06,0xa401100,0xfd09a99290247d87d18e7c,0x23ea41b07f68f50,0x131ea0cf3f3a460c87f0e7f,0x11700ee8,0x762490110f7,0x45a07c48a450e54,0x3b0a61ccbf91203,0x19f832b24d607738d9a,0xfea,0x417073e89391212,0x2cb652808ce911f222441d87f58e1d,0x4f2497e1140,0xf86,0xa2c0a288eed,0x1a0f32064ec88868f85,0x41665c508b40ec3,0xce31278,0x9a6113d9bcd,0x2fee5ba8a0d128d,0x37545ad8a7e0cab,0x0,0x818cdea9924,0xf429b962b9053489011109,0x74c8be01209,0x2571,0xf431441,0x10161f2432fc54d09d80ef1,0x1ffb36345340a4d8f51]

private def p16 : Array ℕ := #[0x11ac94ea,0x11152125,0xdf7131c,0x11559de327d44f9c95c1271,0x8de0a819278,0xf869382,0x4a687f90eee9afb28c242107640dc5,0xdfa91d2,0x10b02028349648e88759060,0x50828a28c379381,0x2b3e49248d48e6c,0xcee991f,0xb471022,0x2cbc595c8dd1169,0x292c4e1c9440e9f,0x80e4b83947c,0x51d89dc11d7,0x35e85f6ca981446,0xc8b0f63,0xf1095b9,0x3fae68389b99062,0x69c8c501318,0x8c80c7f16fe,0x46fe7874d6313a1,0xe4a,0x12909021,0x1fd1,0x400e7014c570eda,0x9980b29949c,0x2309,0x76e4e48135b,0x138c,0xadf93ab,0x22db,0x11231a78228642f07ff0cda,0x1174,0x92f9193,0x454a71e49760ed6,0x125f,0x0,0x4280737c8238f07,0x36d05e889e310d4,0x6cbcc72914b,0x46824fe08420fd4,0xd6396672b94547ca49136b,0x2f925628a8192e8,0x8ce8b66947a,0x9c51201a12935be5610ab00f92,0x2db0513c9d9127a,0x14e8,0x274230f46034ab09262,0x87acc6395f828384db09a40d7a,0x13991da3,0x7354d8d16f02c5c57909680e0c,0x57d49a48e4b,0xa1193e0,0x1afa2e405be48678db4,0x816cc8117872bfe5360a0b0ecb,0x2a124fe877e0d4c,0x19b8,0x40b856fca708d02,0x83e8f3899992ade4ec082c8ddc,0x11121b76,0x5e80b499236]

private def p17 : Array ℕ := #[0x13a7,0xda61781,0x401878e8c419022,0x7278b6c947b2774458c80f0ed9,0xb7b1558,0xe689342,0xe111b152cd64f809180e0a,0x6eb4d43140325c047d48d1113a,0x24e1,0x665893f8ebf,0x18fd,0x305a5a1ca7492c823d6432083c0ed0,0x4b0e7188a89921a,0x9978b591542,0x2fec442879e8dda,0xbb28e71,0x1875,0x488c630ca73132a,0x2698,0x5534a3c93ee,0x26ec34ec5f8cb2e92f7,0x127b1b1033d26408a729371,0x7604d7b1766,0x9308d26,0xf2a916b,0x6754c7c16ea2c4c57749669159,0xd6098de2f08584caa70ecb,0xcf692d5,0x71d8e1e9992,0xe8993c5,0x34e0686c9fd916c,0x78f8bea94c4,0x6978b4d917a,0x1afb,0x4fc29a052ab227f3e5065c48e38f54,0x6c587960ecd,0xa419034,0x42525744a22918e,0x91a4dd60faf,0x118b1c3931fc58b0922103e,0x10e71fc72d9444907d90ef5,0x257f3f907c449aa1231,0xd7f9086,0xd109414,0x1179a17d296450488770cdd,0x225a31b2562489e10f5,0xc0911f2,0xd2f18ae,0x41b661bcbed974e27864af095091fa,0xb60947b,0x69c8afd134b,0xbb90f07,0x3d56790ce82986a2d9c5b24b2b95c3261c46ac8521089,0x3a8e6544bd18d3a,0x4f466168afc924c,0xc02124d,0x3856594879d8d3c,0x158b,0x1f41352c67089fa1034,0x1e3c2bd8537c9649035,0x811ca970d23,0x1c6f,0xd2d197130fc5420a3e9360,0x42e876689c792c7]

private def p18 : Array ℕ := #[0x3a446b18aa29316,0xd139576,0x2eb24bc083e0faf,0xfae1b8236b64a9890b0ea5,0x18ae28ac4cb49628f43,0x603c9af0ebe,0x21053c34760c8010eb0,0x1a21,0xefd9b6c2bde4cb091f10ad,0xc3b8f40,0xf769af5,0xffe1256,0x575c9eb919f,0x62a88748ecd,0x420081fcc0e17b4,0xef2103e,0x1caa35325e24b8a16bc,0xbb71692,0x3a026d8cca118e62e845710ace0e85,0x22dc,0x352454a0a7e1271,0x1f573b0c5e74aab12a1,0x1ae932965ca8b6714eb,0x8310b268f1e,0x1035,0xc0f1089,0x9698dfd,0x1122a0f039ae65c4b4b8d06,0x7ba099f8da5,0x67f0cc89606,0x636cc008d1e,0x3db05d64a3d8e35,0x10279ca0328e5f4c7ef0ccf,0x122aa13b41fc77f8de41b47,0x1040995a,0x4c98498c9050e8a,0x78dcd440f14,0x3e466f988d0105b,0x125c1e69,0x243441b07228bb21234238244547dd0edd,0x85d4aa993af,0x2b9c53287c40e80,0x22a0,0x45c077e8da2,0xf449abf2dbe4af88cb8ed5,0x12b2,0x317c55e88dd915f,0x50905e787ce0f58,0x258b314e531c9e411ed,0x21792f7059cca2e1287,0x6a38b5314f8,0x98c0e1a1b2c2ed056188d40fa1,0x700c97990a3,0xfb09ef928b649108378f0f,0xf941e32,0xaa81157,0xd899af533d654949f690db,0x8cb110b,0xef61d10,0x237f42787344e1e9703,0xfe598fb31ba5ff4bf711d5,0x7ae4e399c303368594c7bf0eb0,0xdea1477,0x42ce7330b3791a7]

private def p19 : Array ℕ := #[0x1db3380a5794aeb0d51,0x1ca134b65ab8885905f,0x92d905b1d3138cc5abca12125f,0x4e749c591e6,0xea0,0x0,0x8a78ca0920c,0x8f94fe88ed1,0x1a8b,0x3ba669bccb516f6,0x547c89b8f9e,0x1f282b7a40947bf8eb5,0xf449a252d9c4ac88258fcc,0x11fea2d633e4615ca6f0db0,0x1307,0x66989d291d1,0x7bc4e07980d2b7452d89378e33,0x959d0f29829,0x1337,0xe289a512f1c465085a8f63,0x73649d11057,0x26f92cd451fc95611c7,0x9178b5c111f,0xf8c1e0334725db87be0d4b,0x11e3,0x9384a479452,0xf5699e230c048e08928ef4,0x42186facdbb18eb311e55587bd8e67,0xf0b9649,0x1d48,0x398e5dc08100f0d,0x88e8b699677,0x1bff,0x11d2,0xe889aaf,0x9588cdc9082,0x11092076401672008cc9168,0x3cf652407dd0f6f,0x1af9327452bc90f90f0,0x11a5a34a2f4252588660e6a,0x21c13ff47db4f2f1df3253c40907a80f47,0x3fa8718c93c1180,0x31ba4be094b9236,0x40be51008a690a7,0x7ea4a108e33,0x12719dbc297e4ca08950da4,0x2c7c4e3c94b10e0,0x379a53288888e8f,0x1209,0x7190b6712a7,0x7408b1195a12aee4f449bf1177,0x19b5,0xc960e3e,0x2fb25890ae79096,0xa2d9389,0x26363484619ca459135,0x78c8c5312e1,0x60d0ae08e7e,0xf5398d9,0x182a2e3a593c9a91273,0x1c1a35aa5a387a50d42,0x0,0xf511845,0x3bb65d54a828ee9]

private def p20 : Array ℕ := #[0x62109b89000,0xf1c186a,0x9ed89b711c8,0x263f3eea613cb8c9272,0x57e0a7a936d,0x18bb,0x12cf148c26d645587d80f85,0x8a80e2815e1,0x8c6ccfd1155,0x12db24562d464bfc8ba0eff,0x107f1a052be249d08aa9153,0x817ca2313c9,0x98d8eb5,0x8e78dfa10e7,0x2fda48b87ca0e1a,0x1082938c,0x1922,0x361c5d40acd1013,0x12e89ba632365a7c9fe13d7,0xf769646,0xf689823258e447c83c8e55,0x59dcae19538,0x20ee32f26038b819563290e4c5c8f20ec9,0x8a24f439b302e445b6ca170e7a,0xe61,0x6ee0d66945f,0x5d849a5904d,0x81c4ec117b42da2530ca168e79,0x3e3c6be4c209542,0x17a8,0x202f,0x13d41720,0x101d1b0935986384b14932a,0x3db4533c80d0eb4,0xafa94e1,0x0,0x63c4b331270,0xe61158728ee4fd49ab0ec4,0x1cf127ba4b2493f1083,0xf60,0x1058,0x1ab3321a51c896b125f,0xadf0f10,0x1169,0x140c,0x3f6849689079111,0x4a9a5f389d31194,0x4ce8979d26019182d3c5728ae091c8,0x69108fa10e7,0x7670ac70ef9,0x9b64adb130d,0x23cf36045c00b4695fa290c4ea49908f47,0x334461ec7cb8ecf,0xc88114d,0x13a6a4c12c5e542498590f5,0x1883,0x40126828c90978a,0x33f05be079a8ecd,0x94d4ec59417,0x154a,0xe4f1629,0x6b54d0197e02ea63cd06f38cb5,0x32565734a3f8f00,0x6cf09990d7f]

private def p21 : Array ℕ := #[0x3e626a18a7c0e5e,0x62f4af90eaa,0x10a599cc,0x223e3a10721cb6593bc,0x18b9,0x7afc9ed0ceb,0x3c4c6f28bda1054,0x2cf4469082d8d87,0x92c8f721010,0x2535470a8370e539130,0x3b2666c8cc7134b,0xa3111d8,0x45347940e661382,0x8924edb962a,0x27dc36f663c080d0fe5,0xa30929d,0x1d1d387055e494f916a,0x1d7c2f9e58a4a618f7b,0x270235e058109910ea8,0x67e4c5c0fc0,0x5d84ab41361,0x18a82b6e5250a0892ab,0x102e9d06340c63608280e99,0x0,0x33d45a34a8b8e12,0x1a5131ca5a4093e0cdb,0x18a72fdc3ef07a88da8,0xbcc91a2,0x1c3d350c5f48b0e9475,0x4ed075f4c1c9022,0x1d9c,0x72b4ac08f8a,0x223235b26894cc391dd,0x4aa0776cb638e0a,0x6e10d9e9aa7,0x8098d4a9182,0x44348068fd89e8a2eba56989710fc5,0x14af,0x7668c47970427804b6c8320e8f,0xe8099a4,0xecc90ca,0x10889009,0x4f0287ad0c99bcb37044cfc86a8e4c,0x150e,0xa838f63,0x2e365bf4b4a8ff5,0x95a4fe99dbf,0xb6912f6,0x3f0e63649778d4b,0x540ca7293f6,0x15bc293e4f088da111d,0x0,0x3ade6350c448f06,0x180e2dbe52289da91de,0x4a1c8690e8f,0xa07905f1a78326661b89cb12b7,0x45b063b4b389573,0x1c302bec568c8ce9090,0x1d07356a40f87a28eba,0x7a98aa4917e,0x1f3637b24a008220e33,0x72ccb498e78,0xf7f9aef313a43cc77e8e26,0x1341a084]

private def p22 : Array ℕ := #[0x10cb1068,0x4ec27260d4d9a91,0x3dbc46687fa0ce5,0x12359e6c,0x15ae,0xe239af9350061e49151084,0x86d900a99ac,0x4b56577ca450f3f,0x9cb136a,0x68bcc70912b,0x11809f9e3bfa75149391087,0x23933e664b009390ee3,0x104a980029ce4d9491e1152,0x0,0x20e9365a5080a0d905a,0xe8d99e62f104bfc97d8d6e,0x13ab177e29e6458c8a8914d,0x10161cd6,0x30a45f489041203,0xc9b97ce2f2251c88718fda,0xa30d3f3a53e48624b6c8c08f4b,0xd5f0f1c,0x3a266b6cb1d15ba,0x4564646495591a8,0x4d568fd910c9223,0x38fc6670a91121f,0x81ccc619098,0x1fce37c45c0489e90b7,0x21de3ea66a2cc92936e,0xfa91a662f08544c9850efa,0xf2d8e80,0xdae99ca1f9c3c9474f8e42,0x7ec4faf8e27,0x58d897d9029,0x1bcb345e671096110c7,0x793074f0d51,0x3a8e703cb1910d2,0x30b257c4a0f12ac,0x36f446188550eaf,0x1f423708535896b122b,0x0,0x9ec9253230c447c84a0fca,0x421e49b08f711d8,0x9410e1010be,0x146f,0x68e881d8f6e,0x1ef724ce432c82a0fc0,0x241345d86abcd041744,0x92b8f5a,0x11229822,0x104f,0x7d98d55142c,0x1d0f29264fa09ae9203,0x264d405a48548b68f79,0x1a40,0x12cb,0x891cf031b7d35ee5a94a2b932124f648e88e80feb,0x6690bcb8d8c,0xa618f42,0xa120f73,0x6160a4691a6,0xc80957f,0x4aac6be0d2a,0x3ece765c9060ec4]

private def p23 : Array ℕ := #[0x1c67302e41387f20e46,0x7a30adf8d2f,0x464e5fe07f60e46,0x4e74753c9590cac,0xe8694f2,0x4af27c5ca5013a7,0x5c58a66116a,0xa5312a7,0x422a6bd492711b1,0x8d851468ecf,0x95a1061,0x56048b5908f,0x83e8b7f132a25c6414081b0f99,0x103a9abe,0x4fd07760e49,0x1b6d31f84da48709003,0x8808cc5160e2b1053989b212d9219640d480d0ee8,0x48ee5c04a391215,0x11dc,0x270f36c26554b72121b,0x11d816e127ec4c1c974914c,0x1c422da853a49b7125a,0x0,0x49ee864cca497cb2d3c567c9fc9003,0x4638710c9fa90d1,0x7384c3e9156,0xf241e0b2eba47407060da2,0xbfd95c52b664e1c93d0e86,0x109c10d0,0x238d409270d0b3e8ffe,0xdf99822,0x2bc64b008e31062,0x12dd,0x21753c6262e08b08fa2,0x8088b1a960a,0x9eb0fae,0x20c8,0x0,0x875ca5e141d,0x9b2ca0a11be,0x4a547bb8e6f,0x11229fb3,0x7efca8c12a4,0x14e7233844448380f13,0xf69948b,0x202d382254a48b28faf,0x4b786d40b001300,0x27b44b3c7c20e58,0x1cbb34a65e64b2e947f,0x106e8f58,0x474864e0b6e951027d04d6c9a68f59,0x2f1858e8a9991d5,0x50468c70b5a9581,0xd9c99502d9c58e88800d40,0xa62936b25f047e88f59135,0x1d5333c8575091d1085,0x2104,0x2e705b24a60906c,0x9780d5316572c0445b084d8fd3,0x1a2e2fa44ef08559022,0x1282,0x20ba,0x479084f4ea39ce432d662387a00f22,0x33366128b3295ba]

private def p24 : Array ℕ := #[0x935906a,0x7a88d1b902c,0x365e66fcb969488,0x4b148f90f7e9b0730405e0ca361221,0x59d88348f1c,0x6494c0f8fba,0x482262188658d91,0xb041254,0x5d308cb0ff9,0x53008b80fe6,0x43f24f249930eb3,0x8b40a4a9226,0x278446447d50ea3,0xefc164e2be45138954111f,0x1659,0x52bc8938eda,0x6a488d50daa,0xc971845301e50d89ed12a7,0x9384a20908b,0x19a4,0x50c49bbc9ef92f4,0x58b4afb928c,0xcf1967d,0x5e30ba296af,0x385c5c20b4e8fcf,0x8078d49193330ac597c9a71074,0x3f9e639caac1465,0x1d5b33025f18a4b8ee3,0x3c146424c6a1853,0x86889db1136,0x280d34e659f4a321340,0xef99b4334de5da47a38dfd,0x88b0eac,0x1139,0x25f535ce6804cb5185b,0x9df8ecd9bdb30ca615cba510bb,0x4b688eb0c94,0xf21,0xc6796dc,0x2a644b587e50ea3,0x12558fbe,0x75d0ae51491,0xfb292e7,0x12a8,0x4b8e5a008c28f9e,0x352e53d49d91279,0x307051d099491ab,0x3f54643cb9f11d6223642888481021,0x4c5a8ebce028d86,0x6cf892c8e88,0x92e0e63,0x1d92360e5bdc9188f28,0x9055145927e,0x5c7ca029041,0xddd1949314057f8a69125b,0xe6b9af9,0x81cc8f51066,0x13c215e3268447b48a910f6,0x3968613cb999688,0x6afcc70966c,0x21b32bc64ee88490fd2,0x4ad880f0ee11ce533ca65c8c6d17af2e5c4eec8981116,0x1a9c307658dc7790e8a,0x13bf0df1]

private def p25 : Array ℕ := #[0x3f3676c8d9d93b9,0x393a5f34b268f18,0x8318e6e93f7,0x7eccbcb9028,0x1bac324657b8a0111a1,0x11af1fe5,0xe1a12c9,0x766cc7813da,0x28962d4c4f588f5107a,0x4352851901c9dcd38dc6c08a7e1117,0x10b1,0x32365b8c8e11047,0xfe71e992b9852388e50e73,0x1e2131d44e7c92d1043,0x508c633891010b0,0xa659074,0x1b042fd450e89da1376,0x54b48210e2b,0x6c3c88c8f12,0xa650e5c,0x57488af1115,0xddc90ce,0x363663dca96923e,0x18242c6e4f2c8d28eca,0x37946950d161921,0x434a6168c0b923a,0xc819026,0x3b90504c94b90a6,0xe389b4a35965c249908ede,0x1642,0x16c5,0x1f1e3b04745c83f8f84,0x210c2ddc44247338cc6,0xfb09bd7,0xd1d94ad,0x7b34e831bb836d46bfca2c0e6f,0x281c42547bd0b390e8c,0x1d4935bc66e8c591656,0x8b5ce8994ac,0x72d49200f5c,0x4c087d288e59034,0x3fc87af4c631845287c4f7484d8fbe,0x241544aa7978d7d8e1d,0x141e,0xfb3,0x1f493b986838b169410255a471485c0e83,0x43fa71189cf9278,0x77acb1c1206,0x9fa90a514e5266040b079c8f06,0x42547500d84,0x1509275e461c8ad0d46,0x58dcaa60ede,0x1f3236de667c9668e14,0xf47,0xd4a17952d36471c8cb90df,0x5348a3b141f28004efc99a1227,0x32ae4b308258fca,0xd2f,0x48188604abe9483226642a07d78ec7,0x15902574497884d100f,0x3b326ac0cc290ae,0x446863548380db9,0x7da4a128f1b,0x1f88]

private def p26 : Array ℕ := #[0x38ba6e04c3395c7,0x100e1dad3a045af483b8e58,0x7398b631521,0x1f323b047174b83164c,0xed41d43348a5e40bba93af,0x1e0a372a464072f8d67,0x1ace,0x7118d229027,0x46fe8c5d0ec9b90365655e0aae92ed,0x96189760f0f,0x3c225a5c7d78f76,0x8f5d037981b,0x83fcecd92a6,0xc259597,0x482a7da8dfc98e92a2a52148af0d5e,0x34a054bc7f10e91,0x11741403,0x76889bf9023,0x3f2a7548c1e14fd27ce4bf48600f14,0x1324144e,0x41a068648f58ec8,0xdc5172a,0xebe9a8e33f45300a5491cf,0x486070a8c059236,0x6004b5e104c,0x2f2654486ea0db1,0x35125358a161384,0x39425f60af990c4,0xd618e34,0x157b,0x1bbb,0x4c007560e44,0x355662ac8808fee,0x1f7d,0x13ab,0x21c4,0x217e372057848010fe2,0x27424b288438d5b,0x1ce5,0x23a23f587118a709092,0x1f66,0x242b416a4af48c490b2,0x23802ab04b5896690fe,0x73b0a1112c9,0x847ca849001,0xf4e9b26,0x43706038a3c934025a24a8094310b5,0x9710d6a16ae2b0e48286ba0ca3,0x1ab8,0x2175321c4cc0958925e,0x39aa42d08370efe,0x47587454ca7962d2ae652589848f2a,0x1ca72e084be093691cb,0x1160179f2d6848c48230dbf,0xb1f9518,0x33545cdcb581335,0x1b052e1e53b0a1410e0,0x9c7927e,0x1427,0x4b588e3d0af20192f245a54a4c148e,0xd139210,0xc089354,0x353268e48ee10c8,0x1e01347a6518b22147d24ec3f447dc8f2e]

private def p27 : Array ℕ := #[0x7b60ba513a9,0xfdc,0x18d830425c507e20eb0,0x42545cb8a160da1,0x16b6,0x353e5a68aca9057,0xa7e11a521ea3abc6e88d62,0xf891243,0x14d2,0xa1acdcd98872bf84f8c9589185,0x8ff109a0f8d,0x68a4942902b,0x7f9cd1811cf,0x33064c408e59086,0x116021e4384c5c148ae8f56,0xa14d0d29bd729de49d08e4106d,0x3b9e7308c0c158d2b1251888d00fb7,0x50547444d0913b2,0x243141503bc875c0d3e,0x4c769054da1967b2732488c8360f1f,0x355457c49b88f88,0x250535f2577c912919a,0x2839,0x10fe989230be5bbca3192a3250c46048988d07,0x67e4cd18f87,0x13c7,0xa8911b4,0xb4994d72364422c7b08f19,0x2204,0x1849,0xe9914f1,0xe5e9b96355e4ac884c0fee,0x10a994a0,0x354c56047698d8d,0x463671b4d068ff2,0x1aa5312e5e28a570e80,0xd15,0x446a7db0c471482,0x420665e87990e61,0x424a7c94b341572,0x0,0x8074a2a1207,0x4ad25d88a6b9327,0xf869450,0x1701,0x658cac513b6247846ac83d0fef,0x2e1847ac7d98f4a,0x12f01c8e32485df8af0133b,0x46967564a749311,0x4c608f5919e,0x42e87110c7695ed2af453d08510fc3,0x2a02510c9d08f68,0x0,0xa0c8cdd1100,0x232a291c4f5492a8e8a,0x18e529284ba49510d89,0x66fcb36939f,0x261a469e702cb971192,0x471e6fb4cc193dd,0x127c,0x3c325e9cb6014f8,0x426e6e48a8b12ae,0x42ee76c4cea987b30ec5dacb851104,0x5d6874e8d3e]

private def p28 : Array ℕ := #[0x1c01,0xd571aa132f4580c8ea1096,0x362453c89758fa7,0x1050999e,0x0,0x51d89f58fbc,0xd7b8f26,0xf4490f5,0x10ee,0x54f095a1127,0x4db85bc8a0d8f85,0x26153a605c8c89a8e6f,0x0,0x105f9d082abc54a4a25909c,0x8deced694da,0xd8c150b,0x0,0x27ae268c4c449631233,0x1d19,0xa8d1423,0x198a308a53508ad0e86,0x9658ebf910e,0x36d263b8c21169c,0x51329124f491c072c624a58905907a,0x19c932c25f00bb9121f,0xdb3989a2b7e54c8a05927a,0xca898692dcc5b58b151484,0x23da424871accf7991b,0x13da1d10313e5d248191007,0xb41131a,0x3db26b14b6a94ce,0x100e9f3334a66468b819601,0x1af82d305a1c8130e1a,0x1064182e,0x1cc136a25a10ac991e2,0x78149f49071,0xa400f5f,0x47e46c78b0b0ee4,0x1108192c,0xd8d0f9c,0x154d,0xc830da2,0x10fe211f3ff07c44f26971428a043e48038e7c,0x32044e749b78ce7,0x4bcc4cd486d0ed5,0x8c49037,0x7f90e1a9bec,0x4faa9a409a69185,0x8f387a30e79,0x33425be09f0908a,0x0,0x520089a902d,0x3fba6e40b7a14a3,0x18652f1253809e990ec,0x3bf07168cda8f5f,0x11e99194,0x1dc536746194b93960d29b84da09459254,0x9fb8ca5964d2b664e608dd9062,0x1be034845e74ba915e2,0x43766258ba21434,0xdcc164d,0x13eea5d640667e1cef099152e66541090e9180,0x32c64f2877a0ea9,0xd0c921c]

private def p29 : Array ℕ := #[0x450a7f7ce3b948e,0x4f185bf48ec1005,0x1ca2,0xf109b7230025dac84e0ebd,0x40da7e646e30d23,0x7bd4f780fc0,0x85e0d4519aa,0x24e536c265687420ca5,0x7dccec09056,0x7374e6c1621,0x1f603b645e48b040efe,0xc2d969626564ae090610b1,0xf6f1af0,0x50249058f41,0x44be4fc077e0ce6,0x169124ce404c7fa0e99,0x1bb631b04f8083d0fcc,0x5d3083f0ff3,0x1671,0x82e104f,0x67b4ccf16cc2b124b907840e62,0x10339b542ed4562c9bf11c4,0x130fa068370a57bc96891f8,0xdcf8f5d,0xa5a1248,0x8e4caa91166,0x8be904f0fe0,0x1b4e,0x6138a7213fe,0x85ec9a09262,0xf431910,0x1936,0x18f4259843648150f09,0xfd81ee33a4e6bf8bb49129,0xb7c1223,0xee18e8e,0xe7e16dc,0x1d983a9e732c99e8ddc,0x4b5a7f10ebe97f6,0x10b91494,0x3ce8647491a8f11,0x1b3730b857389860f6f,0x11ca9dac,0x6be8b56151d,0x7af8ef49c5c,0xdb31644276c43d082c8d57,0xb0b1346,0x80a09e0911c,0x50a89594fcb9f80394c59709a3129d,0x4e026538a7b0e41,0xa0c93fe,0x21813c2059049d910de,0x3e065ac4a22124c,0x4cbc8abcc9012de,0x7f00db7,0xfb4942927c44c7096b91ac233445747a88ec6,0xa4c9034,0xb3b92be,0x37b05ebcb53917c,0x8e51104,0x0,0x10da,0x7024d6c980e291e4cbc90e0feb,0x7684cf11986]

private def p30 : Array ℕ := #[0x1631,0xdf79638,0x8a4cedf15f6222e428c8020dd3,0x6e24be5176e,0x122d9dad,0x33ae6328a1010d5,0x6e98c4b0e8b,0x99648670e9d,0x45ca890cebb8e2b,0xfc416b2,0xd1891e7,0x12208eb6,0x2c74546c8330eab,0x13f62104,0x10ed8f47,0x47f655789b9911a,0x240a2c7254609818f2a,0x9768f061221,0x7f0ca28940d,0x9560c9d1346,0x1d2a2f3c5084980105a,0xead97c52be6513c9b010a8,0x171a2d1a59b8a641062,0x11a01615,0x2df0450485b0e42,0x5dfc9af1237,0x5548a3a8e4a,0x72eccaf1582,0x60f8a700f29,0x17f32ace51a08670eb1,0x110c9474,0x2171365c5d18acc136a,0x7350de619bb2e20589892e9041,0x5968aed9143,0x8004fcc9192,0x1ed2,0x14f8,0x4a007d4cf979961,0x72988d58f20,0x7adcca313b3,0x8770bd18d78,0xc4e9035,0x879ce5b1a8e,0x24e92cf8545c8cd9096,0x12091272,0x79c0b4293f6,0x8320d4f1813,0x8558fcb97342b16531097f8f8a,0x142b,0x242638b047787a28f40,0x0,0x45ac75fca4193732558476077b0d72,0x124292ef,0x380a67009230f35,0xbcb14ce,0x2320,0x14049fc833e25698a5d943a,0x4f2899b4ec49ac52f505db89a90d1d,0x49145968abf1264,0x257d357c5bfcb2b0f71,0x127214ba,0x4af87748e579bc4315a5968aab1103,0x4bc6572ca211144,0x11b297af287c4cc497d0edd]

private def p31 : Array ℕ := #[0x73c4c9c12a2,0x627ca211004,0x11e593b3,0x3f06565c88c90e2,0x1ad9301c5c8084a0d93,0x0,0xece,0x3904640096c0f94,0xafb0d6c,0x16e92cfc513486e0f2c,0x1de8,0x69a8c08179f29ec430082b8d7c,0x22da40a26de4d4d1239,0xab48e40,0x1013,0xac392de,0x4c047f88e961961,0x11de20ab304e5858ae794a726a24c1891c9208,0x5e84a9810b9,0x26e22dc04b7495f9190,0x47d46ceca9b1522,0xf49960f276e4a3c7f80f29,0x35a854bca1b131a,0xcbe97d729904e609460e18,0x11ca,0x0,0x2e4c508898b921e,0x3c306a6ccbd1180,0xe369722,0x1a65,0xc8718c42a1c499c8b20fde,0x1c0034aa5904a2c137e,0xd2a950a,0x6f30a620ede,0x8cd4b620f4c,0x1bfe307a568ca6b9429,0x4dac6b88a958f55,0x1aee33686518b7490e3,0x211d,0x101a99e6,0x38aa6ed4c6517bd262646cc8440d3d,0x6358b9714d125f842ac7c20de2,0xa5a914b,0x7874db90dfe,0x4b527f6cad28f9b,0x874c997921521c842ec7498e85,0xc8511bb,0x142b135a,0x23913e8e770c81e0f15,0xa1850841eae36a25e80a0693a7,0x73d88860e25,0x263e,0x8d00e9797b1,0x9d09324a1183d1a76308fa918f,0x93d8d6f0f9f,0x1aa5335e62a8b488e7e,0xc2c0d7c,0x94a8e3a90a2,0x3c4a7250d7e9147,0x32d26234b4912ce,0xbb492d5,0x1b48,0x346c6394bf817ad2c7458889ac10b3,0x1ab433765d44a4e0ff4]

private def p32 : Array ℕ := #[0x2403,0x384a64c0b7c1119,0xc0f15d8,0xc57189c2f465d409420ff9,0x465287acf939bd036623c687378d63,0x2f7c5380a160f01,0x1071942d,0x323849e48028efa,0x46228444c2a10aa,0x2bea569890a1191,0xbae14e7242a3e287c30e5f,0x444e71c0b8713b7,0xe92,0x0,0xfbd156f,0x3e047298a7b119f,0x1756,0x5e30b8310ec,0x20e43ac4545c9fb0cc6,0x6a38a8c1123,0x153e,0x8480ed4,0x13379c01335a5448a5c92ff,0xfed9300,0x672ccc01697,0x3c3652f0a560ef5,0x655c97d100c,0x86d4db79a2a,0x7224bb4166a,0x700cd72199425484a508c38eab,0x5cfcb1711d6,0x3f3a65a4c2212ed,0xb4d1377,0x1ac633e26644bbe0f6f,0x2858415c47b47df0d4f,0xb67962c,0x1146a0df3ecc457c7e48ed4,0x216d3b1e6e20c571264,0x67e087f0fd5,0x3c567158a5b8f87,0x1ec7,0x3a7c6ddccb816c9264245f88bd904c,0x210c3d6e6d44d5197e021f83f507730cfd,0xa8f8e75,0x1bdc36e240447f50fbd,0x6c987b30efe,0x93110301ef43b7864e4bef927f,0x88bc9db8f0c,0x22de3b50749ca2e1333,0x4c449450ce6,0xbf093bc,0x201730fe60449f910f4,0x509a66a4af51244,0x3f08773487c9072,0x8e810bd,0x1a2e3110563c8ed0cab,0x98d529417912d5454749e91278,0xeb61bb5,0xcdd,0x47525278a2b1377,0x11881492,0xb0c933f,0x0,0x9e8906293c2]

private def p33 : Array ℕ := #[0xcac0df9,0x1401,0x47e87430ca413e7,0x778c8ef0f39,0x106c90ef,0x10091c9c2e5a45d48900eea,0xa300fc49730,0x6f2c8048e48,0x8a7ce830ed7,0x7a60d4219322e1a5af4a8a8f08,0xf0e9dca23f6415c7f98f68,0x10d5a03938f64c8894a916e,0x2087,0x275d427a53d4980127d,0x37644e1c71f8ddb,0x7e4c8ad107d,0x31866238ab312eb,0x4a8a8ae914b188f2c0843a08328d68,0x4fcc4fec9af116f,0x2a1841f07978e08,0x4d3890710d3,0x4fb098c0e65,0x436249888f19146,0x71acdd08e94,0x9b80f030ff6,0x0,0x10841b372f765e74b9a9095,0x1e5f315c54b49e1122b,0x1bee357e55389988f90,0x809cd4d9979,0x2b465614a4b0e7d,0xef79d112d2c546c98a9013,0x129d,0x783ccba1686,0xef8127e,0x3d1c6be49819172,0x42bc7ee0eaf190e32144d5c8b010cc,0x51b88f19033,0xff18ed3,0xf5a,0x1f463b4057a47a40eb4,0x1046946d,0x1dcb301a58c0a4512ec,0x69949cf10d6,0x1f28,0x482288d8afc8e7d,0x280144ea6cc4ba70f5a,0x9311186,0x43e25fd4b631147,0x83b0b2715c1,0x373264649311124,0x23f244ac87ac8e98e8a,0x2cfe5780aee8fdf,0x256e486c7964c7c9436,0x660492b104a,0x8e850ed203e3fa64c488938fbb,0x1360,0x221e38825b84ac39416,0x0,0x228a43125e54b4b10fa,0x74e8c451508,0xc0f11fe,0x3e0461509788eff,0x63c8a3f1371]

private def p34 : Array ℕ := #[0x88bcb3913a7,0xf711781,0x1cea,0x6c30b6d1159,0x13c699b930085ebc9a59248,0xab49258,0x347850bc7870e41,0x0,0x95d5175206e3b965e849741157,0xd30913e,0x6090ad99217,0x542c7910ec8,0x1f3221a041b87ae8f3f,0x285641546734c248eff,0x9cd90c9,0x1a642aa2459c874102a,0xac10f3e,0x61d4bda92ed,0x9acd2641f1131f24d308d30eb1,0x2cda53307a78ed0,0x5698abb12cb,0x5974a2a9315,0x926cbea1157226843308280f8e,0xa2a4f9e9bda310651549660d3e,0x300c4e3888190df,0x116f10fd,0x387e5bd8ae795bc28c44bc479f8ceb,0x7494d6d9331,0x15ee,0x6174be00ffa,0x8b94b7c94de,0xb381119,0xc15177a,0x86c4ed793fd,0x8334eed9019,0x6b80d019259,0x1612,0x11739f993e107074dcb9b2e29ee4b6889190a9,0x48d27440d5b1824,0x645cab19041,0x1013,0x246a39e06458c7c0faa,0x128422513ec46650cbe9059,0x83f8b7f934b,0x6eb8b569404,0x11291084,0x8bc0c800e41,0x48348f1cc4e131d,0xd7398892ae252548f610df,0xd821966,0x837cba80f33,0x2f6c58f89fc0f60,0xc67964426b2429083f8ec7,0x31d85d3897711a6,0xf63982d2a7051407b78d21,0xfe09426,0x239b38765884a6b14b627d64d609058e8c,0x26d72f3c4e0c87810d6,0x0,0x39d647a081a8fbc,0xd11999c28124df093f90c6,0xd1517562b0c4de48b590d5,0xa150bd0926b,0x7e80da4]

private def p35 : Array ℕ := #[0x7004bc21067,0x1e84,0x7388bba1589,0x6e08d2d9177,0x19e9,0xe36112b,0x26ec35f0559c81b8f18,0x87a4f491cec372465a8cae11b2,0x0,0x7cf0f13,0x17d3,0x89dcf3f197a318460248608f9a,0xdf18e3d,0xac4137d,0x205c,0x38cc5aa875b8d5d,0x5ddca3b108a,0x42d062449b80f04,0xc29959c,0x13a61236,0x9dad39214b428984c3892f0e72,0x4a888cd0f7f,0xb1d9384,0xadc11f0,0x4a1878bc91a11b1,0x258b3ee66db8a9594fc,0x3962665cae4954a,0x37e058009d00fd8,0x397868ccc2f10bf,0x11b99d5b35a058209720eeb,0x6b3cca3177f,0x1a0833b05df4bac93e8,0xd5216da,0x8ae4d6e19d12fc856e4a591227,0x6f64b9711a0,0x20cc38d0681cce217482aca55049f3929a,0xb3a12da,0x41427b98c62100f,0x0,0xbf796f7,0x358a61c8a2e10c2,0x91549911131,0x215a,0x43ba7610e460e4e,0xbce965a,0x223d42607594892910a,0x1f42,0x6d9cd2f93bd,0x92111b51f902c58561496092b3,0x7c609a89109,0x440c713cce28eb8,0x219140d45e188d2916b,0x589c84d8fca,0x3ef45580a5d9139,0x7b849081009,0x1f792b8256f48050f53,0xde6,0x3ac45f947ea0f28,0x5bb8b491335,0x9320b7c929c,0x0,0x3d4e6b28c870d10,0xd5018e529ac51e8962911d,0xce914e1]

private def p36 : Array ℕ := #[0x1c41,0x1c8f31645f90b3f9394,0x8d94b668e85,0x6a0cbdd107b,0xbf2974f,0x1cce2e7a519c8da906f,0x429a7b08d991497,0x5b849498f66,0x444254dc88a0f83,0x66a4ba68f9d,0x7828d0a126a,0x3b7248908098d4e,0x45cc7a4cc398f2d,0x45d0837ca9a90dd,0x28634a187d54df91052,0x4cf48060f14,0xe3d9a672c3053448ad8e33,0x2a0e4de88ea0ec5,0x4c968bd0ffa1d3d,0x1ee2,0xa0013d2228e448c8350f43,0x92f0ea5,0x17bf2cd454c49471251,0x8014cfc1462,0x1a9626904c2c7858d7a,0xb90103e,0x514898c9076,0x6620c6c15c92ada492c7608d4d,0x17de26cc450889810c1,0x396a7294afd8e26,0x37bc6f1883a8f28,0x5dc09d89355,0x70ecdd3966d,0x46564f8c98f0f26,0x1e3e335c61a4b2910bf,0x9024ca01739,0xe1b195e,0x21133bf26dbc8830d0e,0xb0c0ea7,0x423c7550b941521,0x79788841102,0x894c9438e65,0x203e3cc47708d3091d0,0xd9e1095,0xe230eea,0x101d9008,0x1e693c4c74f4dd518492f1c463c8530fb8,0x2166427e45f47840e7d,0x3d2464449ce90c3,0x77ccca1168e29444eb08ed1036,0x11ff1255,0xf939cd4,0x8f7ca7d147a,0x7a64a3b1366251444687a28e1e,0x43cc8364b5b11b7,0x1545,0x438e66ecc68178328664b8893111aa,0x390245387a98e50,0x26e43d827800e3294bb,0x5c54b22132d,0x17b32b5655ac90d90ab,0xe3b188a,0x97cd2661c3737d06e00ae692a3,0x6184a1611bb]

private def p37 : Array ℕ := #[0x13c7,0xd9d1672,0x419a72c8d0f95d5,0xa9e0fa3,0x770c9c51159,0x129e1af4,0x316e52889de92da,0x22bb41a0540487f0f54,0x9c49275,0x6fa89e0917e,0x0,0x20a33a7a46248558efb,0x3b6e6b84d4292db22e241748090f14,0x86b08d48d0e,0x85e8fcb,0x611c8350e93,0x10361b9f29f04d488618f0f,0x941d0e51f94,0x27904f089be8ea5,0xf769d48,0x13ac9baf25c049e089d0cf7,0x113616ac2864509c9aa8f39,0x66dcb431165,0x8bd4e6a9b30,0x4a8291b4961122c,0x8edcc4b17ab2928490490d113d,0x2f3e5cd8b0794b0269a3b887658d2b,0x142c,0x8954f4598d82a3e4d0c84f9014,0x290c4f408661029,0x207235b8547889a8e4e,0x10881b6a2f1856a4ac291fa,0x2d8057b09fa9307,0xd1f8eb4,0xa288f2d18c4,0x7be0d9a173b2ae8539c9b69267,0xfe796bf29404f5096391dd,0x16ef,0x19cf,0x115aa22139ce548c8a4104f,0x3dbe7b04d2e90af,0x80a0a6b914e,0xe59,0x22b0413a8024e299acf,0x43d26f24ddd11de,0x3f46724893e11fd,0xed113a6,0x104c1a3b,0x3fa26c9c88e90df,0x69e8c0a95a4,0xb5d918e,0x55907bf8e73,0x2716321e5a109360d79,0x11db9e08301257f49c60e53,0xac10faf,0x128617372ac645ec8279016,0x12369854,0x10cf9e3b37e057c49a30d54,0x63ac9b51355,0x117a19892a4a4d2c9140dfe,0x8954ef89af035345e68b1e0de4,0x1d30,0x12ab,0x406a6370ace9010]

private def p38 : Array ℕ := #[0x22fb457a58ecac114ca,0x363054b47b40f36,0x60688788f85,0x4f8e93f100e9e1d312a558096b8db6,0xd9812b2,0x59e098a8d1e,0x1fc63db661b48618ed9,0x8b90a2d90bf,0xc8c10a1,0x8dcd19610bc,0x1dae39866ed8a788eab,0x90f4e2d9243,0xa4c1260,0x42286d2cd1b8ff4,0xdbd999e,0x444a512c6e78d9d,0x22643e4e5fe08699048,0xb4092a2,0x8374cb1980328824a6c90810aa,0x3b0a5facb6b968c,0x2442409857808dc1132,0x13e112e2,0xf60987b2e6c5b90af5935d245242e88418d2e,0x2bf05260a3a1376,0x4d408098e93,0x15a9,0x1ca929984f5c9ca1221,0x5ed0ad1151928e64f809b89083,0x97f8e14,0xb638d00,0x10d51307,0x4e867e649c50e6b,0xf881b0e353667bcc4a17b7,0x39124e94986926b,0xcb69754,0x28cf2e325b7cadc0cd4,0x73e0d2518832fae59f09ea902d,0x7860dd29b9834e25ebca64118d,0x142f,0x3c1c615ca8094c7,0x10ff20b938e460c8a970f2e,0x7000d6392b0,0x6fb8db090c3,0x1d3935d2676c8b40fbe,0x1ea12e804c587e70f96,0x121e,0x19492b1643f883e0fdd,0x12ac9b212f864bd87a80f1c,0xd6c8d7e,0x1cc7,0x2e74565087c8ee6,0x468288d086f0f4f,0xc6091b4,0xd57951c,0x13c9a50a416a4d449438ee1,0x8070b088d44,0x264a49447ce0f7d,0x16cb,0x95ecee89215,0xfc49cfe,0x38ee4a048868f66,0x58b4b149502,0x8628ed89452,0x49a26b98d0912b6]

private def p39 : Array ℕ := #[0x496a781ca1c910c,0xd8e1411,0xfb91ce73732671491d0ce5,0x1235a11434245fe8a2f109e,0x229d37de63fcbc79221,0x1a43324a4ac09100f08,0x7514cc3968a,0x11299efc396a6ff09e51246,0x5f0cabb9056,0x7a50b869008,0x0,0x6a7493911b2,0x1ec5381a663cc871398,0x38f864608350f50,0x4f2090c0f73,0x1f9228cc424882d0f1a,0xac811d1,0x90a11531b6b27cc4a007b70e52,0x45aa62f4c569203,0xd8917ce,0x10e29378,0x654cc2194d8,0x417a53d09538f26,0x9684c7d174d2b6c55dc92d103d,0xfd697a7,0x183e,0x12dc244e423c7490d0e,0x8e24bd615352516414c7d48f01,0x6570c0f1704,0x16fd,0xdcd100f,0x44287390d3519ca331a5ce0b46961a2b2854ac8318cd7,0x1744,0x1314,0xd769a5a,0x2f6451d498992f5,0xeb71d41,0x1cfb2e1a546495210fc,0xd0219fb31aa56ac8550f1e,0x1862,0x1b29,0x3fce6b8c9208e64,0x94f8fd41c3235424d389430e92,0x1efd3ca272acc8b1501,0x1035114d,0x3d42773c81d9029,0x7aa4da09a1a31125bfcb519136,0x22ec27164ba48238e4e,0x89e90a08f9a,0x0,0xecc163829ce522c92e101e,0x8350c291788,0x1f29,0x0,0x1f963c7a50809d1131c,0x9df0d231153,0x9ad4be19680,0x7038b411560,0x9c490afa1442bfc57248c5107d,0x1f3b,0x42526e58ad5900b,0x67d8aaf955b,0x27cc4ec47e48e65,0xb0b0d59]

private def p40 : Array ℕ := #[0x3a8a65f8ca295ba29ea530c7b20f3e,0xd2a96e92b1e4d649a38f26,0x0,0x0,0x394e6cb495591d0,0x1c7430c04ddc95f9100,0x3ba44c6890b9112,0xbc30f85,0x76d8d4799bb,0x25ec46c278748538ee8,0x47d079d0b8c0e73,0x22693ef26d94ab7128e,0x417a7dacbd19250,0x8efd0a49235,0x21682a0047607588e49,0xf1e9d6137e25e8c94110b8,0x7a94ea99038,0x434e6a4ca70101d,0x492460b0ac78fd8,0x7e20e1294b8,0x1f92272847e082b8f47,0x2bda4b208fa116e,0xbf393d8,0xeb81005,0x75e8a66143d281e4d0c8be10ef,0xa90140527aa4b1c8bd0ecf,0x4b6e4df08e010d7,0xa6c93ce,0x7af4912912b,0x6b9cd649665,0xe181798,0x9608d18,0x1eb8394a60e87990e2f,0x17c2,0x19052c465600a39926f,0x1e98,0x7280e2a9622,0x110a1bda2e5e5a2497a0d25,0x511c76c8cf596ed293c502c92d919a,0x1c80,0x0,0x463c7ff0a8b9010,0x267641a67a04dcd198d2fa650288148f82,0x8c50f94,0x133f,0x81fd03a945c,0x29c040907998f2a,0xf72,0x8574c05915d,0x40c879749220fba,0xfc80f25,0x1a4a2f8251a88f10eb3,0x8d2908f,0x20133e067b1492190f6,0x9608ebc16c1,0xc1916a8,0x2e6c5274a311151,0x1738,0x7b30a5492ab,0x8bfca4811e1,0xb988f39,0x4c206658a901480,0x72d0bf61093,0x1db22d8e4fcc94390e2]

private def p41 : Array ℕ := #[0x12d7,0x13df23f830085df886f0fa8,0x373c5d4cb34162b,0x7094b478eca,0x601ca088f37,0x272a4b4c600ca6f92e8,0x13489289,0x1ce5,0x338257bc94a0d1f,0x1289204a3ad063b8af594de,0x140c,0x3f5c520c7cc0f04,0xcf8907c,0xcca12c6,0x47d08d890a6,0x1218192a,0x2778448483d8f2e,0xbbe10f4,0x78c8e8e,0x22183c3a6258c159081,0x1208,0x66f4b519678270a4b547d88edc,0x18fc,0x23cd2d644d707f68e69,0x2b064c848e00ff0,0x2ca4522c99e916d,0xb72113c,0x4f989319037,0x17e82dba4dac9331109,0x101b9e06311a50e899e9136,0xb67935b,0xbfb17692c8452e486b104b,0xdcd19412dc2578cae8117e,0x26112ea259d48928f1e,0x0,0x1551,0x216141b66608b9495cf29924f2c9de0f66,0x1539,0x18cf,0x14a9,0x1f493c7869c48d2118b,0x0,0xb5b917a,0x75e4e4e13cf2522422c7e68f59,0x709082e8f1a,0x16d1,0x723cb6c0e77,0x11999b61312c4a408db8e73,0x46a46e449d80e45,0x24fb3c9a6a107448d15,0x69dccb514c026c04b3491a910a,0x337259f88cf905a,0x4f009be506c9662,0x11719b5a30d85c348891041,0xc4c1752239c46c08a40fa8,0x17d72f424a1c7c38e31,0x4dbc9384b1a161a,0x19422d6e541c92f0e29,0x54b478a8ea9,0xca695bf,0x24c6317a57f8a0e1413258246e87e90e5c,0x9e58f39,0xf561b0432bc5f0098a8d87,0x7ce4a7894ad]

private def p42 : Array ℕ := #[0x6768b5293e6,0x6d70d66983e2fe8469c8158fa0,0x681492d9148,0x9b5cf968e20,0x6e68b5a9459,0x6c588ab0e13,0x242c3a8269b4a411043,0xe7a996b,0xb111241,0x44307734e3098fe,0x12d8221436526154aa2116e,0x35ba591887e0eaf,0x1108a06b28144d54909917f,0x40006ed4d2d9a49,0x8e60df715ac,0xe348ee4,0x38ca4ed0907113d,0x509898611b2,0x1a01,0xbd111a8,0x51506500a29919c226640307568d4a,0x0,0x4b5493c8f1c,0x5bd47418e4e,0x2e3848ec89b0f1b,0x1593,0xf88190329984c5485e9061,0xc5994dd,0x229f406e58ac8150e73,0x93a49e5937b,0x7c70e7c16eb,0xc1d166a,0xa070f0f9b0528264f3099b0e12,0x1324,0x6cb4d549a6031485c64a2792e6,0x3f9059a4b1112ab,0x88f0f93,0xea49d1c,0x6454c241750,0x3b606d04cd01451,0x1cef34f45e7ca2d1011,0x6cc4cf8949a,0x3ce454e0a9210af,0x38926e78d229929,0x238430c4613cb27139a,0x5f649440f61,0x844c9861081,0x118d20eb3ace68c4c029206,0x6e94b1b9182,0x3c0674c489a0ec3,0x9288de0,0x1ed337d857b47f70f6e,0xe7f198d255248788df0f2f,0x8e110cb,0x10ed990a29da465c8be1039,0x14bf,0x99c4d731596278a42447d38e99,0x95051ee20f1367462bcc4612d9,0x39f05bc8b048ec7,0x14be,0xbc7137e,0x8710f891dcc337c5f08b4b8f05,0x1a252cde551c9f88caf,0x1ff02a4e4c809530f9d]

private def p43 : Array ℕ := #[0x1b8131b04df49351176,0x39f46f6c72c0ced,0x7f1ca2b932f,0x1d70327653589879108,0x1a4532d25b00ad98e8a,0xfec1e3a,0x96cced79a49,0x2f8c5c8ca1a12be,0x21d63d7060b49cd90c0,0x7700e1117c2,0x47366c14c9211f5,0x1d4d2b5c481083f105e,0x3f7c7280d7a948d,0x15aa24ea43508449017,0xff28fdd,0x21bf3c9262ec7f60f84,0x1f7831ba44cc8709061,0x251d236c41747fa8e71,0x42ae7accee69cc0,0x4dca70c4c5d13a0,0x835506195a2296e4da881a0e49,0x235828844c6c7cf0ddd,0x6aa0c6c139c,0x499a5a8891591eb2310431083d9045,0x3d7a6a808c91152,0x428081ecc2e922a,0x3c3868eca4c12b5252246d08c20edb,0x16862ce8404c7318da2,0x6220b0a1151,0x798c86e0fb5,0x1c043080511c9401079,0x7658e6d959528dc46b08090ec5,0xe2c,0x6144b6d8ec4,0xa234f96922f,0xdbf10e8,0xd27994a,0x7594be896da28264f607d40d65,0x1d1538d86b40a6f113d,0xf6292d5,0x6678b990f88,0x3d7c764ca6111c0,0x10401c1b,0x1833,0x23962f0c437c84a0e89,0x1f8f3b627298dbd8d59,0x90a8d659798,0x1ad42c364e4078c8eb3,0x219042fc7c1cd8a0ec7,0x100e,0x22183f465678ac0116c,0x7b70c5e13f4,0x3ef0794ccdd18fc,0x4f1a8ec4cc316fb,0x20002d2a4e189188f34,0x96f8bfe17a6246640a88130eff,0x247d34e45eb8a2b8ea0,0x4aea538ca078fb7,0x9df07780d1c,0x8a650039190,0x11329d462b2c49f091f91d3,0x17f62c4c47dc81b8e2d,0x30585e348c60fe3,0x42c05c2c9910e4e]

private def p44 : Array ℕ := #[0xddb1b2e2b704e108438eae,0x2bf257787a30e1f,0x7ba0dcb,0xf04110a,0x283e40706c009d01285,0x1a6b,0x7b9cc900d95,0x6fc0cfb9315,0x112aa0af3c406804a4f1257,0xe63,0x66247e50f8d,0xbef9504,0x101e9e97271a4ae8929103f,0x72e4a8793fc,0xdb31a91,0x10a712ec,0x81d0fee,0x232d42fe7e78daf93f025ee47908348f74,0x8834e14194e292a4c108d21024,0x131e,0x0,0xfb39d8634445ae08ec0d86,0x283941be6840a60135924fa486c87610a5,0x7d5c88610ac,0xb6b8f15,0x12969c11281e475c89a908a,0x98851559141,0x3838530c8c20e94,0x2675332a5860a2b90b1,0x8c54b3c91f7,0x7470b9f132a,0xd0214c2,0x9ee8cc098b131485df47eb8e99,0x125f,0xa931112,0xa0fcc8c12aa,0x7cecbb4962f293c448074c0d4b,0xfad18fa,0x168c,0xc2115f3,0x314c54f8a0b9286,0x1732,0x5d88a3a0e79,0x0,0x8594f2593df,0x11731b58,0x55288140d0e,0x9250ed61487,0x202938666cf0c1d11c7,0x85e50671ac43280481880d8ec9,0x20b2263a47007c50f44,0x4052477c83f8f5d,0x4640843cda090b5,0xc560fee,0x392a6828ac98fa8,0x220040207e38f58,0x4f0899a920e,0x1013,0x10ee97f22e3c4e809bd8fb7,0x4be480d0d899452,0x31fa57588fd111d,0x1963,0x23363c405a90a831188,0x1e1c31f6526c9a992c6236e467c8a60d76]

private def p45 : Array ℕ := #[0x2dca58c49df111c,0x10b71396,0x9520e04166329184ee093a8f05,0x4c0894190ae,0x1de5394061c4a0c9115,0x7a98b571395,0x137d91a0,0x10d41bd7,0x1a88329c5264a0c0efd,0x7238daf95ee27a246808be905b,0x1172,0x0,0x1e8f3b485fb4b9b0f8c,0x95849920e43,0xcc7919b,0x1b18,0x1ca534fe53ec8f20e8d,0x8d249b29200,0x1078977725063e0c79c0e0c,0x4a2264007b98f1d,0x33004b8c8eb1095,0x90908a68fe8,0x0,0xc5697352cd054a882b8eee,0x61788bb0fbe,0xfe41214,0x1258999832485a6491b9039,0x8c5505c17ee2a3a5350a281358,0x209c3a645d249811020,0x275931ee6254bb311e7,0x218c2f005984afc901f,0x1a7a268e4af08a0112c,0x11459e8436346144bd7953129cc4dd89398e08,0x4a8259f4b151457,0x55b8a8713e1,0x4e70746c97b0f14,0x40e673ccb7b96392b2e457882d8f4d,0xbd6923f,0xd059222,0x12901d76,0x4d8a6b6cbfa0d35,0x376a64a8c831595,0x64909231208,0x778ce449512,0x0,0x113c97122ddc511c7e68e67,0x7af0c109494,0x69c4c8012fa,0xed60f34,0xc52122f,0xe5216092794436c7470e5f,0x533c93b8fae,0xdca138e,0x238a3cd64e208b38ffb,0x360265287618d60,0x4e4c95b905f,0x2b56550ca028fc2,0x8b80df0,0x63a4b990e72,0x13c4a1bb3bf65944900917b,0x47667c98efe132b21944194814101b,0x1622,0x1641,0x2571424e7e8cb868edc]

private def p46 : Array ℕ := #[0x411c6554ab611b6,0x106e977e,0x0,0x7c3cc3a116c,0x1fdd,0x4cea6e00c53117f,0x424a7dd4dc79819,0xeaf9c77357668e0bcb166f2cb853f49c88d8b,0x9fa0ee293d1,0xe6e968e,0x18fd2e505804a57928a,0xd2f957e,0x9740e9411b9,0x6b14c0d1228,0x11288e7d,0x79ecd491362,0x6c40bfb92f9,0xc4714402562487087210e3,0x101c93be,0x4a128d8ced81b5630f445288278d3a,0x66789d510e1,0xecc,0x1d4628b247948d810da,0x1278a49545e268d09450e37,0x5e18b8f1192,0x595cae994a4,0x2b2e3f807e68f98,0xb5a1072,0x6b348550edd,0x163c2c224a308bf90cb,0xdd2137f,0x17f0,0xa219290196c311c5b78a1d9000,0x1f9e2dc84fe47b38ea6,0x6e5ccdc998c,0x6334aec136d,0x2cec5688a631223,0xec31cdb366a636cbbb169929164fe076a0c8e,0x13bb99c1,0x6eacdb01155,0x3b1672909c510d5,0x1ac334b66474aaf1166,0x8e54fdc9d4f38145ea4ac70d52,0x32905f609c50e69,0x6a3078d8ebd,0x20853ebc59e89db105f,0x217d40f26c2c9b09176,0x110a,0x1c0f,0x1e6d339e47508cf0e47,0x8e59149,0x12369434,0x7dbcec61d6824a440907950d50,0xfbc,0x83ac7d98e10,0x0,0x4db68c5cf8f1d5736a062a48b0903a,0x4f648bb0e418edd,0x357c58a09bf8dee,0x20fc35de55648f891e3,0xe831402,0x106a1817,0x193128204e6c8b3905a,0xd3f963c2a2648388790fcb]

private def p47 : Array ℕ := #[0x9fb0a35145d,0x1dac2de453b07ca8edb,0x247534be574880f8e42,0x247630ce5fbca1212fb,0x7eb4eab1252,0x3184536896a1118,0x112e9f353b0e72e8e071a6832c04ee88db0dd5,0xa055384225e3fa668dcc1810b1,0x7654e9696a0,0x7198c7f0f00,0x9624db78f9e,0x24f039ce607cb0c10c8,0x5fe4a440f3f,0x0,0x22a5426a6ddca9b92c7,0x1631,0x216c3a106990af09487,0x113e9bfa2556488088210ff,0x41b27c74caf90af,0xa0c8f32,0x8248d38,0x3dd449608498eec,0x49ea3f487da8e92,0xf730d1a,0x1aba,0x48dc8339040,0x45ba88650e81e5b2f8854089e991c5,0x1273,0x18a22a5451749508ce3,0x101f,0x3f707570ad9133a,0x6030873105b,0x9891245,0x75b497b8ecf,0x74b8b76139a,0xcac13ee,0xb2e908f,0x70c4a210e86,0x8710ec09b16350a5b3083a0d97,0x7f98b1991d6,0x12b41c31,0x1d17,0x1f47335c61b4ad114b4,0x3b9c6d00c4e9511,0xe3d9a72,0x73848360e16,0xe97938a,0x480a7794d02147d,0xfcb9bd836f86168a0c93d2,0xad20ebc,0x103714e3,0x21ed3e7c54dc9560f32,0x4ccc8dd1006,0x4de68b0491c91b4,0x472c75d89658eb6,0x10a81e3f27544c2884a0fcd,0xdee,0x24db33da414c8108d1d,0x238842fc6ab896512b6,0x709c87910a0,0x61a09640d65,0x5c44aeb9338225842848100ed3,0x6258ad38fd9,0x23d1]

private def p48 : Array ℕ := #[0xfc10fa3,0x4270470c8900f14,0x42d26f4cd008f45,0x617c99712f1,0x9d38d4c1502,0x3e406cd89280fab,0x1f5133765fa4b228d61,0x44587db0e8b,0x0,0x12b8,0x48d465d4c3b12bf,0xf8d1115,0x6d509c31132,0x41c468d0b868fa7,0x5978aa890a7,0x481e8e9cad0115f,0x45c073009fb12d5,0xf6512f4,0x46c27a64a4e9339,0x431e4e209348f47,0x20c8,0x97a88d410ee,0x10a49285,0x41bc6c048d09116,0x479489a8efe,0x8f48e141680,0x6a4cb7590a8,0x7b18c74982e228c436084a0f89,0x136fa56445145c347e68f1d,0x7cc8c1c95b028d050f4a1293db,0xcf1144c,0x0,0x11a61a2831225ae8a668edb,0x14499621,0x1136,0x5d58a550d1d,0x2cf25610aa093ce,0x99eccda1230,0x34c65d80a560d55,0x6630aad8ead,0x136c,0x5e70b211018,0x417a7f48e5d9a7332c85520a8891ba,0x39ae5c24aa91343,0xc808f9b,0x8d9900d,0x3d4a76e8e569bda30a057a097c8fa2,0x10b69d52357e59d4a78933a,0x8e44aee103a,0x1fbb3dce6cb8d0211f9,0x1a95,0xaa1145d,0x11ada17942e074389818e22,0x7258d021315,0xd7b93e0,0x149a,0x10a19c1e35ec5338914918a,0x4dd095449bd90fd,0xc6f91c8,0xa108eb2,0x340c639c93b910a,0x49a08fc08b18fd9,0x27ca4b4e6890b23948b,0x28d051889048fad]

private def p49 : Array ℕ := #[0x154f,0xa1353fc21d8328864c0bdf1318,0x12d922a130185348a1793fe,0x1ee2,0x2d344f089c31337,0x172c2e304d889660f01,0x34b2612ca1712ba,0xe651a3f2fac5abc80a0dcb,0xfb5958e29985208a1b0f81,0x56fc85a0ce9,0x1526,0x211236f86538adf155c,0x43607028c9b1625243c3a486b48d01,0x798cddf93a7,0x0,0x1efa35a46590a2e90b5,0x3f3060dca06908d,0x15e4,0x5e3c86a0ef7,0xc5d17ac,0xec38e75,0x1466212839b05c84a4b0ec0,0x81c8d9e157727244bb08f81015,0x1594,0xdb79575,0x38d266ccb09927e,0x102198e32e7a4df8950929d24ac45e88970fd8,0xe8c15c9,0xbb40d5d,0x111e17c2,0x2d9654948b3103e,0x3600655cbad93b1,0xaa80f13,0x274e2e4851bc98611ea,0xf541603,0xcdd93ad,0x12d61a9f,0x94d8ec61257,0x7240b760ddc,0x26ec414455548ca8dd3,0x4728726cc4396dc,0xf489b77367460e87420e5a,0x1dd0,0xf451cf337765778a60933d,0x14c4,0x6c98caf9622,0x1bb8,0x6798cd198ba2d8c51449e312a9,0x82f4e821cbc37625a48a039377,0xd07990e,0x52fc9878f83,0x7dec8b19011,0x1aa42d0e53ec8f7915f,0x4a3e718883b9065,0x479866d097d0fb6,0x409c758ce2b0f4b,0x4c6a81f8a3792e3,0x349454e09800e98,0x43686b5c871102e,0x347c65f4c610d93,0x483a8c40fa29e66,0xc9a90e8,0x6c50bf98e16,0x217031465d94958114a]

private def p50 : Array ℕ := #[0x41f05ddca988d38,0x1bf3,0x50c463f0b5b8e96,0xfb09dbb355860bcbc2170d2d1645687678dce,0x1319,0x9f811e9,0xc0111ea,0xea49ba32e1055b0a1a0f5e,0xf1c0e67,0xf06,0xf791af22ece5a889bf90eb,0xd1e0d46,0x80e4e101aee,0x6aa0c9a0cee,0x3a527368a22937d,0x1e21341a60909e60fdb,0x13c4,0x1f9831205c708991065,0x70e0d88922d,0x7f289f18f45,0x4b2a88e4f5718f7318a4e5488d903e,0x744878d0e4d,0x172f,0x48024f8897a1163,0x2021371264b4b56917d20bc3fd87818e26,0x3fd4507c9329036,0x7cd0a8b9413,0xb4691ca,0x2e2a467c87e8f0b,0x26ec426a77489038e1e,0x141690f4,0xdf79475,0x13c89c8d2dce44988810ee5,0x9350f8e9652,0x106115bc,0x33ae5778ad91327,0xf1e1a752d624a248428de4,0x1b9f36985f80b43101d,0x10bd126c,0x1e7138ec4f1888790eb,0x7678e121864,0xa370f3b,0x3d925d3486f9054,0xe9a8ed3,0x370c6ac8be8164c,0x3e287598ba30ecc,0x1e023778603ca9a8eeb,0x3b0e4f007690d85,0x9f3d285a1b4313456e0a7f1347,0x1b4e,0x15f725803ea07a00cd3,0xd9f11af,0x11799fd93f387270973112f,0xdc517f8,0x1f343a806b2cc9190a8,0x1609,0x4112519c870103e,0x0,0xe8e1b28337062cc7888e58,0x51a09f8924d,0x3ce254188510ec8,0x32dc58c0b0b9271,0x26c8468c51cc8070cf9,0x40e46574abe92a3]

private def p51 : Array ℕ := #[0x37646c88c371216,0xbae1418,0x125818e3,0x12df908b,0x20793f5e6668b2b12fa224a43747ff0eac,0x0,0x18de,0x8e9cda19191,0x226d3cc2765cea60dad,0x28bc,0xf548db0,0x81eccd8999332564a2c8370e3d,0x8154d3517d8,0xeb00d3d,0x110e9c91,0x7040b461318,0xc291436,0x85b0f491de1,0x56e4a20911b,0xd4d8fbe,0x495664089b40fcb,0x8d510ad9f54379258c096110b1,0x124da0873b884b849148f87,0x6d04d1f0eda,0x56849af0ef3,0x8428aa511ed,0x99111419f1d3cde4a2c86d90c9,0xc9498262f3e4da09209082,0x471856509c48eee,0x0,0x485849288398ec3,0x3a4e5b60ac3953225b045407748e6a,0x85d0c6f9828,0xd469509,0xc221730,0x763cbdf14ea2980516098d110d,0x489875d4b639535,0x30ea47908ea8d87,0x35de6654b911518,0x21e4,0x12cb9a76331654209ea131d,0x1c36322c5fbc8558f0b,0xbbe960c,0x16ff,0x1666,0x343c6794b7f10d6,0x11781789,0x14e7,0x1ae8,0xbac9656,0x8360e8a0ffa,0x26ff435e4adc9279111,0x1025,0x247c375e5504a1f12b6,0x1200954c,0x1f143df870c89ea9037,0x132e,0x8990a3e134d,0x24ff43d24cd09240ed4,0xbd4966128a640d87748ec2,0x79c895b8e5a,0x9a61264,0x5becac00f45,0x3a0e4afc8970edd]

private def p52 : Array ℕ := #[0x7168bc2135d,0x2032330850d09169134,0x34d65f1ca719368,0x35de6190aa11478,0x254a3fd07244b6d156c,0xf0d176c2a2248708c79015,0x4dd857009b38d9d,0x1260,0x21d23ba069e4a610f34,0xfae92f9,0x9350dc39b692e0a50208370fa6,0xe681c7a,0x0,0x3eb07514bc5148b,0xc3111f0,0x936c85b0ea5,0x1eee,0x7dc4ea01a52,0x137a9fa52f9e5ba0a5b8dc5,0x3ca454f8a150e9e,0xe6b1363,0x0,0x24dd477c56dca6813c026584a7c82a8f14,0xe1d1ab0,0x9430bac922a,0x1209,0x422a53f0a3f93bb,0x1898,0x13eaa2f439545cac8090d9d,0xc519355,0x3dfa4b9093d105a,0x19d8,0x4b7a94c0de21a9230c2579ca89950a2904465c8648f53,0xa469030,0x7e8cfb292e3,0x4c445f009be9256,0x335859e4af714c224d43ee07588e72,0x7314c7598c42a7a4a6893a8f7f,0x5f60a721096,0x4d2c55e08b28f17,0xdc19461,0x18172f145ab0a008d67,0x78e0db219942b8055e4a718e16,0x1a62,0x1c5632d66178a498ee0,0xdc91572,0x50bc7080ca612cb22803c206980d17,0x83c0ccb973d,0x3cd25918ac28cc8,0x77dcda68da7,0x2646,0x1ed8,0xec29d7838a252ac9b69305,0x1334,0x7820bfd8eef,0xa56110e,0x2d68548c9498fa4,0xf16911c,0x178b,0x94a1146,0x35704ff8962903c,0x3b325170965911b,0x95d8ab990dc,0x50c652d09b78f2e]

private def p53 : Array ℕ := #[0x2c88479889090ad,0x38826308b3614c2,0x235e2e865c60b5815722a78499876b0ec4,0xd1c9931,0x65c8a160f09,0xb5513c1,0xdd017f12a5652609ee9324,0x417e653cb8c90b2,0x6f48bd71303,0x219d3c8253348d48f9d,0x10b49ede,0x7a9c74d0cf1,0x1de6312c6024b7110eb,0xe1d1c2935d06784b4192b5,0x4d627318df90db2,0x7f9cd9e101b,0x1bf632e657c47b20e39,0x1100a17b34446340be4946b,0x8bd0ced1610,0xee7996f,0xd829490,0x8e64ff49efa3db861a8a68122b,0x20dc,0x1ce32eae48d88e20fad,0x97ad0c918ed,0x1cc434d04ae47dd0ec0,0xa8c128e,0x4d948d4080f0eae,0x23d33ef479b4d3c8f4b,0x2892386268e8cd31450,0x5990b23151723c441d879f0f29,0x0,0xe2a993d,0xa08133d1ed0346a6088bc713d8,0x363865b899f92ff,0x34145f10b0f1417,0x673ca0c1361,0x6074b6a16ba238044187a78d46,0x2eae5d5897f0e71,0x5734a0311ff,0x200733da5edcb551200,0x195d297841c87770d37,0x51ac7ec8eae,0x6cf0cff18e431105b4ca9593b5,0x31de592ca490d07,0xba28e5a,0x37f86fc8db69040,0x6b6cc9215c029764bec8aa8d12,0x7f348380ec0,0xe1d110e,0x8370da599da,0x11681f4e3e806c34871907b,0x0,0x328a5ee8a7b8e1e,0x1ec43b6e6908c99928c,0x41707d78e9418f5,0x438e50848220e88,0xe4095a227ea4acc80d0ce5,0xdcf9074,0x8928e4711bb,0x1faf2e9648247678e2c,0x8224f3a9a6932a8637c95711dd,0x9d60ffd,0xe01]

private def p54 : Array ℕ := #[0x308454cc9241244,0x7174b63943c27c04d448e990ac,0xe0f9968,0xfbc,0x48266060bca8f23,0xa03099e8fbb,0x6cb8cf49380,0x668cc301727,0x43f66188b2c957d,0x467e6fb0c64153e2a14533c7fd8f70,0x20b33ac66f1cc8b17d128d648d08b4105b,0xff61fbc33985e2c7f08ee9,0xa209000,0x7ed4dd299d4256e46a476e0de3,0x7a6ce890e43,0x44987750da49b25223c3b887498cd1,0x140b93a7,0x3d5076747c88d9b,0x9484a8a0f72,0x101a1010,0x4bfe6cd8d20192f27184b8089d0c9a,0x14fa,0x5a54a9d0e52,0x1138134f,0xfa51c3e35ca45d08640fc4,0x8150b770e9e,0x9124a3e9328,0x852d02c159d278c4ca889b9121,0x4ae88ee8db498a5,0x13b8,0x7744cc1983e,0xf999385,0x235c2d1a59fc9b99036,0x171d297c4af895c925e,0x31085a60b1310da,0x12fa1237,0x0,0x3b927378b7816702b704cc49530f39,0x4d8492f0ec2,0x1167901f,0xebf,0x6ec4d6319b932f24f8c9d012f4,0x410869788a49046,0x6b14a060cf7,0x209030744f007ee8ebc,0xcbc17a1,0xf361a80249c42107ed8ef8,0x1083a067,0xa26c9d891a8,0x35ca5d80b298d8f,0x103c0ce0,0x3c9e7314b7412cb,0x643ca6a0d1c,0x227638ac6334a1d9160,0x3ff07980e1d158c,0x355a5340a0a90b3,0x16f723e047548a51080,0x8178d8c9197,0x10eb1de0344456dc9ba1174,0x11c8,0x112f94ca21e240907de8e68,0x1fad287448b08c0910a,0x12ec23a2,0x133d]

private def p55 : Array ℕ := #[0x106e,0xb771557255a48888828e31,0x11e018352c9453889dd9093,0x0,0x838c9659164,0x1232,0x31fa5968b0e92ca,0xf5e1bad317c4cc497810a1,0x6968b93171429d045188598e42,0x2299,0x17de,0x3aa87290c9c96a62a86497088c90d8,0x18422c6a54388e190b2,0x82047690de0,0x1f923c9a57189611103,0x1044,0x7d088c4110f,0x8f74bf10efc,0xf029c3521543bac7028d62,0x7430d82957e,0x3a5464c4a2e931f,0x10e2a138297a51a48890ce4,0x0,0x2120,0x2417445453389390e5e,0x15ec,0x10c7168a,0xa30904f,0x114f1b742860439482d0fb9,0x6ed09ea0eff,0x51c885c90ae,0x457058f8ace1549,0x195c,0x1a5a3338426c7598d8a,0x1a0b2f365e689308ea1,0x20a02c4c50989de9296,0x4cbc6d14c2311e6,0x2265,0x96b512499ff2b0652bc8e69049,0x503873e4bb191a5,0x119c9d97325a54749060fce,0x131c,0x80c494b8fb5,0x252935c26840aa59083,0x1b7f33565c6c85a0ff4,0xe2b11cb,0x800cb4c9376,0x9c98e6b,0x1115996e31c85e4c74e0d4e,0x106c16c0,0x350c66848af0ed3,0x117b,0xbab13b5,0x3d804bdc7328d29,0x4f0261b8a650f03,0x132022f441a88169014,0x10349641,0x4d6897910df,0x25693eb256bc9590e56,0xfe5,0x7944944103b,0x261643687858ef3,0x1d41351e54eca481397,0x279c3ae25688a9a90c4]

private def p56 : Array ℕ := #[0x864c8380e23,0x285048b467b8aa012ea,0xc3b98422f1c5d60b781278,0x45726d10b1b931d,0x7decc7698a6,0x4c7069e0bff172128424eb899411f8,0x760ccdb962a29b052bc93b91d5,0x1360992c,0xc9397ee2d1c57e08220fb1,0x1a352e1a48248a89089,0x1b022f3e5c6494b90d8,0x5f78a508d72,0x1ca431d65c3c7af0e2c,0xd109944303a53d48050f39,0x97f8d65,0xdb115c6,0x11691d3c338c66e08710d46,0x1be5301254f8a1d8f38,0x7fe8fd99058,0x6528c1e972c,0x6354bd71693286e44ac8040eca,0x13061c40264c488c88f8ee7,0x7b54ecd96be,0x30045894a8a0f19,0x90f8f13,0x47e88abcb92147f,0x2386397a6fe09ed12dc,0x2718333257a8a45135f,0x135e,0x94409338ee7,0x244942dc67808620f69,0x36905e049de9272,0x1ef330b05818a76139226ba447c8890d29,0xdf09174,0x0,0x1aaa32606010baf9633,0x45e88a28f03,0x10ea1bd5,0x9a71257,0x138018922fd25ef8aa3941b,0x8350e101715,0xcce951b,0x4d9a68ecc88103f,0x1ec02f3057d0ad31053,0x3d786d98a7e91ec,0x41f85e14a8d1303,0x3046607cb7c0ebb,0x1fa73950592098a8e3b,0x13639896,0x9aace869a84322263e4b179302,0xf288eb6,0x9e6ceca8d4a,0xf7e0fd7,0x35ea6614a9b91db,0x4aa08a9ce1c8f59,0x6df4c139212,0x1323,0x100d8fc3,0x120a1f82,0x501268bc9c0923b,0x58b0a340fac,0x780cacd8f3f,0x7d1cbfa168e23a2468c8a310d7,0x10c89cbb302e45a48399023]

private def p57 : Array ℕ := #[0x6f109440fbd,0x2e664e0c93b1135,0x126215dc28ec45d87dc8ebf,0x932cd519a58,0x330a5f54a9610f7,0x8eecdda905e,0x1ab0,0x19c42dd452748c3911c,0x5db4b4c95bd2ae84fe098a1207,0x3ba470b0cce97e9,0xccb97a3,0x32dc5a648a11088,0x98890791e783b366688a40935c23c047308728fef,0x37746d48d0a18f1309e574471b8e27,0xea7,0xb071481,0x12051eda3cce76ece301b8331063f387da0ecd,0x217c40aa764cbb896d92c6e52b47f68d28,0xd8d984d,0x1aab,0xf0b0db8,0x13b29f6436f6625094a8dd5,0x334c640cb1a959f,0x8ed89500ed6,0x7a0ce9215b2,0x0,0x118c9f2d2f1c41b47f20f07,0x139a219e3c50769caa21534,0x1b0c33405e64a2a939a,0x50f084d0fd4,0x53288fb0ee5,0x313259a8a3512e8,0x2b0248f481f8ee1,0x2337412650b87ba8e82,0xac014c5,0xa291214,0x5600ab08e27,0x928cd5c15e3,0x4da092d8e90,0x4ada72009049110,0x44b65bc49df9349,0x145599b928464f2c90790bb,0xf3f1043,0x8d550651a682fe85efc83e0ff1,0x1021901d,0x67d4ce40ff7,0x217d3cc67198c0f0d02,0x7778b4111bf,0x0,0xbd816b9,0x271538dc712ce100ec8,0x43c08714e179728,0x3bfe6d6c8c40f45,0x7a74e7896be,0x1a56296a4bd88af8cb0,0x3f9054409c30fc3,0x7dcccbe0f70,0x8980dd89407,0xe3a,0x12bb15e6257e41a478e8ebf,0x216f3ab66ec4bb21690298c49ec8a00f39,0x45664cb898e11ef,0x3d42538095e1184,0xa2811af199d28bc4f989e710a7]

private def p58 : Array ℕ := #[0x6664cae1478255c3d586ed0d21,0x9a61116,0xe448f6c,0x9a20f6f1dcb37345e148e70eca,0x964529a8e7f,0x60749f7124d,0x17e32ce651d49f50f12,0x58dca729080,0xbaa1186,0x2c665814a9c8f7d,0x5b709b8125d22d645408628cfa,0x507c9668e68,0xe94100d,0xd0614db,0x101f0f38,0x1d96386e6964cc70d18,0xf0e,0x4b0c8b19038,0x7fa0f1317bc,0x6becb349465,0x421a8238e258f15,0x20c7,0x1dd035f65690a0f12ea,0x49c290d51479be12c5c50dc9d1925f,0xa150e9e,0x174d,0x1246a1253ffc79b4b8d1206,0x1164a21d40ee5284a191401243e48588c59047,0x9b58ed5,0x395e7064a9a8e14,0x89d4f869a6f,0x48688f4905f,0x943509895f7,0xf041a012b664f387e50df0,0x48424e488d38f20,0x10c30e47,0x7100c4c1496,0x4ef66fc0da2187027364a1492091b6,0x22092edc4bb08bd0d08,0xc5b9588,0x13869b8f313c57e4af7927e,0x1b3f325859609b89347,0xa248eff,0x6fe8a508eea,0x49ea7d889eb908f,0xc93950a,0x9db0efa,0xdb09a3933c446dc8929011,0x311e51f47810e77,0x12f2,0xfd296f6237046787898ce2,0x194930425a5c92b0f9f,0x10398e11,0xfc6,0x245839f853788a40fa0,0x28fe4d8081f0cab,0xec39168,0x0,0x8900d7211e7,0x468a8754adf90b7,0xe9c11ce,0x152f,0x118e9b8a2c7a4b008cf8fcf,0x44127ef49d38e9f]

private def p59 : Array ℕ := #[0x39486c809f310a9,0x18ac29a44c5c89210e9,0x3b9650949df8dbe,0xf3b,0x11af1a8c2ed457108e70e68,0x49ce6d68ae715c0,0xdd991a7,0xd7915a2,0xbfa16382aa45114989907a,0x65089db129b,0x911510a1848,0x35ba59489ed0f43,0x577091690fb,0x0,0x11169ffc2a664e5c9960da5,0x3b9c6314c00143a,0x7018cfc1092,0xc6b9374,0x108c1cd133de651caf194e2,0x2264376c5db0af41093,0x8218b698fc5,0xd7d95b2,0x85f8edb93cb,0x555073d8d2d,0xf37193d2d6456c49b3923b,0x1043,0x10e1,0x0,0x9d04ae2949a2502453c8118d08,0x60a0b251472,0x4ca897f9123,0x45aa7a14c6716db2c865460892106d,0x2529,0x49ce49687d40e47,0x26f136364b648890f0b,0x3c2c6d80a9b14c328564ed89800f0c,0x87c0dd7944a28064b6c9280eea,0x22cf,0x4ef66a34c8a9903246e43047850dbd,0x9ab119e,0x51f48f590c3,0x1b0432106084ae4126a,0x22982dfa59dc8a090c0,0x7c48d9b110b,0xc5d8e1a,0xef41d622fe858249d81052,0x7130e0111f7,0x220939f471ccb299556,0x5a8cb1b8f89,0x6f40d618f98,0x1a3433d4468c88e8f36,0x7fc4d2d933e,0xa0f8d71,0x18ab,0xe7e,0x157c,0x1660,0x261f30305634a131037,0xfe19e69,0x9b20ebc,0xb36164025e444c08528edf,0x24073ac04dd48be0f7f,0x1c5133b460d0a391394,0x4d589004f0793ab]

private def p60 : Array ℕ := #[0xa140f18,0x2b544aec6f40ced,0x26f72f845870a2b918e,0x10f49bf7,0x2ba848588ed91b6,0x365469bcc6996492a8844208518f40,0x7320b90123f,0x35645e2cb9195e5,0xe608fc3,0x4efe6878c89132c,0x236d2fc65420a3d9332,0x21062c5e542c8ef8ee2,0x6ed0d549864,0x11169c59326260849100f7b,0x0,0x1cb2366a5bd09cb0eba,0x1f66346066bcaa50dc9,0x5c64af093a1,0x1a54,0x7158d4d14dc,0xa9614a1,0x8c48fdc,0x3e7e726cc1e1036,0x228040e461d4ad8925a,0xaf91314,0x9e488c4103b,0x10ad,0x10a2a0683cb475349cc9042,0x217528524f689731152,0x257a4a5e90c4d229590,0x205b379c6a90aa111eb,0x1b35,0x7d749fe137c,0x2219,0x1d3631d457409950fd3,0x7614ac51426,0x1164,0xf9313b5,0x17ae27704d309608fbf,0x6e8cc7f1372,0xc1b94c1,0x5eb8bc6119d,0x9cdd2481aa531f262509709134,0x14351ac42ffe54ac85e9055,0x12a9,0x5e2caf79584,0x44f07fa4ce8185e,0x265231586194b9e8e3d,0x42fc7e08cb10ec7,0x75dcb9d157327ae4db094c100a,0x7744bdc1121,0x10e8,0x7d98eb51abb304a5b3085a1066,0x40167b88a911080,0xf1c8d31,0x8304f8998f3,0x1fa133dc66f0a461212,0x86650570f32,0x66e0ab51425,0x73ec9f5927b,0x5e909fd1274247e45548768ffa,0x1ceb2a824d708968d1a,0x120d,0x12e4]

private def p61 : Array ℕ := #[0x8138ed5,0x9948f15,0x43905850a9b11eb,0xe731432,0xacb10be,0x11659615,0x5accb22931e,0xd6717dd2b2450789a0921a,0x59a49388ea6,0x392c6020aaf8dfd,0x45b889c4e6793c3,0x7138ae29206,0x83a4cfb9451,0x2be04d1c91d1032,0x38be4b4894511ab,0x7018d1b163d,0x1f8c3da242ec8048e1e,0x7974c1e9022,0x3df278b0d239821,0x21233dbc59dc80d0e7c,0x116995f5,0x422a7114da01396,0x1c173420582479d0d5b,0x80a4f869cc6,0x105d9e463b26716cb3f13dd,0xede917e,0x67fcbfc1255,0x1e11,0x690cbb31466,0x118a94a7294c4a287458d9c,0x1aaf22ac43247d10f4f,0x6638abd155f,0x3ee2600889a10a9,0x20fd2e4e4a3c8f311bb,0x4f7e44488828eb1,0x1aa334a84e689b10f18,0x20ca2c8257a8ac51438261a4bec78e0d2d,0x26d5423c543ca4b9195,0x12d38efa,0x31164bf88c10d00,0x6588a1492652440487087a8e5e,0x497a8ec0f831c7b3348593484b1045,0xcea923b,0x70e8af810e6,0x0,0x8660f9e1792,0xcf61023,0x6888c7997572dd84e088b28f34,0xfa698cf,0x7c38bd7157a,0x6ce0ac08d76,0xe8398a2,0xf088ffe,0x47487b60e7b18ac,0xc098cf1,0x6e487ca0f00,0x4b446fb480b8de6,0x244b39806e38bcd9694,0x1762,0x7a7c89810a8,0x12ae1ec12df451b083d8e0d,0x16412b0651909fe0f1b,0x273b3eda55289c111d2,0x261b3ab8721cad90e90]

private def p62 : Array ℕ := #[0x2344448a50b492d0fe5,0x2b0447908dd8e9a,0x1291a3753aaa45a87dd0e95,0x900cf0f17cf2c5253e89cd0f7b,0x49427c80ceb1394,0x180e2c00485c84b0fa3,0x403e52fc8038f7c,0x2bee56dcaa79411,0x79b0bdf172d,0xe4712db221642287ff8e7e,0x3c0e4a9c9400def,0x0,0x391e5454a65924a,0xe969cbf34ec5e1c8dc91a2,0x0,0x10b11520,0x1a77,0x11a49b15354e47348928ede,0x70fcc40107a,0x9860f07,0xe8b118b,0x2131320860947a08ed9,0x1196,0x10f4,0xf73,0x25732dd84a588290cc1,0xbf30f7e,0x8e0cdff911c,0x28a2312a51808a30f72,0x235b,0x4b0e5440a14933f,0x24c03d4049fc7f00f04,0x268a486e7b80b3e94d4,0x103c94c3,0x236f32d44ff09089096,0x455077809db1180,0x887cc3d96a9,0x84a4b0e12ab,0x9800e7e,0x4bd66f209e28ef8,0x30c0598ca4892ed,0x1f112c1054aca020f00,0x4dba75c4d0716b7,0x274447a656588d690b6,0x126321122c905874acf9184,0x378454a8a0193f0,0x6d64bfe1165,0x4a5869c4c4d1313,0x2d2249e89218f6c,0x813cc409312,0x0,0x30b256b887d8f9c,0x1fe5,0x1e37,0x104e1f6d2fbe56b88468ec3,0x117f9f49,0xee68edd,0x229d43646fecda2139a,0xeaa97322b8e4e589288e75,0x74c4c681328,0x50fc9c991ed,0x10429f9a3d1a678cbe41182,0x44187cc8a8d14b2,0x5a44a7093eb247048688881083]

private def p63 : Array ℕ := #[0x1d0e,0x952ce3a97bc,0x3fe86184b6813f627e04d888a88e28,0x129d9479274a4b248010f13,0x1cbb35bc64e097e10d9,0xac21152,0x11e9,0xa2fd1919aa728f04dfc8c68ed8,0x13919bfc35466318c2f172028104b848720dd3,0xb1a136c,0x0,0x9a9d2cd1a6f311e59bc975121f,0x250b3d107584e3d19e428fa47c08dc8e62,0xb3594f8,0x1a8b,0x8e08c2b8efa,0x1d4d38e06988ccf19552e085628a7c0fa1,0x12409469,0x84dcb268e27,0xdc7914a,0xb9e94ec,0x68aca3a0e9e,0x66d8c478fab,0x5ab0b0b0e22,0x2f3e3d7c7388ce0,0xb831182,0x365c6c80bcf1376248a45d87fa0fe6,0x11c813fe,0x5eacac38d47,0xf920e5d,0x20ab396458f48af0ef5,0x4a8c85e0d0b926d,0x279f2d984ef09779133,0xf480f85,0x279844f26a689ab11f7,0x24f52bd856aca331055,0x5b14a5a146d2348456c86b8fdf,0x371466e49e80e9e,0x1345a58040c27758abf135d,0x73dc9ea1280,0x2fe65c0486b0dc7,0xcb917a129b050d88dc0f51,0x1aea,0x6918bcd9068,0x7324d8d99a2,0x197a2b884b0090f1094,0x1434,0x3616619cb491583,0x67f4c821903,0x8d310441d312ef45d889d61002,0x2c82563490e0d35,0x13c60e3d,0x34fa69a88cc905b,0x227243a679c0d8c9562,0x1f0035385c1c9ba92f2,0x12ba18bd,0xe8d198c30ca561c81d0f81,0x15c7,0x7b4c90e90da,0x2d4a4aec8288ecf,0x11448e22,0x0,0x1167,0x488e7b90aab8fcb]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<2048 then (if n<1024 then (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0)))) else (if n<1536 then (if n<1280 then (if n<1152 then (if n<1088 then p16[n%64]?.getD 0 else p17[n%64]?.getD 0) else (if n<1216 then p18[n%64]?.getD 0 else p19[n%64]?.getD 0)) else (if n<1408 then (if n<1344 then p20[n%64]?.getD 0 else p21[n%64]?.getD 0) else (if n<1472 then p22[n%64]?.getD 0 else p23[n%64]?.getD 0))) else (if n<1792 then (if n<1664 then (if n<1600 then p24[n%64]?.getD 0 else p25[n%64]?.getD 0) else (if n<1728 then p26[n%64]?.getD 0 else p27[n%64]?.getD 0)) else (if n<1920 then (if n<1856 then p28[n%64]?.getD 0 else p29[n%64]?.getD 0) else (if n<1984 then p30[n%64]?.getD 0 else p31[n%64]?.getD 0))))) else (if n<3072 then (if n<2560 then (if n<2304 then (if n<2176 then (if n<2112 then p32[n%64]?.getD 0 else p33[n%64]?.getD 0) else (if n<2240 then p34[n%64]?.getD 0 else p35[n%64]?.getD 0)) else (if n<2432 then (if n<2368 then p36[n%64]?.getD 0 else p37[n%64]?.getD 0) else (if n<2496 then p38[n%64]?.getD 0 else p39[n%64]?.getD 0))) else (if n<2816 then (if n<2688 then (if n<2624 then p40[n%64]?.getD 0 else p41[n%64]?.getD 0) else (if n<2752 then p42[n%64]?.getD 0 else p43[n%64]?.getD 0)) else (if n<2944 then (if n<2880 then p44[n%64]?.getD 0 else p45[n%64]?.getD 0) else (if n<3008 then p46[n%64]?.getD 0 else p47[n%64]?.getD 0)))) else (if n<3584 then (if n<3328 then (if n<3200 then (if n<3136 then p48[n%64]?.getD 0 else p49[n%64]?.getD 0) else (if n<3264 then p50[n%64]?.getD 0 else p51[n%64]?.getD 0)) else (if n<3456 then (if n<3392 then p52[n%64]?.getD 0 else p53[n%64]?.getD 0) else (if n<3520 then p54[n%64]?.getD 0 else p55[n%64]?.getD 0))) else (if n<3840 then (if n<3712 then (if n<3648 then p56[n%64]?.getD 0 else p57[n%64]?.getD 0) else (if n<3776 then p58[n%64]?.getD 0 else p59[n%64]?.getD 0)) else (if n<3968 then (if n<3904 then p60[n%64]?.getD 0 else p61[n%64]?.getD 0) else (if n<4032 then p62[n%64]?.getD 0 else p63[n%64]?.getD 0))))))

private def marked (d : ℕ) : Bool :=
  let x := d-0
  inBucket (x/4096+1) 12 (packed (x%4096))

private def upperSums : List ℕ := [70167725, 68200734, 70524004, 69511616, 67544625, 70550484, 68466675, 67454287, 65487296, 69102567, 67018758, 66006370, 64039379, 68355032, 66271223, 65258835, 63291844, 64372520, 62288711, 61276323, 59309332, 53005902, 70725464, 68641655, 67629267, 65662276, 68668135, 66584326, 65571938, 63604947, 70427451, 67220218, 65136409, 64124021, 62157030, 70692304, 69679916, 66472683, 64388874, 63376486, 61409495, 70430061, 62490171, 60406362, 59393974, 57426983, 51123553, 68012026, 65928217, 64915829, 62948838, 70783730, 69771342, 66564109, 64480300, 63467912, 61500921, 70036195, 69023807, 65816574, 63732765, 62720377, 60753386, 69773952, 61834062, 59750253, 58737865, 56770874, 50467444, 70693392, 70810210, 68726401, 67714013, 64506780, 62422971, 61410583, 59443592, 69945857, 70062675, 67978866, 66966478, 63759245, 61675436, 60663048, 58696057, 67716623, 59776733, 57692924, 56680536, 54713545, 48410115, 70581749, 68497940, 68614758, 66530949, 65518561, 70251218, 62311328, 60227519, 59215131, 57248140, 69994977, 66268706, 58328816, 56245007, 55232619, 53265628, 46962198, 69247442, 65521171, 57581281, 55497472, 54485084, 52518093, 46214663, 42232151, 68967630, 66883821, 65871433, 63904442, 70117534, 66910301, 64826492, 63814104, 61847113, 69682005, 68669617, 65462384, 63378575, 62366187, 60399196, 68934470, 67922082, 64714849, 62631040, 61618652, 59651661, 68672227, 60732337, 58648528, 57636140, 55669149, 49365719, 70473813, 69461425, 66254192, 64170383, 63157995, 61191004, 69025896, 68013508, 64806275, 62722466, 61710078, 59743087, 70245352, 70362170, 68278361, 67265973, 64058740, 61974931, 60962543, 58995552, 68016118, 60076228, 57992419, 56980031, 55013040, 48709610, 69938691, 68935558, 69052376, 66968567, 65956179, 70688836, 62748946, 60665137, 59652749, 57685758, 70271832, 68188023, 68304841, 66221032, 65208644, 69941301, 62001411, 59917602, 58905214, 56938223, 69685060, 65958789, 58018899, 55935090, 54922702, 52955711, 46652281, 69836303, 68823915, 66740106, 66856924, 64773115, 63760727, 68493384, 60553494, 58469685, 57457297, 55490306, 68237143, 64510872, 56570982, 54487173, 53474785, 51507794, 45204364, 67489608, 63763337, 55823447, 53739638, 52727250, 50760259, 44456829, 40474317, 70558455, 70675273, 68591464, 67579076, 64371843, 62288034, 61275646, 59308655, 70113671, 69110538, 69227356, 67143547, 66131159, 62923926, 60840117, 59827729, 57860738, 70446812, 68363003, 68479821, 66396012, 65383624, 70116281, 62176391, 60092582, 59080194, 57113203, 69860040, 66133769, 58193879, 56110070, 55097682, 53130691, 46827261, 69068730, 68056342, 70149406, 69137018, 67053209, 67170027, 65086218, 64073830, 68806487, 60866597, 58782788, 57770400, 55803409, 69401871, 68389483, 66305674, 66422492, 64338683, 63326295, 68058952, 60119062, 58035253, 57022865, 55055874, 67802711, 64076440, 56136550, 54052741, 53040353, 51073362, 44769932, 67953954, 66941566, 64857757, 64974575, 62890766, 61878378, 70337306, 66611035, 58671145, 56587336, 55574948, 53607957, 66354794, 62628523, 54688633, 52604824, 51592436, 49625445, 43322015, 65607259, 61880988, 53941098, 51857289, 50844901, 48877910, 42574480, 38591968, 70379612, 70496430, 68412621, 67400233, 69493297, 68480909, 66397100, 66513918, 64430109, 63417721, 68150378, 60210488, 58126679, 57114291, 55147300, 68745762, 67733374, 65649565, 65766383, 63682574, 62670186, 67402843, 59462953, 57379144, 56366756, 54399765, 67146602, 63420331, 55480441, 53396632, 52384244, 50417253, 44113823, 67297845, 66285457, 64201648, 64318466, 62234657, 61222269, 69681197, 65954926, 58015036, 55931227, 54918839, 52951848, 65698685, 61972414, 54032524, 51948715, 50936327, 48969336, 42665906, 64951150, 61224879, 53284989, 51201180, 50188792, 48221801, 41918371, 37935859, 65240516, 64228128, 62144319, 70201027, 62261137, 60177328, 59164940, 67623868, 63897597, 55957707, 53873898, 52861510, 50894519, 70309729, 63641356, 59915085, 51975195, 49891386, 48878998, 46912007, 40608577, 69562194, 62893821, 59167550, 51227660, 49143851, 48131463, 46164472, 39861042, 35878530, 69519095, 68114277, 61445904, 57719633, 49779743, 47695934, 46683546, 44716555, 38413125, 34430613, 33683078]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 70816386 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<0 ∨ 42808744≤q-156659319-u) || marked (q-156659319-u))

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
    change d≤57370086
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<70816386; change q≤156659319+91053164 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := RankAbsence.answer
