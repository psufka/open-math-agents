import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private abbrev cap : ℕ := 78145723
private abbrev rank : ℕ := 4
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([233894097,233905680,233922515,233928217,233979777,233990557,233992348,233998195,234032525,234043204,234043255,234044360,234046141,234076071,234092282,234101525,234205486,234227392,234260203,234266960,234371467,234371525,234371576,234372000,234372572,234375305,234375363,234379553,234380371,234383180,234383518,234383713,234384336,234388588,234391738,234391847,234392271,234395825,234399537,234407480,234407939,234412066,234418518,234429148,234429206,234429630,234449419,234455369,234455420,234457647,234458306,234464229,234477626,234477821,234478360,234489732,234489783,234490612,234501496,234501588,234505848,234522599,234533807,234534231,234536635,234545583,234557998,234566565,234569149,234569258,234570305,234572987,234617651,234618558,234626830,234629481,234631353,234636952,234652014,234657132,234683311,234687465,234690513,234697624,234741434,234743215,234747243,234777532,234804991,234805042] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 61895674

private def p0 : Array ℕ := #[0x7240adb0f901d2833302ec,0x39fc6fb8da2158616f004e0088,0x12e40f041af8250,0xd68157e27804bc0307,0x0,0x464058f0604098c10800f3,0x75d803c,0x633082a0a100a0c08c00a8,0x1bba0d28166822b,0x5998afa,0x3a543ef8226,0x77b891f,0x0,0x1aa22b844a7829a,0x1456237830c0356,0xc2112801dd834b826f,0x129,0xc19146025bc31584f1,0x6cc8cba17de2cbc5088846,0x5f0094f0d6416f412100e0,0x14f40c9809d,0x2a0,0xb540dfc19b022d03f2,0x30a00ef,0x1b1424f8166,0x55c8810,0xd3b17f22dc04a80401,0x399858f8639,0x185226002ba00e9,0x16f016d012c814d,0x4b88399,0x2d404c30655,0xd0a18921f2c30203c9,0x33ac30104b5,0x263037181f0,0x34c05a28648,0x2b8c35c80a5,0x185c2db436802c0,0xd5912040f240960037,0x2a38462884e0ef217482680114,0x57509d7,0xc2a12920f3818680e6,0x4f9,0x31685b005fe,0xd4615301578054009a,0x559021b,0x18c022e4313042e,0x36245740300,0x78f09cc0e5011c002e,0x37084de896a,0x3938059,0x7318b8411c220801d10288,0x94807c,0xbdc126617000c4810a,0xd68173e2d4455f89440f541c7038b00c2,0x32c450406ba06480b700998081,0x7b20f121aa02f3814a,0xfa61e98398837c,0x216828402c8,0xe5b15861cb02288004,0x0,0x370,0x23182ed03e1,0x1f002890263]

private def p1 : Array ℕ := #[0x282c34482bc,0x50088f2106e1d6019980a0,0x4a00562,0x6a60856,0x181a241c1f201ab,0x366460f09f60e9a1a642b301a1,0x33884ca06eb0bfc0d6c14d00e0,0x43d84ec,0x15001f5c1a700a7,0x7760e5019b00cb0190,0x5a10134,0x89704fe080c0df001b,0x87d108c0ea811001ab,0x6a90ba0145e0b5014d80ca,0x14f417101a6,0x12c61ae81070037,0x179828c8491843e,0x1cf,0x56204b1,0x121422c8103,0x144e1cfc1b602b1,0x1706271422a03ba,0xbd60f8c0b40132000d,0x2ac41c0814d,0x6aa0a020fea1d6430d0113,0x1ff40ea817d,0x46286700cd0133c1bb02f5,0x61e,0x98a09e807c00d100e6,0x5bc,0x4ca0311,0x1bf62ff41e082c0,0xeee12a40950027,0x114,0x559,0x21bc3ee8394,0x0,0x381c535853e,0xd2,0xa33,0x77a,0x173e19401ce820b,0x4a6,0x358047307ce0f6409bc04a008a,0x35586a887a6,0x2c4848880ea,0xac3,0xa0010101808086,0x173c232c11c8193,0x0,0x6fe0684098c098005a,0x1c8c0af014481f1,0x1ab80cf810281f7,0x38341f1810b,0x768,0x14a81eac2f30561,0xd8109f8139408a800a,0x2c8c4ad05ad,0x0,0x15001f5c38a01f4,0x1b3a2fac3c287760d8817fc2908227,0xd4c,0xfb418201d28360,0x2cbc5780220]

private def p2 : Array ℕ := #[0x374853d,0x161e276029e84ec,0x7c,0x186014800c5,0xd960e9618500e701ac,0x148421d83cc82af,0x5428a7911f823bc46008aa,0x1c8a28bc3eb0588,0x30d04c58887,0x52f81e2,0x2ac44f706db0ada0270047804a,0x16ec1fec2af01cf,0x4c303d4,0x172428940ff8120,0xd8d,0x4e18912102e1f0838d031603fe07c009f00d8,0x4bd87c6,0x24641d881d0,0x194c30d056a,0x15a40b180b2,0x7108a730c3416bc2c48114,0x74908e7,0x25683ec,0x632858e,0xcd,0x799092e0dd81b48324,0x134a23a025483ad,0x18c01f482d5045e,0xcff14ac1f182ac84d9,0x1a6e21cc2e28155,0x27d02f803d2,0x3b5c6ff8c55,0xbf317081da424f812b,0x5b68699,0x14240fb81c6023c,0x2e784c3839d,0xbc116f22b9c50b89851230100c1920083,0x162e033404a0065,0x32901b2,0xeef067c058004a0029,0x156a0d8418c8287,0x63f8bc213ac186c15b820c,0x21281c18008,0x1a602a803fb80d9,0x4ad0342,0x2cd041f,0x16922b9841b8024,0x5fc0bba14861e681200087,0x2cc042b003f,0x53981c7,0x18c225444160286,0x33c462f8bf2170029204db07ca0c5c17f80f181bf,0xd3e0cfc08980d5,0x140422d82460186,0x39c869f8618,0x1b602e143d007620be6158424883ff,0x32c02c880fa,0x5938056,0x7228ad1,0xc34131615401e08325,0xf32045804a8080,0x14041e9c16200c5,0x53a060c,0x3d4]

private def p3 : Array ℕ := #[0x6a68aa4,0x182e158015881a2,0x348864807cf,0xc8a0e0e0d0c1680291,0x1cc830c855184ed,0x47988380c3414a01530188,0x6168a1e0eae1bf012201d5,0x0,0xede1cc02ec8330,0x6f98717,0x632882a0bfe08680e50090,0x19501c480e80168,0x54087d8,0x200,0x0,0x6bf0213,0x1b722e6823e0221,0x2b1c5548800,0x278444a0738,0x7350d32,0x38ec5e68b6d124820082ac8137,0x67c0a4f14621e2033f8249,0xecc16f40c08034,0xa0a11661d8433d060a,0x66606da0ac804a0065,0x7dc0ca4126012981d1,0x4a40941,0xd5018fe2ac80d50053,0x97a,0x114c20081d6,0xa1b,0x21c02780342,0x2b6851108e1,0x35705090115,0x0,0x17fc2c6c4198010,0xd2914c4222834f0081,0x274027e030e,0x177828ec4aa08e40d5611a40e981b3,0x33f,0x69d0ca6116c1800144002a,0xc2218362c0c4b90037,0x213825a80f4,0x31504d580e0,0x111812b0056,0x1d3a33d452603bb,0x2d183e507a6,0x4bf03f4,0x12281b3,0x495,0x93e10f00e3817502e6,0x12f01b3c2fc835b,0x30d84d887d6,0x14d4269c4c28959,0x6f0018,0x4aa06db060805ec0948118,0x189824280c40151,0x82807c8057,0x190a27202ae848c,0x75a0d460e401b4019800f4,0xd260ff21b683370063,0x16402a1,0x745002a,0x0]

private def p4 : Array ℕ := #[0x2b48191,0x118217001d081a3,0x1352234c3150555,0x1c5837cc6cd0b88,0xd42,0x6f988940c7a0ee01790061,0x73,0x6430be4178a24ec40687470a7412cc21583ad,0x359c27203d3,0x328859a8034,0x19c4261c1e70155,0x158e26d03858384,0x360c3b586aa,0x1bcc34c857b82d5,0xbc60db8120817b814a,0x9cc0aa00e8,0xd76,0x379c4fb8904105e16182018121,0x39c81b3024c,0x0,0x1084145819d8197,0x17b8161c1fc0197,0x182a2b9c55a883e10281d7c37b8396,0x90e,0x235818700b7,0x0,0xdf413ca1b041438255,0x35505ae00c9,0x145c21e42d78076,0x163625983ae055e,0x69e,0x1e1c27a0365,0x2c9c54a89b610c01d3c3670019,0x19000ab00d5,0x20e030005a7,0x72207f0,0x10c211c41638235,0x1d6e2c6051c8790,0x3b5072f8be8155424fc367016f,0x30d82f202bc,0x1cb437bc5bf8a6a080806a0015801f,0x32b852f09de0fac0ec8171,0x17fc1c40249,0x6840350,0x31005cd08380bf4163c1050057,0x2e0c4bc06cf,0x53087ce,0x64809a8129c1bfc2c182f3,0x30b02fa0333,0x5b20b1211b219fc1918118,0xdc7,0x130a16842878148,0xbb4163829a81e60217,0x30641820021,0x37cc6cd0a36117c159c1e38019,0x21c0125,0x135a24c44760354,0x253846c88b70d0218041058148,0x101a158429d01d6,0x11a821a43ab04e4,0x26a40a6808c,0x3a10057,0xc2813b225fc47e88df,0x817]

private def p5 : Array ℕ := #[0x5d985fd,0x1534280c31c03a5,0xb2e10ce19441e4007f,0x1a98089806e,0x8400dd21b102ef0138,0x6a40ad710821a7433601a3,0x12060ffc1670007,0xde81b2c2ff4333862e,0x256c47786b2,0x1c7e2b9c41f081409d012c024a8277,0x14601e1c051805b,0xa10109c1ce8366,0xa4a12c019880fb,0xc5917ae216016b0287,0x1858210825581d0,0x0,0x1bfc2c6c2e600ef,0x17501ac8160,0x2bec3a50291,0x78a,0x19c423e80b2,0x3aa030005a80b4e0b840cc00cb,0x14a224e414d827d,0x6db0c4217a82f244c60920057406d40b1813e,0x2c6054507c20aa2106008b80e6,0x3b50530837d,0x595867704ac08140f880e1,0x7ff0aac0dd01b480cd,0x59907b407d608a80438077,0x8c1,0x2cb,0x3c5,0x7ae,0xa6c14ac23dc15e0061,0x4a,0x74b0b6712961a880de813c,0xed90aaa0b2011b004e,0x304c42187560e3a15d411801f6,0x17f4102810201d8,0xeb,0x75a0954124419300e98021,0x3acc6f904cb,0x2cdc418064e,0xd36151c14101cc8128,0x3aa44a7020b,0x391c41e06530b4a164821c824e,0x3a902d7,0x4018709,0x6a30bd1137c26c8494033b,0x35084b50324,0x1d8e25f03bb8140,0x228,0x143413401b88152,0xc6a,0x70b09100f26113c1f08113,0x38243de8742,0x323047e87ea057a06e80cb814c,0x581040a,0x92d,0x16a427c817c,0x496886c,0x16c41128058,0x4750665,0x75a8d48193030082928445]

private def p6 : Array ℕ := #[0x0,0x842,0x5ee0183,0x2474274042c,0xbbc,0x15b00d200c1,0x1b142f4454b82cf,0x2f5c5b787830d82125005e80a7,0x6e40d801aec2ff835c,0x3bd060384e7,0xdb611061f4c29504dc,0x13761c2c35b0264,0x15f61b6432a0049,0x179a2f1048d858d,0xdc716561ffc2ab0010,0x1410221815b,0x2cf814d8188,0x1dd01b200df,0x10de1f082b382cb,0x1b00287847908e0,0xd7814d8223815e011d,0x2a3c4da8623,0xd490c2c0e5c0078003,0x31b01be,0x1f0428c002e,0x17ba201033d866e,0x33205a687ae09d207f40f90004,0x4d9870a057604e809a8079,0xbf512dc1f78317022b,0x418045a,0x6c20aaa10d41660185,0x2ba8153,0xd5c149c1e943d20007,0x1b9a21042d284ab,0xbcc1774248c34883e3,0xd46,0xc8f177e2cb410201ee,0x10cc1cc82e9,0x11fc1e1024c036c,0x15bc1fc818402b5,0x6350666,0x5d987c30ca408b00b58090,0x3b544f2020d,0x34e852f027e,0xb02081403d40740061,0x7240ba80d4c1140125,0x279046800d4,0xa7f14fc23e83ea854504b007f8054007c,0x9ab,0xc1b17fa1e9803b800c,0x6a4014c,0xef71c54247c481821e,0x20c017c,0x1d3a39785ec0a5e125e1e442ab010b,0xe761c8a24742740356,0x940127623e043307960e081a5c0c100a3,0xe4011d422582d681bb,0x378,0x1bac26082ac00bd,0xdc8038004c0006,0x4ff07550c5a0e680660036,0x197c2ea850a894f,0x2f50557892b103e15d826c0122,0x190a277036c80c1]

private def p7 : Array ℕ := #[0xcf004e,0x2194347045e,0xdad17f22b384a80374,0x212837a,0x1d1e30244ff87f2,0x1b282a6c3e10005,0xd80182a2f1853809de12e225b03e387350e280e641be826e,0x2f1048d8509,0x11b018d4105819f,0x29a0397,0x170224101da837205c008400bf0118,0x145e0d901880027,0x67787c1,0x180a21401fe012f,0x32d84d9870a06420aec0a000a4,0x204,0x2e783c08526,0x6150555,0x16a8153,0x2e5c5660823,0x16f8108,0x6970c461542283c4f707580e8c1d143418548,0x3bd85fa80c2,0xbe308f20cdc13601bf,0x20383390399,0x1e743c2018e,0xae9,0x6db87520e2612bc1db00af,0xb22,0x140e27902fd837e,0xbc3,0x1000155c11d8120,0x0,0x11881a7,0x2bf434e0512,0x1d1832901fb,0x1c1228c850f85a1,0x682,0x1a8024e030884e9,0x2ee84a606a3,0x6ff0a7714bc1f382d4811f,0x36704ab038e,0x3c484e0,0x1f280ec,0x2cf0217,0x13041b0029e00f6,0x418818d,0x37c81ff,0x307824081d2,0x3cd0122,0x1ad628804a703a402580340060800f,0x0,0xe71,0x3048381843b,0x25f428580cc,0xaa81288220c304801b,0x55900fc,0xe991d2837603dd01e8,0x166c280c4fd0212,0x7050cb510f018d409400e4,0x3b904cd08160de20f4011d01d9,0x3c8037a,0x6b309d30e5418d416b019a,0xf8216a81d5014d]

private def p8 : Array ℕ := #[0x53a07cb0e140ff009d0026,0x30a04bf88c5,0x4628173,0x30b0169,0x1b6010a0118,0x7e50bee0f200868065,0x0,0x37bc4c1860b,0x1fa42d481a0,0x66e87a4,0xed811681df0083,0x272c3ee8689,0x0,0xe07140822102d80474,0x1802221022780af,0x1a5c2a9450103ed,0xc59,0x2e7c4fa89630af013640578024,0x32101d0823b,0x2ef00d10184,0x33f,0x4ee874a,0xc5d18182b0c4770090,0x55b0769,0x5470a7e0d420ef01ae8071,0x24e031284e9,0x1c56258c35d0617098410c81318085,0x17021bc41318023,0x47d08b4,0x268841d0573,0x36b45288103,0x4568321,0x6678c3d10aa0bf80c38054,0x9450cf6116c0d40142,0x2838428047c,0x844,0x3bb0182,0xbf317902d8448f80e5,0x69781ae,0xb2f,0x6090177,0x1b0c265041a053d07260da01808115,0x2bd03c2868d,0xbd4141424ac32a8201,0x15761ef430a009f,0x34ac59b0091,0x2fd8294,0xaf6145e0dd019701aa,0x1e4020e025b,0x74f02d6,0x399c6e58c4f163c234443a80e4,0x52589fc114c20501a681cf,0xbf916a627e81df8252,0x3870488,0x15ac1f782be,0x1dda07c00f58046,0x19c419b42ed819a,0x14be259c35f0638,0xc05,0x3f48183,0xab808a0047,0x2b70107,0x260c49c0484033605f006780ba,0x1cf829a8062]

private def p9 : Array ℕ := #[0x24082d804ad,0xbab169e17cc0e9005d,0x6970cd610481b342548123,0x55709ab,0x13d0238c26c80a2,0x220042286c9,0xacf0e081314190028e,0xbfa1266247c23a014b,0x152e26602c98083,0x256048607b5,0x26f,0x4fc8914073409100d900d3,0xeec1d4e2e3c4c28636,0x30484b480ac,0x24d8263,0x0,0x0,0x9a70dfc1a3433a05d80b940ff41d90025,0x7258a0a,0x19d60df00d18187,0x1c562d684588782,0x1af422b414f0147,0xe5b17f223c82f58425,0x198416fc277835d,0xc3210ac107017d02a0,0x15240bf004d,0x334c5f70b67128a19d01d681d5,0x18be2c744db066e,0x18861e9c1c3022f,0xb56,0x27881c70201,0x17ee0ffc15e80b0,0x52a89d8,0x2a7c4fe82f6,0x11c,0x5c58b7d13f022a43f40397,0x838052,0x5e6092311d0231443d0758,0x3bfc60a01af,0x1fc,0xc9c0e18128,0x183e1f401b6001a,0x1920252034f8039,0x10121be41da82d0,0x120,0x32f05098965115418681258026,0xb5314bc165c14a80e8,0xe0e1a5e2a180d58072,0xcd7170628b82e8025c,0x3b8c49c07ff0cb01170025001b,0x334851486d80ce213e00ff0144,0x18e026781d0,0x1d6237bc5fe8bc20faa19d827c8477,0x6f48668,0x472,0x60501ec,0x38e46f2065109380bd00e9019b,0xd8215cc25e439f0589,0xcbb,0x73703aa,0x33b461f89960e941ae02ec824a,0x45b0286,0xea21ac02a4822d8283,0x6840480]

private def p10 : Array ℕ := #[0x609096911cc0f7c1920094,0x1a0613600b70056,0x1aa232c83cd80b6,0x12a01cc435381a7,0x8ec0d1a0ec80690027,0x1240152,0x0,0x92b0f320d0812780f0,0x27a443187bd,0x357059b07a6,0x1bfc33083420166,0x1be031c060588b3,0x15802000189,0x3b4c39a84fc,0x30d8221,0x6218bc0122e1e9c0e20132,0xe7e1bc0198000c,0xa7512381f3033480ae,0x13fc26043b901c4,0x178c2a6835f0360,0x5f6,0x26d0215,0x6c00472082e0f800d5819e,0x127619180a10107,0x2ba850501b3,0x4c8,0x14802810213,0x118c21d00db,0x3be84ed092c0fac0a2811001aa,0x313025b,0xbf10ea21ce824503b5,0x255043d0137,0xaa612861a68231830c,0x149822a83d184bf,0x120,0x133807a001a,0xb2614a2264027980e3,0x19b611e00f6004a,0x154c1e743388138,0x70,0x569,0x1fe8305847b,0x1c840ed410800c0,0x30182b20484,0x39f0283,0x22b,0x39b86de0b8c,0x6c20aa212e80eb41130202,0x16a62ca853e80a0,0x32180e581b4,0x4d386740ab80f3817a01ff,0x1c8434ac6350ac7150427043e68524,0xc370d5a0c90165022a,0x659094b119a1a882c68162,0x74e,0x15c6132c205034e,0x7180a920eaa11e41eb81b2,0xeef0cfa085c0c980eb,0xa4811cc21740c58034,0x9e9,0x49903d1,0x3478166,0x1f740f4013b,0x31d03c50189]

private def p11 : Array ℕ := #[0xd2,0xc8113b0264041b0763,0x39cc7330db11ab8326c3ff0679,0x39505a4,0x174e25f02bb84e8,0x108409800ee,0x45e069e,0x28903588127,0xe41152a255c3570007,0x5e00acb12ca245c0e400d5,0x6ba,0x135c19a419601c4,0x4b485e1073808d408a00f7,0x1c042e4858d09840d8016b826b,0x235423183d5,0x31004ed03ac,0x36006590a3d0f2818f42498476,0x12a6239c3550257,0x1b602810501075b,0x22203e0,0x520097e103420501dd,0x12f0213436780f3,0x3be82a801a40344067c0bd80f9,0x4c4077e,0x187e2fc44cb06fc,0x99c13281bac2498118,0xaf212861a6824f0288,0x22ec2878068,0xb8e16ca15141ef81ab,0x2ebc5868134,0x7470df30ffe120414900e3,0x2c205370540,0x5e0898412300c140bd8043,0x28d433982ad,0x1c622b4c3fa06ba,0x75887fa0f240aa007a80b7,0x34904d48361,0x19a420a823e0054,0x273,0x638064e,0x138a1db426202c7,0x53a8974,0x1b281f8,0x358c4640176,0x7778761,0x7488e38149023982b60215,0x12482268135,0x5f906410bbe1634281811c,0x62c87860d1e161c13f81be,0x17602de81e8,0x57b0582,0x0,0x0,0xe6610001cf82a68291,0x3d1,0x79e,0x58d8401,0x268,0x5d100c8,0x0,0xbc013ec245c36a84ef,0x17b21800067000c,0x301c45587dd0ea407a40ea8006,0x1cde2b184fd0969]

private def p12 : Array ℕ := #[0x24c846808b20e0213081b00196,0x2b0001,0x6be074e02ec0258007,0x1330200,0x3a5c26f8037,0x1b9e1c7c3668131,0x354c6598114,0x18962fc05dc8681,0x387c0dd0124,0x369,0xdf819421b0c2b804f3,0x2fc437e01c5,0xe601a783228236,0x28b045a8779,0x37fc4410735,0x6060baa171c258c238014f,0xf9,0x61e068107680c9402a802c,0x12a015000948022,0x11b812241d6017b,0x194e2b384fc89a70ea01bf8339800d,0x193,0x2a580d180f0,0x0,0x9b80cc8147,0x35083e6878c,0xfb,0x9c2,0x55108d8,0x50789890ecc105009e8115,0x30f41498176,0x4d380bf,0xb611540276c47e86220c060cbc18301f3,0x98007520bf015701af,0x5db0781,0x7268a2a13d827604ce02a9,0x93a12320c0412c0240,0x3a18464056009800f280900117,0xd66,0x56d0548,0xb27,0x3148421066d,0xc9c,0x1764259013d00dc,0xc6314801f041d20268,0xbdb1212183010b01b1,0xc81156e27604800737,0x2f5c5e00679,0x2b583908449,0x180e2e1c1bd81e9,0xc76139a108412b80a0,0xc1417e625ac37905db0a340d8004e007d,0xefe17442bec1fd0276,0xcc10f1a0e9c19381fb,0x13ec26a02e18416,0x3b4,0x58b8972128e238034f029b,0x2b183150114,0xaa80d280cb011f,0xbc9,0x2f8c49d02bc056e04480738080,0x19642dd44398266,0x6dd8da215c0254c3c486aa,0x2eb841d0369]

private def p13 : Array ℕ := #[0x116a19541c18197,0x395070b0ca7189e14c41bd0013,0xc4513981eb832d063a0ab60430079804c,0x2a8019b,0xc1d0d261a043008055,0x320853a8a2813b2273844e85f4,0x1f2839a00cc,0x12f023c03bc8575,0x207,0x76a8470084408540b7003d,0x0,0x60a0abc0b220fb01ad0090,0x59688410a800fa00b000a4,0x27dc4c2012b,0x643,0x0,0x20a02ed,0x41a87020d6e080c0cb805e,0x3a1815a0023,0xd48197822c,0x65988ce,0xb4608a01088028,0x1534189830e8127,0x12c01d8,0x1c4e17fc2778448,0x4270244,0x6a4097907ac0da80f9814c,0xb3e,0x68b,0x5c8,0xb8a0d2613a00b40119,0xe06184c24b03820117,0x38686b30bfd13221ba03118471,0x309c5d2821a,0xd96,0x3a405d005a6,0x40c060409040be0131,0x48003c7,0x0,0x46c8630,0x1d,0x73c0de613ec19c42538097,0x0,0xc4a075403c804e,0x2c8,0xb0d12da25a43e106c40c3016181f98196,0xc0613bc229c44e0735,0xec913841f7c0e50105,0x11aa0d140b40042,0x6dd8ae00ec21a4c300010d,0x4bb0880105e09600bf003c,0x59507d4,0xef81ac43508075,0x2ad810c,0x77c0ed412141ddc08b0055,0x2ca,0x1cb4252c35104d7,0x2aa8137,0x2d0833a0197,0xd49,0xed5188629084cf099a11e4218023800eb,0x70f0a0f,0xefa0c62184c09a009f,0x7500627]

private def p14 : Array ℕ := #[0x151c28ec3c906e408680f8c1cc81e2,0x20bc3ee8316,0xc08155c250c40281d6,0x52b08cc0f5a1d481a781cf,0x106a1adc0ed810d,0xa510f50115c1f8034d,0xe2e16901d4024e,0x12f818b413c01f6,0x1b7834285f3,0x129c236010b01f1,0x6aa0845,0x39fc63a0652,0x865,0x2e444f480b4,0x3b445f684f4,0x14d826f838a866e0c3e132425e0437,0x8220eec18742e40005,0x37ec56f8331033002ac046803c,0xba617042a1c48d01ff,0x13221ba0332815e,0x2a081548257,0x1b84341051a,0xd39,0x1594199c2060131,0x5d90359,0xc8817b,0x6080a7,0xab704d4056007f806d,0x330c50d0525,0x2b583e702bf,0xef613de23e422380cc,0x368857e0aac0da20b7c12b817f,0xdab1494182c231843f,0x1bb610541aa8276,0x9c2127e1a5820300e8,0xe7c0a84093004b8042,0x5fc8b3814401fd02a581ea,0xefa15ec278837a,0xdf,0x61c,0xf6409640e0015b,0xa190ac20e580f8815f,0x1c061a302a20345,0xcf4164624584348789,0x39e,0xdc8197,0x3168531,0x5278009,0xd82130e18202a803a5,0x25c02680134,0x2d3c55c085e10381ea03698526,0x9d711ca209426201e2,0x21543e58522,0x859,0x23d812c024d,0x1f40387849a,0x23c80fb816f,0x4b18197,0x5f80a8e,0x0,0x493,0x1ad62f0408d8106,0xd29150016bc1718203,0x318458a09b8]

private def p15 : Array ℕ := #[0x2f401e3,0xbed16702a083ec850b,0xcb1141020dc34484c9,0x46808a90ff8100415a0127,0x16662cac47d088a,0x7260a640fcc111014d,0x5550a5c13d220043a00451,0x1bec2f302160049,0x61e82d3,0x161a18d830804cd,0x1dd8340824a03f806240668071,0x2ebc4e001f8,0x57807a6,0xd5a16c228cc3e38665,0x368464909db,0x0,0x156627583f28290,0xce2151e24781808029,0x2ea82c700f2,0xe3c17a82d904958062,0x28003ab870f,0x2b6c50d0103,0x323,0x5670374,0x77b01a0,0x26b0217,0x193432004a187a3,0x205013700a3,0x1bfc35bc686893f10941b9034b0578,0x65a80fb,0x916,0xcb0177c15a812c011b,0x2fe04a788790bb6143c12080df,0x18622c780aa0044,0x39b06028bd9,0xa3107780d7812681f5,0xbd40ccc0ea41cc01eb,0xf021d641e88165,0x23943018379,0x4170189,0x1ba0023,0x307453c895a,0x6970548,0x26f84b80715,0xad,0x2fc054708c410e2087410c81ba,0x2d04310828e,0x1dee38286f60c2916a6239045507e90faa1de4162015e,0x88c,0x6068011,0x1c9a2c50443863805c2050404a8003,0x9400d2e0bcc0d90084,0x6d78a8d13501aac316802c,0x4290653,0x164c0ad012c8027,0x3bc032700e0,0x7030c34131617f42a781fb,0x1d6e39786e6048d,0x9ef,0xe630c1615f02bb827d,0x7158b9e0fe813cc1ea01b5,0x8f80e4,0x17082abc5298806,0x1d4010280f1]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0))))

private def marked (d : ℕ) : Bool :=
  let x := d-37749658
  inBucket (x/1024+1) 13 (packed (x%1024))

private def upperSums : List ℕ := [68285807, 67273419, 67538272, 66525884, 67606560, 65522751, 65639569, 63555760, 62543372, 67276029, 59336139, 57252330, 56239942, 54272951, 68057346, 68174164, 66090355, 65077967, 67171031, 66158643, 64074834, 64191652, 62107843, 61095455, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 65411108, 63327299, 63444117, 61360308, 60347920, 65080577, 57140687, 55056878, 54044490, 52077499, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 68083826, 66000017, 66116835, 64033026, 63020638, 65113702, 64101314, 62017505, 62134323, 60050514, 59038126, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 64366167, 63353779, 61269970, 61386788, 59302979, 58290591, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 62918250, 61905862, 59822053, 67878761, 59938871, 57855062, 56842674, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 68440105, 67427717, 65343908, 65460726, 63376917, 62364529, 64457593, 63445205, 61361396, 61478214, 59394405, 58382017, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 63710058, 62697670, 60613861, 60730679, 58646870, 57634482, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 62262141, 61249753, 59165944, 67222652, 59282762, 57198953, 56186565, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 68144702, 60204812, 67132314, 59192424, 57108615, 65165323, 57225433, 55141624, 54129236, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 66557756, 65545368, 63461559, 63578377, 61494568, 60482180, 62575244, 61562856, 59479047, 67535755, 59595865, 57512056, 56499668, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 61827709, 60815321, 58731512, 66788220, 58848330, 56764521, 55752133, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 68319682, 60379792, 67307294, 59367404, 57283595, 65340303, 57400413, 55316604, 54304216, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 68346162, 66262353, 58322463, 65249965, 57310075, 55226266, 67009245, 63282974, 55343084, 53259275, 52246887, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 67690053, 65606244, 57666354, 68320127, 64593856, 56653966, 54570157, 66353136, 62626865, 54686975, 52603166, 51590778, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 68007155, 64799922, 63787534, 61703725, 61820543, 59736734, 58724346, 60817410, 67744912, 59805022, 57721213, 65777921, 57838031, 55754222, 54741834, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 68009765, 60069875, 66997377, 59057487, 56973678, 65030386, 57090496, 55006687, 53994299, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 66561848, 58621958, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 66588328, 68230790, 64504519, 56564629, 67218402, 63492131, 55552241, 53468432, 65251411, 61525140, 53585250, 51501441, 50489053, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 65932219, 67574681, 63848410, 55908520, 66562293, 62836022, 54896132, 52812323, 64595302, 60869031, 52929141, 50845332, 49832944, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 67776141, 64049870, 65692332, 61966061, 54026171, 64679944, 60953673, 53013783, 50929974, 62712953, 58986682, 51046792, 48962983, 47950595, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 68462927 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<37749658 ∨ 41680962≤q-156659319-u) || marked (q-156659319-u))

private def pts0 : List ℕ := [233894097, 233905680, 233922515]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [233928217, 233979777, 233990557]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [233992348, 233998195, 234032525]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [234043204, 234043255, 234044360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [234046141, 234076071, 234092282]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [234101525, 234205486, 234227392]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [234260203, 234266960, 234371467]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [234371525, 234371576, 234372000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [234372572, 234375305, 234375363]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [234379553, 234380371, 234383180]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [234383518, 234383713, 234384336]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [234388588, 234391738, 234391847]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [234392271, 234395825, 234399537]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private def pts13 : List ℕ := [234407480, 234407939, 234412066]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear13 : pts13.all clearQ=true := by decide +kernel

private def pts14 : List ℕ := [234418518, 234429148, 234429206]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear14 : pts14.all clearQ=true := by decide +kernel

private def pts15 : List ℕ := [234429630, 234449419, 234455369]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear15 : pts15.all clearQ=true := by decide +kernel

private def pts16 : List ℕ := [234455420, 234457647, 234458306]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear16 : pts16.all clearQ=true := by decide +kernel

private def pts17 : List ℕ := [234464229, 234477626, 234477821]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear17 : pts17.all clearQ=true := by decide +kernel

private def pts18 : List ℕ := [234478360, 234489732, 234489783]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear18 : pts18.all clearQ=true := by decide +kernel

private def pts19 : List ℕ := [234490612, 234501496, 234501588]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear19 : pts19.all clearQ=true := by decide +kernel

private def pts20 : List ℕ := [234505848, 234522599, 234533807]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear20 : pts20.all clearQ=true := by decide +kernel

private def pts21 : List ℕ := [234534231, 234536635, 234545583]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear21 : pts21.all clearQ=true := by decide +kernel

private def pts22 : List ℕ := [234557998, 234566565, 234569149]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear22 : pts22.all clearQ=true := by decide +kernel

private def pts23 : List ℕ := [234569258, 234570305, 234572987]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear23 : pts23.all clearQ=true := by decide +kernel

private def pts24 : List ℕ := [234617651, 234618558, 234626830]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear24 : pts24.all clearQ=true := by decide +kernel

private def pts25 : List ℕ := [234629481, 234631353, 234636952]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear25 : pts25.all clearQ=true := by decide +kernel

private def pts26 : List ℕ := [234652014, 234657132, 234683311]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear26 : pts26.all clearQ=true := by decide +kernel

private def pts27 : List ℕ := [234687465, 234690513, 234697624]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear27 : pts27.all clearQ=true := by decide +kernel

private def pts28 : List ℕ := [234741434, 234743215, 234747243]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear28 : pts28.all clearQ=true := by decide +kernel

private def pts29 : List ℕ := [234777532, 234804991, 234805042]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear29 : pts29.all clearQ=true := by decide +kernel

private theorem none : P.all clearQ=true := by

  change (pts0 ++ pts1 ++ pts2 ++ pts3 ++ pts4 ++ pts5 ++ pts6 ++ pts7 ++ pts8 ++ pts9 ++ pts10 ++ pts11 ++ pts12 ++ pts13 ++ pts14 ++ pts15 ++ pts16 ++ pts17 ++ pts18 ++ pts19 ++ pts20 ++ pts21 ++ pts22 ++ pts23 ++ pts24 ++ pts25 ++ pts26 ++ pts27 ++ pts28 ++ pts29).all clearQ = true

  simp only [List.all_append,clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,clear11,clear12,clear13,clear14,clear15,clear16,clear17,clear18,clear19,clear20,clear21,clear22,clear23,clear24,clear25,clear26,clear27,clear28,clear29,Bool.true_and]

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
private theorem micro0 : WindowCheck.clear marked 37749658 38277916 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 38277916 38851729 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 38851729 39423010 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 39423010 39938033 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 39938033 40425691 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 40425691 40866625 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 40866625 41252671 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 41252671 41680962 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 37749658≤d) (ub : d<41680962) : marked d=false := by
  by_cases cut0 : d<38277916
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 37749658 38277916 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 37749658≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<38277916)) micro0
  by_cases cut1 : d<38851729
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 38277916 38851729 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 38277916≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<38851729)) micro1
  by_cases cut2 : d<39423010
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 38851729 39423010 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 38851729≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<39423010)) micro2
  by_cases cut3 : d<39938033
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 39423010 39938033 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 39423010≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<39938033)) micro3
  by_cases cut4 : d<40425691
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 39938033 40425691 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 39938033≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<40425691)) micro4
  by_cases cut5 : d<40866625
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 40425691 40866625 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 40425691≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<40866625)) micro5
  by_cases cut6 : d<41252671
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 40866625 41252671 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 40866625≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<41252671)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 41252671 41680962 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 41252671≤d)) (by simpa only [Nat.zero_add] using (ub : d<41680962)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (37749658 ≤ d ∧ d < 41680962) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,range,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 9682797≤d := RankMinimum.floorD l hl
  have minU : 16250049≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤61895674
    change q≤156659319+78145723 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<68462927; change q≤156659319+78145723 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u ∨ q-156659319-u<37749658 ∨ 41680962≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 37749658≤d := range.1
  have high : d<41680962 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<37749658 ∨ 41680962≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := RankAbsence.answer
