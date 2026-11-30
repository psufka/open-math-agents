import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private abbrev cap : ℕ := 77161901
private abbrev rank : ℕ := 4
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([232169023,232174938,232187518,232189910,232214816,232225287,232272945,232275926,232317081,232320338,232341901,232343691,232344484,232359677,232415714,232435689,232436937,232437275,232438093,232439874,232448701,232457194,232457259,232469804,232491814,232507937,232520890,232542809,232570302,232591727,232591909,232602706,232624560,232634670,232651600,232653608,232693723,232696678,232712463,232811066,232812286,232831841,232840261,232891428,232924079,232924218,232942133,232944537,232945438,232953364,232962854,232983408,232997886,233000636,233007883,233022061,233027673,233056972,233091226,233150649,233153175,233163722,233164537,233182373,233191203,233203016,233247322,233257335,233273838,233311746,233340423,233391062,233400981,233402941,233410207,233436728,233459039,233487207,233494218,233508280,233509124,233520325,233520681,233520863,233554297,233608140,233634461,233663824,233810010,233821220] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 60911852

private def p0 : Array ℕ := #[0x21381d980fd,0xd23199e2b1c20a016b,0xb9c0c9410f8177,0x1be02ad047c8305,0xc000af,0xd861a2a2b742880267,0x75d8643,0x5830af014c4252c349023d,0x2a881fb,0x526,0x25b,0x3a4466b0c44,0xef4171c23943ab8689,0x0,0x53d8727,0xd1a0f9013b8064,0x1930222832e,0x33985ff,0xbd31254103010d81eb,0x2d6c4140376,0x6df8db71648224c2a08086,0xdd417f82bb00d2815f,0x6ed0c25148a25f01b98158,0x62e0aa1,0x2f4823302c4,0x14d414600bd,0x1c7e341c6420b080d8e15e81e280db,0x177e0f7c1c381bb,0x17b8291851080fd,0x1f701b38259,0x60387500d7c15441540110,0x38786318103,0x12e214c026e01e6,0x60209690f5c13d41dd01a1,0xb850ca00e9c160806c,0xcf7131025a81b000c6,0x1f3,0x62b06c8,0x6bd8c1815a4293020c82a2,0x131c1d002cf0497,0x5750566,0x65a8854,0x6610a3612541dc01ec,0x19f629481eb812e,0x14cc14f828a,0xdfc160825e0141,0x64a0bbe0f2c1de01dc82a1,0x389c260049b,0x359c54407df,0x397c3408327,0xc4417781b740ef8035,0x2e60331,0x59e07db0bc20f9011400cc,0xdac,0x771,0x8f,0x4168224,0x2b2434904c6,0x34b02040175,0xc6515ac246c34f0564,0xd8617962ee02158276,0x27980f2,0x0,0xab9]

private def p1 : Array ℕ := #[0x135e18041ac02d5,0x1d2c28ec10801f2,0x7658e7715520e6804b8072,0x133,0xed014f,0x1b02163015a0257,0x4ad82fc,0x255,0x4c187f1,0xca8,0x5fa894c,0xea51cb42ff05b302a7,0x33d41e60123,0x240c3cf81cd,0x140c1ca8118,0x6550aef0c8a18c82d78306,0x168a2ba035c0495,0x1a600a3,0x34800e1,0x2b90429,0x8660b1c14c41728288,0x36184a288f1,0x1ba82f4818380d9,0x775,0x1a68006,0xc26,0x76b0add,0x1fe8283,0x34803e88587,0x0,0xe5c1b922c802f005b9,0x309445f876f,0xd1a12f61f001be8024,0x5cc02b6,0x2b4821c,0x244c43705bf0ac406e4099005f,0x2b3434984ba,0x34d848788f50bc20e6c19c010a,0xb14,0x386026382e0,0x9e1,0x27d826b0095,0xd6415742ae02b4,0x43085b8,0x3fe8753,0x37e86e18aad,0x1dfe2c543c4824a,0x15341fc42020001,0x6160246,0x2e3027b024d,0x17da2ef01a30339,0xda711401e5011d0073,0xade0cea18e430903cc,0x2f08140,0x35c,0x1c3831840868040,0xf601ae01b782e1,0x1a542dbc4e2058e,0x892,0x52d,0x4c3,0xe62180c1b501498164,0x2b2c15180cc,0xf001a8a2ce85048277]

private def p2 : Array ℕ := #[0x1ccc27442938455,0x7128c6a,0x0,0x14b61a982f381a9,0x5a7884f0f5210681ed0171,0x31b02cf,0xc9212fc11ec1b5831a,0x1bcc33f00fd80b3,0x7248ba0,0x61f87dc,0x1b6c2ad0381,0xd2616181c38132,0xb60132817a42e8043e,0x4f8,0x1aec2d005190375,0x1d5c24300d8,0x326c310014e,0x1d383510362,0x1efc24180ad,0x38a45d8844b,0x3720576,0xeb,0x1b2830d026a8061,0x73d0bf2092e0e9c1a882cb,0x1662164810681ee,0x30181b4812b,0x4300534,0x1c7435cc63703f9,0x33782d1,0x3b206860a78117c193c1d302b2,0x325456d0216,0x53d08bf0f08144c0e00015,0x6a6,0x5e,0x0,0x5cf080e,0x161426f01b0811c,0xbbd07760e580c5805a,0x472862b,0x2bb,0x168621a0202815c,0x20380560008,0x29444fb0348,0x2d5854f,0xe7719781a002c602e3,0xdb416161ca421b834d,0xccc17322dbc58888f00fda1cc824d01f1,0xbf2,0xc91184e25082678338,0x554,0xb4c06720ae810081fe,0x1c4431d8392,0x33803c7,0x26cc12e0101,0x1aca28c02ca82ec,0xad514561e8021b01a2,0xcdb,0x5df0202,0x0,0x19da16f40f501cb,0x1bca11ec1f28285,0x1bd62f285a104cb,0x4ff0182,0x39b044b]

private def p3 : Array ℕ := #[0x0,0x1d2233584f285fd0b160f101b381ac,0x336019e,0x6a1,0x1a962db03f8812b,0x68505c6,0x18b,0x5700451,0x0,0x59306f4,0x66e04a5,0x5ff87550c6a14a40740094,0x3a3870e0a5c,0xd60,0x392847c,0x9bc0db60f241cf820f,0x68388d70f4219e43170280,0x15081ff423c03cd,0x20b830d,0x202815c,0x3a8022b03d407000b10077,0x7360572,0x6dd0b7412f2249417100e2,0x393,0x18461a5c2928199,0x58f,0x200c2ad050e07840db808c80c5,0xd361a6a2de8588806f,0x468016e,0x173c1d58105807c,0x19e41960184,0x288c4f9890810d015681588199,0x2f745110070,0xbce12ac19f00b1,0x436,0x2ce85580878086c0c980f3,0x426004f,0x3938709035d,0x607,0x4828327,0x35404c7,0xe91142a20d01f9839f,0x39505d58a2a,0x111,0x9,0x19382b8422f01b5,0x7568b4214d822643a485f40b1611cc0e501b9,0xcfc18c8294c452834a,0x618,0x250,0x2ee023682e2,0x35c424e03a9,0x6e0026e,0x63f88d0,0xaa80c020d6016d8017,0x511,0x178,0x1d0a107c0b38081,0x0,0x39546998122,0x1b762c4838a048f,0x35e85b984a4,0x6968c3a,0x5a705f5]

private def p4 : Array ℕ := #[0x18be2a902ad8402,0x28d01cb,0x59d88d30d0614901ed00a6,0x886,0x61f,0xef31a9e2e503190289,0x1fac03f8073,0x2f40026,0x31c05c00ab5154823a437c8471,0x0,0x5a10a95130e24102428268,0x6f6070f,0x2f4852e0575,0x30e821e,0x1c50233c28d0235,0x35f856a89ef,0x3fa07d00e9412940fe0003,0x48206b4,0x0,0xfe6173428f0132,0x1cdc2f142738193,0x59d0718069a0ad411d80a4,0x21e0084,0x1b1e2f0c573091a,0x4b6860e,0x18c22f784e689b810721b341e10341,0x5f50062,0x139e14bc1b182d0,0xd28,0x143c200816d,0x1b5e270c1c50189,0x26b016f,0xcfa11c40cc8097,0x32a025300e0,0x2060163,0x3a7c1e581c4,0xeea1c2832e85e9037e,0xb7f,0x6e00bf4146a09b407a80e5,0x1d0,0x373064909a70dfc186c1b90192,0x33f02a2,0xc21,0x51501e5,0x138615b02238147,0x664,0x11241e08106,0x11cc1b081ca,0x61200e6,0x130c25d8484043d,0x1bac2d004c28588,0x515036d,0x0,0x3cf077e049808b00a8,0xa76,0x13b019300e50188,0x64d81da,0xba41468265c3e58198,0x3b345f904bf074a0c3c10b00f4,0x21a4423055b,0x1a04230443680f8,0x6f3070d0d360f8010a0137,0xbc00efe18ec2520392,0x1dfc0ac800f0009]

private def p5 : Array ℕ := #[0x174427a03b5023b,0x394862f8a59136c161827b8020,0x50c85bf,0x5f80a35,0x1c0810001f80382,0xba01408170c1ff8002,0xdd6129023101b9,0x31c858a044e07e00d20163,0x2db04f109b1,0xe70196a17a42780340,0x0,0xce717362d1c52301d0,0x10441c80245,0x66c,0x9e4083a0f18171825c,0x4ae86c2,0x34cc648097210c009c80c38115,0x0,0x1a1e32105648ab814cc22284270237,0x1e4,0xd76,0x1e102498039,0x14042578258,0x1bc0322c64509e2,0x3398449861a,0x7408c570db41a4815a807b,0xe200a500598004,0x12f010ac21502a9,0x2cc8472872f,0x35003f7,0x30dc4ce06f3,0x626072c0dae0bac0fa8118,0x63802d2,0x368c6a00afa,0x133013c,0x219c3948437,0x2e081088174,0x291c2a18532,0xcbc,0x2ad01580007,0x1fe,0x5f88086,0xe081a7827a034a,0xcc,0x14761b442d9026f,0x27341c88296,0xfc80178002,0xc1e0c5016b025c8306,0xdd4,0x4dd8097,0x9fd,0x1cb821fc1dd0316,0x2ff448b84d0,0x0,0xa620e9017b4170819d,0x412,0x37043ff868e0cd20d8008d00b7,0x44983ff,0xb97,0x31785518a41,0x3ba05da066b,0x35382c6045105b80b6c08c0033,0x37d82f00337,0x0]

private def p6 : Array ℕ := #[0x1aa012a,0x32903ee058f,0xc180a2,0x6fc89ab,0x2f144fc8072,0x330023b8444,0xef1152e285042c82c1,0xfd01c8814b,0x1b28199,0xdf,0xea61afa2c6856a0237,0x26ec21b80e3,0x747830d,0x30885a7,0x2bbc28e8110,0xc5c1010121015b,0x116a1e282298012,0xc4a16ca2a3c4b9020a,0x22e4293808c,0x0,0x1c782a90009,0x599888a0fba1da4228826f,0x425,0x117c1be431f85ce08e60b0415a000c,0x4d4804e,0x37d06d709a10c8414441698116,0xe57192a29ec22e824e,0x0,0x5d20ac6156c1cb82a9,0xfa816c8141,0x36f0435,0x909,0x1ad2313059d0ac0,0xf4,0x10281f5,0xd61,0x5b20b461512142426680e1,0xcee,0xb98,0x2f5,0x258448c0257,0x26cc39b848e,0x858093004a,0x15d028084668471,0x1a682de44c2841b05b603a005e00b8,0x551870f,0xee61a562a5421f0178,0x1c2836680eb804c,0x1e70125,0x421,0x1b442818235,0x6cc0298,0x0,0x75a,0x41f,0x18761cec0db00e0,0x7090d6318ae28004e8897d102c1f083b403f4,0x6678664,0x370853405a7,0x1ca62ea81c90184,0x49e859e,0xd5c16d226b838c046f,0xef609620b381040185,0x173e2d142f983ff]

private def p7 : Array ℕ := #[0x74d80dd,0x4ac88ee0f4a146028784b1,0x971,0xa10066e0b9412700ea,0xac1,0x1c7037142fa80f9,0x39a02480433077405fc0888003,0x19b433386440af01538211c3f98125,0x261,0x142c22042ec0565,0x1d0813580da80da,0x29b445907d20da20a4011e0027,0x32205fd8a8213c6277c4638749,0x9c4117c0db0021,0x1cf22f6458487df,0x74803b7,0x428,0x970,0x16fc1bc81ca,0xa3f,0x19be0f4c1be00e6,0x25342f383eb,0x18082c8456682c6,0x15c029d84e3,0x22c841f80e6,0x8e2,0x5c608e3,0x39dc65c8ba1164623e0316014a,0x248045f,0x296c5240763,0x1b900cb0154024c,0x303433f0341,0x1c02324856b8166,0xca6129012c81fb,0xa4009e,0x141219581fc03ad,0xaef,0x6548196,0x577,0x1a9,0x61,0xe42177a2ce437c06a4,0x5e90112,0x20b00a9,0x0,0x7670b040b640a080ed,0x29e444800a6,0x1b622c203ea0675,0x13540ee8199,0x903,0x35a04db868705b2093007c0030,0x29d02a880ba,0x10b21d50115015a,0x84b,0x1a06120c18e0157,0x2ecc4cb0770,0xe25,0x2ce04e1,0x22e03420330,0x1a741a98136,0x1e502d982c904aa08e80b9011e,0x7a9,0xde2,0x8e9]

private def p8 : Array ℕ := #[0x5ee81dd,0x315818501f2,0x13c625a41270216,0xaab,0x38b42458292,0x6958431,0xdfb185429bc0940109,0x1ce,0x153421d832785cd,0x5a,0xe1b11de18b42080220,0x61b0514,0x4c28016,0x6d58d3c173e2dc054108c7,0xbc3,0xeb7181c2c8c2a8820e,0x223,0x26e419f81c4,0x0,0x4e708130c9c15b01e182c3,0x47f05e0,0x1c583524550040207c60f140ac80ac,0x31c02b681a3,0x8a7,0x4f0008,0x21d427480c5,0x307,0x0,0x18942e8454788f8,0x55a0204,0x48e,0xc17,0x9b0127a18641ce0341,0x1a5,0x15da21103e1059d,0x1230074,0x35e853888b60c2e10cc1c300dd,0x53d,0x15c814680c8,0xbf8147a20881bc02a7,0x6448497,0xfc,0x71d854e,0x6c00d6917a42b0017f02e7,0xa360b70113021480c0,0x420,0x1de22b5c2ed803a,0x19142a644af0509,0x2c5023f81d6,0xb1e,0x33c42900277,0xb9011ce0edc0f8010b,0x359c5880955124c234840102ba,0x9bc,0x345c53706b7,0x37e066e8c0c12b025443ee0330,0x8fe0a0e13cc0630072,0xabe,0x1b3412dc14e0295,0x195e2bd039307030c8c11f41cd00f1,0x37c040002c1,0xa64116a11c412f00ce,0x61c07a9,0x4b0]

private def p9 : Array ℕ := #[0x627,0x551,0x5e08a7b0fb207c80c300e0,0x6178986,0x6f5,0x35203198307,0x3700076002f,0x4e107e1079e0e801a60113,0x1a0432f04eb813e,0x45f8131,0x1b9c2c943ab83cb,0x7108162,0xe0512461d2c382853809440b101380177,0x1870285c4b8808e,0x2b702da,0x26504350085,0x3b1072b848c,0x49f88a20d0013f8230045c0774088c0db8111,0x63009a4,0x13a409a00a1,0x2434332056b,0x51f079806dc0cf81298042,0xa500fb40b28144,0x354053c016f,0x48f80ad,0x37fc4ce81e1,0x165c245821e03b8,0xef8114410c000d,0x17ce22081b400bf,0x293c441813d,0x1f141af80b6,0xdfc12420d800bf810f,0x9220fac1c38375,0x27344b90145,0x220840e,0x127c21142f3859c,0x8930d8e0c7010e0094,0x20dc2e6841e,0x3b280a8,0x0,0x140c10900cc,0x280,0x35d465d04f2,0x3090399,0x13ac129820b83f3,0x6898cd2142621601c80013,0x17200d08028,0x2ab43320661,0x107c0bb00af,0x38d8472,0x43b005f,0x1d3227bc27b024d,0x585,0x53586ac,0x20342d50285,0x69b85f2,0x15881aa,0xe59,0x0,0x4fc883e0f001a6826b808f,0x19da2cc84448094,0x22882fc80c9,0x2dd83ef,0x3dd0450]

private def p10 : Array ℕ := #[0x695074c091a0e88169017f,0x69c0042,0x5bf899d0a4e0e9c11c0128,0xa0,0x1c4e35144f7873a,0x0,0x3550489888510881aac18f8095,0xd46171625f048f824f,0xc78126,0x275c2638287,0x163021bc3d8806c,0x38305b18ae0,0x8d3,0x4dc8177,0x3b182b8,0x49185ac,0x0,0x10080de0159,0x97e,0x5ed00c3,0x50f830e,0x16be26142fc801a,0x399468b0bbc,0x234817e,0x5cf89cf,0x1692282419802be,0xe3d13c422a4302851d,0x6938b6c,0x15802414228833f,0x252c15a81a9,0x313c39d0049,0x4098356,0x289c4e30433,0x62c0375,0xe741870183,0xcf9169a18d012e01fc,0x14f223903c78166,0x1d2c2a4c11e0051,0x0,0x7480cd514c60bb416882c1,0x1c08157024581d0,0xccc,0x39185ce8040,0x7310bdf14dc24d84598619,0x1c8024183c1,0x1428166c19181dc,0x312845385e6,0x6fe0b8808b0028,0x159a299429e8169,0x380022e81b4,0x0,0x95f115a11001038058,0x179e14581368205,0x0,0x1c1834182e38333,0xdb2180820202cd804d,0x7160a6d11d81d541b20216,0x1cee2d3c2c0853b,0x18202e34472074f,0x13ac1d2034f,0x6c888750d40173025b020d,0x3b7854e8a49,0x2a6046e04b7065a0a580f80020,0x1eec0cd005a]

private def p11 : Array ℕ := #[0x21782470015,0x3a181bd,0x187230d42708238,0x151c26f8223,0x2a0,0x6a20814,0x1938017,0xbc6,0xb9e136420181d5,0x5df019e,0x33f0015,0x4bd08a609ce073c0ca80dc,0xa4e,0x1f9c19300b4,0x0,0x59c05a2,0x59c8a3d113c19ec24b81ee,0x2d382890230,0xba,0x0,0xde803e,0x4fa8022,0xb6,0x4408170,0x176e29243eb828e,0x33e40d90074,0x0,0x7f3,0x1e543000357,0x18fe231c1ff8255,0x551,0x36844bd04c8,0x7e80c380cb013081de,0x4440067,0x14021ae831b801c,0x12d818c00f5,0x6678021,0xd5e,0xe85199428a422501a1,0xa5e,0x6e585b6,0x260c4b401ca,0x39d036c0262,0x3188251,0x60e83ad,0x4368108,0x6a3814a,0x10781de,0x2710341,0x5bd89c00b5210001c60074,0x3c804e7,0x24041310096,0x0,0x33ec23d8134,0x8e,0x4a704db,0xc42,0x3a202f6,0x0,0x770030,0x4f707c40d7c06a00b6,0x4770152,0x238,0x0]

private def p12 : Array ℕ := #[0x64d09f1,0x2c4c3e08306,0x1ad82f6c4ca87da,0x6628c9b,0x43a,0x0,0x1fcc3da850c,0x6c409470bb0165421d8094,0x957,0x37d,0x2c2435c03c8,0x33d83e886bc0a500e4009400e7,0x18d807a,0x17e21ec03ae0044,0x2a3846982f4,0x66582ec,0x165e25d02f00185,0x55a080b,0x2d384a40042,0x0,0x6c78c0e146a27542fa05a0,0x3f30254,0xc9d142a20a838a81ca,0x31f05d60011,0x1534285432b83ae,0x78c,0x20081e0821c,0x50b07680c7217d420e034c,0x73981b5,0x2eb44820132,0x1b3035d02d38293,0x189c269422f81b6,0x2b9442606e4,0x345852d89e810c20d341a60218,0x228833f82d0,0x37941f7005a,0x4f00831,0xcef155a12900fd8188,0xbac07c8042,0x4e186900d1016141fa8164,0x6ba06a5,0x1c702cf44f786ab09ec0c58176024d,0x6ad0b9f0ff81bd83130372,0x2478163,0x6620bde,0x110217602aa8086,0x31fc3ae849006380b200f100b3,0xa6f1168186818b82f2,0x3b3,0x21,0x6b08534,0xcba0d7812d0121015e,0x9fc10821354231007f,0x300c538831c,0x85f,0x105,0x379829382bc,0xe7917b82f4032603a3,0x5c1843d,0x6040783,0x13da25b845a88b2105e1ecc2c30125,0x1b8a18641668276,0xb8e11ca17301918066,0x24403da8361]

private def p13 : Array ℕ := #[0x6bd81f5,0x1ca8364864c8856101c15941dc011d,0xf341970094,0x58d889310e40d640ff00b0,0x0,0x3ed829f,0x136,0x160415d8039,0x1d54252439d867d,0x1bd410d81c50009,0x0,0xc3f151a21803f20298,0x0,0x2efc2fe8014,0xfe81ec,0x24e022d,0x332841f81f0,0x1bea2c144a5046e,0x2d301c5022f,0xe930fac0e981c98280,0x323c38982d0,0x3fd0558,0x5dd,0xc23,0x3b2,0x363c5ea0a7d,0x6968abe,0x7588d9519ec2a0450480c2,0x0,0x263021d,0x1c081dd82c604cd,0x5c6099412101108043,0x30904bd8796,0x0,0xdda17b2218442683c0,0xc43,0xf100ef81db,0x723,0x2bd0250,0xd180f8c1750137,0xeae196830143de87ad,0x1f08352816c,0xd27,0x0,0x32704f7,0x33406288ad0115a223c3d38695,0x3b804fb,0x18aa284442b05f1,0x1f383010203,0x514869a07e209c006f0006,0x5bd8adf0d40064006f8040,0xbd6084007a0091,0x0,0x854,0x1af42e2031b,0xedf,0xca810da181c0e3019d,0x850,0x5ab0778,0xe91,0x5b489d7132c24042ba823c,0xb50,0xb30124423a844383e5,0x225]

private def p14 : Array ℕ := #[0x56286cb0d28152811d010f,0xdb912bc0f981a3805a,0x82c06d60b40061008a,0x40d83cd,0x8ac,0x17d4246846e,0x14bc09d40b88065,0x4d18304,0x215804c,0x38c04778319,0xc0f156c278c29901fe,0x4fa8081,0xe1217b02a102200295,0x5b081f2,0x13fc12b0183,0xd80,0xc38151c262839986210a9213d41bc0224,0x1d7a36281ce0364,0xb2512d418582ca82da,0x1ff8121,0x29d812a,0x370c37082a6,0x31f41960288,0x19a22348193007a,0xbce,0x20302b184d8,0x7420ccf19921adc34f03bc,0x2d2c38d0471,0x0,0xea717a4150c298045d,0xd2e,0x373032904fe,0xdf315e02b2c49a8738,0xc441718266c4780647,0x33081c08028,0x68688150bca15b020200b9,0x17e82110181,0x5f18a1710b00f901358090,0x6578482,0xab5,0x41e815b,0x67d0665,0x1c4a1d2c22d844f,0x27103a70402,0x578002,0x7430c500a8c14e0131,0x7388644,0xda5181e25980cb8164,0x31d459d095112421b280c78034,0x27382fd03ab,0x47b08460c2206400a580d5,0x1d781b2,0x2cc807a00f1,0x0,0x6f805f,0x1ed8074,0x461880a,0x729,0x3f10040,0x0,0x30f006f8063,0x6d48a21,0x3100326843e,0x27142c6820a]

private def p15 : Array ℕ := #[0xc750d0a0f7018d00a2,0x475854908d40f880e080be,0x7f2,0x10980f2c1b102bc,0x52c889e,0x0,0x80f,0x295,0x2ef,0x636,0x70f02fc,0xbab0b580cf414200e3,0x6398300,0xa5a,0x193e219c2df026a,0xd6515661ad82fa034b,0x1b3e2f9041187d80d78126c2098261,0x5660817059e07e80638015,0xe68007,0x2e645bc08cf,0x2d384c2,0x33903a38260,0x2c6,0xe060c380c6015e8017,0x910,0x2420289,0xef0012,0x2d30182,0x59280b0,0x898,0xb2e0f4418942680026,0x1d7c38e060a86ed,0x5b184d4,0x0,0x1ce62ea419082ce,0x12d222043de065e0c3a17601fd035e,0x1b8830244350291,0x2b7c2fd03f8,0xde3,0x21,0x3af01c1,0x1bc030944cf87e4,0x880,0x4b30546,0x0,0x682,0x3bbc2b9044b,0x17ee1e900d08106,0xb06,0x113e16a01a2021c,0x22c831c0139,0xee318742d1017980ab,0x7c2,0x780,0xc66188e2aac11a8097,0x2528341811d,0x77f8c56157c20543718074,0x33703d401c9,0x0,0x6858335,0x18de1a7c2f4825e,0xc1914dc272845987250d2211f022b833b,0x5c203e0,0x770]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0))))

private def marked (d : ℕ) : Bool :=
  let x := d-37749658
  inBucket (x/1024+1) 10 (packed (x%1024))

private def upperSums : List ℕ := [67273419, 66525884, 65522751, 65639569, 63555760, 62543372, 67276029, 59336139, 57252330, 56239942, 54272951, 66090355, 65077967, 67171031, 66158643, 64074834, 64191652, 62107843, 61095455, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 65411108, 63327299, 63444117, 61360308, 60347920, 65080577, 57140687, 55056878, 54044490, 52077499, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 66000017, 66116835, 64033026, 63020638, 65113702, 64101314, 62017505, 62134323, 60050514, 59038126, 63770783, 55830893, 53747084, 52734696, 50767705, 64366167, 63353779, 61269970, 61386788, 59302979, 58290591, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 62918250, 61905862, 59822053, 59938871, 57855062, 56842674, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 67427717, 65343908, 65460726, 63376917, 62364529, 64457593, 63445205, 61361396, 61478214, 59394405, 58382017, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 63710058, 62697670, 60613861, 60730679, 58646870, 57634482, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 62262141, 61249753, 59165944, 67222652, 59282762, 57198953, 56186565, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 60204812, 67132314, 59192424, 57108615, 65165323, 57225433, 55141624, 54129236, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 66557756, 65545368, 63461559, 63578377, 61494568, 60482180, 62575244, 61562856, 59479047, 59595865, 57512056, 56499668, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 61827709, 60815321, 58731512, 66788220, 58848330, 56764521, 55752133, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 60379792, 67307294, 59367404, 57283595, 65340303, 57400413, 55316604, 54304216, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 66262353, 58322463, 65249965, 57310075, 55226266, 67009245, 63282974, 55343084, 53259275, 52246887, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 65606244, 57666354, 64593856, 56653966, 54570157, 66353136, 62626865, 54686975, 52603166, 51590778, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 64799922, 63787534, 61703725, 61820543, 59736734, 58724346, 60817410, 59805022, 57721213, 65777921, 57838031, 55754222, 54741834, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 60069875, 66997377, 59057487, 56973678, 65030386, 57090496, 55006687, 53994299, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 66561848, 58621958, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 66588328, 64504519, 56564629, 67218402, 63492131, 55552241, 53468432, 65251411, 61525140, 53585250, 51501441, 50489053, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 65932219, 63848410, 55908520, 66562293, 62836022, 54896132, 52812323, 64595302, 60869031, 52929141, 50845332, 49832944, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 64049870, 65692332, 61966061, 54026171, 64679944, 60953673, 53013783, 50929974, 62712953, 58986682, 51046792, 48962983, 47950595, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 67479105 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<37749658 ∨ 41680962≤q-156659319-u) || marked (q-156659319-u))

private def pts0 : List ℕ := [232169023, 232174938, 232187518]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [232189910, 232214816, 232225287]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [232272945, 232275926, 232317081]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [232320338, 232341901, 232343691]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [232344484, 232359677, 232415714]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [232435689, 232436937, 232437275]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [232438093, 232439874, 232448701]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [232457194, 232457259, 232469804]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [232491814, 232507937, 232520890]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [232542809, 232570302, 232591727]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [232591909, 232602706, 232624560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [232634670, 232651600, 232653608]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [232693723, 232696678, 232712463]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private def pts13 : List ℕ := [232811066, 232812286, 232831841]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear13 : pts13.all clearQ=true := by decide +kernel

private def pts14 : List ℕ := [232840261, 232891428, 232924079]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear14 : pts14.all clearQ=true := by decide +kernel

private def pts15 : List ℕ := [232924218, 232942133, 232944537]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear15 : pts15.all clearQ=true := by decide +kernel

private def pts16 : List ℕ := [232945438, 232953364, 232962854]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear16 : pts16.all clearQ=true := by decide +kernel

private def pts17 : List ℕ := [232983408, 232997886, 233000636]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear17 : pts17.all clearQ=true := by decide +kernel

private def pts18 : List ℕ := [233007883, 233022061, 233027673]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear18 : pts18.all clearQ=true := by decide +kernel

private def pts19 : List ℕ := [233056972, 233091226, 233150649]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear19 : pts19.all clearQ=true := by decide +kernel

private def pts20 : List ℕ := [233153175, 233163722, 233164537]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear20 : pts20.all clearQ=true := by decide +kernel

private def pts21 : List ℕ := [233182373, 233191203, 233203016]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear21 : pts21.all clearQ=true := by decide +kernel

private def pts22 : List ℕ := [233247322, 233257335, 233273838]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear22 : pts22.all clearQ=true := by decide +kernel

private def pts23 : List ℕ := [233311746, 233340423, 233391062]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear23 : pts23.all clearQ=true := by decide +kernel

private def pts24 : List ℕ := [233400981, 233402941, 233410207]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear24 : pts24.all clearQ=true := by decide +kernel

private def pts25 : List ℕ := [233436728, 233459039, 233487207]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear25 : pts25.all clearQ=true := by decide +kernel

private def pts26 : List ℕ := [233494218, 233508280, 233509124]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear26 : pts26.all clearQ=true := by decide +kernel

private def pts27 : List ℕ := [233520325, 233520681, 233520863]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear27 : pts27.all clearQ=true := by decide +kernel

private def pts28 : List ℕ := [233554297, 233608140, 233634461]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear28 : pts28.all clearQ=true := by decide +kernel

private def pts29 : List ℕ := [233663824, 233810010, 233821220]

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
    change d≤60911852
    change q≤156659319+77161901 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<67479105; change q≤156659319+77161901 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := RankAbsence.answer
