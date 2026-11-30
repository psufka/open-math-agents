import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private abbrev cap : ℕ := 83595395
private abbrev rank : ℕ := 4
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([236491748,236529817,236538752,236538973,236613294,236639983,236688203,236707110,236714534,236735329,236858666,236964850,236971171,237013240,237066202,237073738,237145761,237157412,237157699,237157894,237160298,237207840,237208054,237312756,237313861,237324469,237355094,237370386,237387518,237409635,237431021,237471255,237471356,237520005,237612275,237612562,237613380,237620023,237621522,237626459,237889976,237892895,237965862,238015327,238081176,238115340,238123999,238170282,238187630,238202616,238220228,238253775,238275003,238287249,238291578,238365578,238384434,238396631,238464712,238625165,238638701,238649013,238649546,238767329,238867719,238876286,238902364,239002954,239017875,239041152,239188659,239195168,239281696,239287222,239302612,239323541,239339039,239366380,239444847,239546514,239577268,239639252,239785811,239897676,240000623,240034986,240152606,240253173,240254714] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 67345346

private def p0 : Array ℕ := #[0x0,0x772,0x117,0x1a1430a0226,0x3,0x1d4,0x12fc1e9004e,0x11f,0x2c600fe,0x1db,0xca8142421480f9,0xc4,0x23e838e,0x18581b98108,0x0,0x0,0x4d,0x73d0cc00e3014201e6,0x2f98393,0x0,0x217010f,0x29f8230,0x0,0x6f9,0x5430a34112c1c38348,0x596,0x231,0xd2e13ac20282c9,0x73809c00f7013a80ea,0x146426b847e,0x0,0x70709dc10f017e81ba,0x1a9810f,0x1d802e080a7,0x549,0x166c1dd032405ae0b0c13e000c,0x8f40ff81ce80c9,0x3828013,0x2600311,0x0,0x3ac8048,0x0,0x6f20cb015c82b602a2,0x257,0x34305eb,0x34f8233,0x44f05840ad011c0045,0x382,0x5620a86139c10a01bb,0x36486b6,0x32d0444086005e407e803a,0x10b020e0103,0x12a408980c5,0xc8e189c14c8286,0x1df818d8061,0x14d018901bd,0xff,0x22b004e,0x34e,0x0,0xb700aa,0x16f027c042f074a09e81240017,0x0,0x654]

private def p1 : Array ℕ := #[0x0,0x2e2,0x599,0x30b0280,0x20301e1,0x0,0x23f81e6,0x4aa,0x1188204,0x4bb,0x76d081e057807f804f,0x16d8217,0x1f38184,0x0,0x33d,0x42e,0x612,0x2f9,0x10b,0x30e0215,0x3a604260788056001f,0x112,0x30b8007,0x0,0x84009700db,0x2cb,0x20481e7,0x678,0xfb004a,0x16d0255014c,0x59b,0x1810248,0x11a0111,0x3b506ec,0x0,0x144c1c0034f,0x5b0036,0x3450174,0x2ac,0x27980e3,0x0,0x3340633,0x76,0x0,0x0,0x146c0e40146,0xe5c13141da80a7,0x2d903a1,0x69b,0xeb,0x36481cb,0x6080af803a,0x3138172,0x363814c,0x3be0299,0x0,0x35e8244,0x39885eb,0x24c8244,0x94,0x0,0xd180c0410a01bb,0x690,0x1c2]

private def p2 : Array ℕ := #[0x3100258,0x11ac219025c,0x27682ef,0x3ba8042,0x3d5,0x22b0406,0x8500bd,0x16e809000ef,0x2e98404,0x20783b1,0x0,0x9180a0,0x9ec11b81940003,0x1294055802c,0x4dc,0x0,0x30803c9,0x18c8075,0x10740b40068,0x47f,0x2e180d8,0x1dbc1d9822a,0x393825c,0x32d04e7090e0a48089004f,0x0,0xac80cfc14d8101,0x2dd04e7,0xbe40b800b7,0x14c,0x3248134,0xd5c110811000b7,0x1df42ba8254,0xefc16a824301e2,0x58a05bc075408f002d,0x63c0bb614341648012,0x2270245,0x17282900056,0x158,0x5f4041807a40de01ab,0x3520686,0x9580dc00cd00f0,0x3938422,0x106411201c4,0x256,0x37f06a9054207fc0a80127,0x99411c41be8224,0xdc41ae432205c6,0xe2e180c1948156,0x2cc028b,0xaee0fac0bf8116,0x187c1448214,0xd1a19d023301d3,0x162801b,0xacc0de418c0006,0x77a,0x1374258030705ea09741220012,0x2c78155,0x1508136,0x181c1e18016,0x69,0xbbc16ec275015f,0x1ccc14301ef,0x22f02c3,0x5d4]

private def p3 : Array ℕ := #[0xdc816e029b80ba,0x12b41fb0381,0x5d308760d00074002e,0x0,0x134815a0111,0x1c0006e,0x18741d88192,0x0,0x99a116821e02a3,0x12dc1f8024e,0x133c2288032,0x0,0x3f302560274022800c,0x0,0x1d040ac80d3,0x1c9435200dc,0x1c902a10301,0xdcc0cd8105,0x0,0x0,0x15d8075,0x385,0x16042a70295,0x2e38519085c0ddc111811a,0x1b5c2ae80bd,0xc7816f82b102f5,0x151,0x1050179,0x1e882a7,0x20c,0x0,0x6af,0x18d830884e0,0x2b6,0x23e819e,0xa1810e8214003e,0xdd213c810301e1,0x35d80e9,0x6860b361390143804d,0x31b81bb,0x1ccc36784c7,0x2be,0x2dc00b4,0xb5613f020a0207,0x2de0407,0x6f2,0xdd,0x257010e,0x5bd,0xc2c161023a,0x19e42b58402,0x1da41b9834e,0x0,0x9dc06e80a880ef,0x1e8013b,0x18d013381e9,0x31c0555,0x725,0x1c60351866909200fac1ba02cd,0x571,0x1040125,0x1f203a0,0x186c1740239,0x72a]

private def p4 : Array ℕ := #[0x39b042f,0x1ef,0x35b,0x13d0233,0xcb615d41830045,0x71e0a7a0aa009f80af,0x667,0x15d,0x356,0x377,0xdd61b782620237,0x6cf06ea0a4809d8106,0x6f00d281a1c2a8850d,0x23f000a,0x0,0x717,0x9620e8c1320257,0x26403ac,0xbde0f9c1c6016e,0x1b882d48473,0x0,0x0,0xb280df80fa,0x179,0x674,0x18c41f703a4,0x7690b940aa010000c1,0x93,0x17ac122021c,0x3ed,0x9e4122c0cd00d7,0xc3c14401e883c4,0x519,0x25502db,0x5b,0x1ee,0x0,0x92c0cb012400c9,0x2e6,0x0,0x1e60329,0x155c26b0292,0xa6,0x25083b1,0x380812b,0x32f8307,0x0,0x0,0x30b8589,0x2bd81c8,0x0,0xafa14281d28142,0x10880db8159,0x166c2ab014b,0x1e90096,0x29c8496,0x32180a6,0x1b3816b,0x27e,0x146c25e8066,0x35d80d0,0x5d5,0x3808690,0x8d]

private def p5 : Array ℕ := #[0x289,0xd280d7,0x33b832405c00980128807d,0x20e02c6,0x2b8,0x2d3853f,0xe2,0x19101a0,0x1b282d8,0x1aa41f082fb,0x268833e,0x0,0x15e4052005c,0x131c13c8040,0x7e80e880a1,0x775,0x3ad0312,0x11341e681ea,0x6b,0x643,0x0,0x5e6090607a0030801d,0x159,0x3798312,0x595,0x26b81b6,0x0,0x2c380a2,0x63407cc04780850038,0x33e04ec08380a0807b,0x0,0x0,0x30685e4,0xa7,0xe7c045800a,0x51c,0x2f801fd,0x2ed85d3,0x68e,0xe0416f81ad80ec,0xc8810ac2148323,0x304844d,0x34c025e,0x0,0x3c4,0x1d,0x1b382f983db,0x1e10072,0xf301b78214,0x16e80fc0177,0x428,0x3ab,0x348017,0x145406e000d,0xe5613201490259,0x2cb03df,0x3bb0021,0x1c3c1e58321,0xf0c1bb0168,0x1d500b40035,0x18a,0x1d80372821a,0x29781b2,0x29c8324]

private def p6 : Array ℕ := #[0x1c9c36d0483,0x2ca8271,0x0,0xac,0x682,0x1ae82e103ff,0xe0c18c82a6049b,0xd081788222018e,0x376054804ac064c037002e,0x27183ac,0x1a2,0x9bc11380d90014,0xaf00f70078,0x18102d90100,0x9220f100a9808f,0xbe00ea40ae00ae,0xc480f2,0x182,0x19500d0,0x5a30b00150818701c0,0x1b0814c,0x1ae42f40531,0x1bf802b,0x1db81220150,0x2f683a9,0x6ac0c380a240dc0107,0x64b0b760c7c1128181,0x2148283,0x6c009da114c0cf8176,0x670044,0x5c90a2c12b4180821b,0x310050f,0xc8a16681778294,0x24b833d,0x1c40357847b,0x20a00c1,0x34f05db,0x13b00850067,0x99a0af4097004b,0x1d6828b009e,0x325,0xa980bc,0x0,0x1a9832d05c0,0x48f037c06c4070802c,0x1c401a2,0x67c,0x383822a,0x255005f,0x76409500ae813281ea,0x38b8581,0x7480a800ec414a8003,0x7a,0x31d0078,0x2e7,0x2bf,0x0,0x1d1800c,0x26c846b,0x32b,0x1d84187823c,0x164,0xbe,0x1cc]

private def p7 : Array ℕ := #[0x5fa0af80d5c1988025,0x40c,0x3568240,0x0,0xb7413c00f281ca,0x167422a0185,0x34600ee,0x0,0x14400c50179,0x323062c,0x5b7,0x258002a,0xa7,0x29404ff,0x1d4,0x14d424f0132,0x701,0x0,0x4ee,0x19741f20337,0x1cac38503a0,0x0,0x39b05f5,0xbdc0528029,0x2fb,0x0,0x18301c5,0x16d023a02f6,0x1a5433604f5,0x0,0x1a88305818e,0x44,0x12c011e01d4,0x1b5832d8627,0xaa213a02368272,0x28684c0,0x16000a50080,0x7620bb20a980fb81ce,0x0,0x468,0x4a0,0x167c2398332,0x3908463,0x662,0x0,0x2fb,0x16180d88033,0x341,0x18442e504c1,0x2ed0248,0x18b426e8156,0x1ab828781ed,0x8260d9019d819a,0x2ca01aa,0x38702c7,0x0,0x1c3024f8126,0x2c90368,0x1b342aa0068,0x3ab8669,0x2880301,0x5a,0x3928107,0xefc1c8c3170239]

private def p8 : Array ℕ := #[0x3b5,0x19281618266,0x5ea04c803c006e,0xaac0d3818382f3,0x510,0x10d019202b9,0xc8a177029400c3,0x22c00a6,0x27b,0x6c10bb607540488004,0x47806aa08540d60117,0x7470cfa11b806e0028,0xa5,0x0,0x3a6,0x126803e,0x1a1,0x118820102f2,0x3618460,0x67d,0x0,0x0,0x23d03bd,0x5d5,0x7480b820f2c0ff0061,0x5e509840e0818c8069,0x1248195,0x5a1,0x155,0x818054,0x74d,0xe620c380dc0006,0x1cf026c8002,0xc,0x31d,0x15181808068,0x61809f409f80a9,0x5e7,0x0,0x1cb810d8116,0x1d9,0x119c0ab80fa,0x1b,0x0,0x73e,0x3100037,0x189429e013d,0x285,0x30e,0x12281ee01f0,0x337846e,0x14dc23c8216,0x35c8097,0x0,0x283,0xdaa13481bf8346,0x2c4,0x51c,0x0,0x438085e0a940bf80ef,0x13301a4,0x35480ec,0x0,0x11ec1be82a2]

private def p9 : Array ℕ := #[0x1ae809c,0x78,0xd480e5c08c006d,0x0,0x35482fc,0x10e,0x63f,0x0,0x0,0x4a1,0x16942ce041205d8097010780bc,0x7010cf6181c1e980e8,0x1d5012c8206,0xe580bc8071,0x4ea,0x1b5c0eb81a1,0x69e,0x1bcc14281da,0x1b600a800ba,0x14e81538237,0x1d440c48054,0x1618013,0xab,0x2fa8039,0x135,0x0,0x1528244,0x501,0x7590dd610241bc01de,0x3b18706,0xa7a145c1a2030e,0x24880bd,0x3a100d3,0x20002d6,0x4af08280e900278048,0x31483db,0xe3c1a142180180,0x0,0x1d8835c0322,0x13fc1360070,0x37d010a,0x347042b,0x33705b1,0x77c0a920b7408c80ff,0x6bb0c4817dc1de8336,0x355068a0d0813a412f01cf,0xbfc08f80c0814c,0x2c,0x22181c7,0x310861c,0x23001d4,0x3368443,0x3b706510b8407a009e80d8,0x2950130,0xd6416b81b301dd,0x0,0x3ab,0x7980d180fa,0xa08136017e,0xef417c010a,0x19dc32b04f3088a0f2c1738168,0xcd612241770087,0x193828c8387,0x66803e8039802d]

private def p10 : Array ℕ := #[0xcc41238226026c037806280a5,0x5cd0a6610c41a0823b,0x16c028b82c0,0x1cbc262812e,0x5db,0xe800b980cd8103,0xc000e7,0x28c037d023802b00318058,0x186822a8267,0x10e41f782eb,0x465,0xcb816c82730112,0xdd407d00f50025,0xd0c04d40760009,0x1c6007d0035,0x1da0024,0x3a8,0x0,0x0,0x14d40dc806e,0x8a609c00e10100,0x12a0181,0x4ea,0x3668468,0x13d0023,0x1e18010,0x1c7c13f80ba,0xa800d5c0c90038,0x6800bb0027,0x2b2,0xd04194423482ef,0x2c502a0,0x1d201cd031e,0x751,0x6a2,0x0,0x195818c02ee,0x623,0x11101d18272,0x0,0x0,0x0,0x1ab40ea01a5,0x8020c340f10194,0x910100,0x1b202eb021a,0x6f7,0x2b2,0x66b,0x158428b81a6,0x0,0x121406b805b,0x17f0247023b,0x2d88510,0x320,0x0,0xc3816480f181cc,0x87c03800540055,0x2b70094,0x0,0x0,0x396800e,0x3b0841f,0x1b642f984d1]

private def p11 : Array ℕ := #[0x6ce,0xd8a19b028b82fd,0x0,0x31503a8,0x21e02fd,0x295,0x2640404,0x37f85a208d60ce40fd00ba,0x0,0x143c19d8201,0x0,0xc780b3c1090172,0x17b,0x121,0x3b0053b,0x1ee820c,0x61208d40c7c16e80f8,0xcec108420b8057,0x31e858e0b161594119810b,0x0,0xed210081d48142,0x7670c6a15c4123000a,0xbb00d9c17f80ee,0x554,0x1a5c2cc0339,0x6760afc1028141,0x2df,0x0,0x2158168,0x0,0xa7810181bc81a3,0x3650086,0xb0811441ae0298,0x1bec3690278,0x11a,0x5c,0x76605dc0af0021,0xa8806280a6,0x6c1,0x2530373,0x4a8,0x3c,0x58e,0x16a800e,0xfc803c006f,0x1aa410201d4,0x17f41a60227,0x2648405,0x0,0xa180d5,0x31d81cd,0xc70099,0x15641e801ab,0x23e,0x17c820b,0x2a18522,0x200832b,0x1bec340841e,0x25980b0,0x19680f2,0x525,0x4dc09720e50165818c,0x4cc,0x1ccc0de012f]

private def p12 : Array ℕ := #[0x10,0xce8044804a,0xa5809d009c,0x104,0x0,0x378,0xd600a340f8801b,0x56e,0x646,0x310051c,0x49a07d6097c0e68026,0x13e,0x649,0x24f,0x1c0407b806a,0x17d,0x8c8105c06880d0,0x209,0x0,0x57a,0x2568034,0xfe80c40140,0x920095,0x3e2,0x0,0x33a,0x0,0x2c783cf,0x4c2,0x189c1320128,0x2190304,0xb080a08134823d,0x908094,0x3a9,0x19280c8,0x186822d81a1,0x716,0x202,0x0,0x48e,0x2e6,0x2e3,0xdf814f01c4011f,0x638,0x0,0xd4617f42cf812f,0x20781bd,0x1470208,0x28b01eb,0xd260c84155021a039a05bc0208009,0x1b2831c802c,0x77c,0x0,0x2540263,0x17ec12b0101,0xdae153c22980ec,0x12180d0,0x7e8078,0x72d,0x176408f8012,0x2b70538,0x7520a5a0ca80628013,0x1ba82fd,0x27380ad]

private def p13 : Array ℕ := #[0x19d0155,0x193c191005d,0x0,0x12402210147,0xf401b8005e,0x4cc078609b810f821b,0x4b9,0xc78176c2a48318,0x1e5,0xd1819b009c,0x10501cc828c,0xdb61a940f48119,0xd3411081c40180,0x390046a,0x60e,0x1610275,0x24781ca,0x316000d,0x17f415a010b,0x3a506b9,0x324038c,0x1fc,0x24283f7,0x6d80568084,0x19d02598209,0x1d503668506,0x32d856606100a180778055,0x13d42718111,0x37903c301dc020c0398041,0x6480a7408e0092,0x30a822b,0x1a7c18580b3,0xbde0b0811a017a,0x3688474045406b00630015,0x0,0x30a0008,0x1b481bf,0x2b20283,0x72b,0xc3214540f2009c,0x1a3c25082ff,0xadc0c9412e0111,0x9060e0017d80ec,0x1a,0x12442050071,0x1d802ef045c08780e6009f0045,0x29d8220,0x10bc1d08100,0xbc20c641198182,0x14541a9002c,0x0,0x19602d7,0x81c09800d8805e,0x2b080e5,0x3410351,0x23a,0x12a413180ab,0x5f008d00ef00a18027,0xbca120c1d0016a,0x61c08220f300ef003c,0xe960aac1118062,0x3a806a8,0xda8053,0x0]

private def p14 : Array ℕ := #[0x16fc24a8199,0x19d,0x4f,0x0,0xd9c189c129018f,0x10b,0x23f83a7,0xdf41858193022f,0x529079e0ac00fb8194,0x198028682d7,0x34c,0x1e6,0x35a85e1,0x322051c08c00e0002b,0x20f014e,0x18082048051,0x0,0x4b7,0x35802cb,0x17e00dd,0x594,0x2f604b0,0x140000a,0x29e0364,0x164,0x12e419f8290,0x1bf42df05b1,0x1d383830154,0x1d0c264039d,0x89,0x0,0x75f,0x18902d30313,0x1748103015b,0x3530146,0x0,0x61d0be010d40fa0152,0xfb41ee8008,0x13b01ef,0x1d1c1688156,0x13d01198005,0x1cac38f06fb,0x0,0x18d41a580f3,0x0,0x0,0x35e8078,0x1c4c2400205,0xe7e0dcc0ea01bf,0x0,0x341828d,0x75d,0x164418c0006,0x18342cd03e3,0x2fb8530,0x3308172,0x2d4811a,0x1dd,0x4b8,0x1b38213,0xbe6168c29782b2,0xd6c1a0833a0062,0x4b307dc091405d8088,0x7d00c1]

private def p15 : Array ℕ := #[0xe180ff,0x7f40a181368057,0x388,0x37f06c10d2c131424283d5,0x1c1c32c85d8,0x34e83c0,0x6d2,0xa840a441330055,0x1a501a8,0xbfa13fc1f3800a,0x2f084d4,0x710,0x63a0b740f5c0e7810b,0x1dd83a88620,0x267,0xdb4198026c,0x3f3,0x13d41a30321,0x1afc319045c,0x1cec393002d,0x1ddc385010c,0x0,0x1ff03d3051e044805e802c,0x1be018a830b,0x19b02aa03a5068e0b680a100ce,0x20782f7,0x0,0x3938544,0x0,0x37e8359,0x13682360041,0xd5615081bb8114,0x1ae4259848e,0x19680d0,0x2ea803c,0x5a20a2009ec13c8112,0x11dc14480ec,0xff01448199,0x478,0xba012d024d8447,0x47,0x0,0x0,0x0,0x154c2630034,0x1ae,0x52c,0x9a210cc19f01f3,0xbfc0918074,0x1ad422301a9,0x70f0cfa0fa013f80fc,0x1fb03b2,0x0,0x24b0361,0x1c781aa811b,0x30203bd06ee06d00b6008f,0x150,0x66,0x0,0x0,0x3b8,0x138c23383a4,0x5a0,0x290]

private def p16 : Array ℕ := #[0x2d982f8,0xf2c134810a,0x51f,0x3c,0x1c7436802b9,0x13081c78288,0x1dc427200ef,0x70a,0xbb40e9809e,0x0,0x2ec00fa,0x1a6c2e582da,0xca018642ea0511,0x0,0x0,0x4d608cc0cd80f5,0x14e00f481a4,0x5d9,0x1c402ab,0x35,0x2ae84fc,0x286036f,0x30b03d2,0x253845a,0x9680cc,0x1d003818069,0x2718447,0xc3,0x0,0xef,0xd7619042d8856408220f601d00308,0x1ab0223,0x6d9,0x4aa,0x6db051608681088181,0x2890498,0x33c8026,0x17680f300c5,0x103c155826d,0x77c0e7814d012e,0x196c28d83a9,0x39a06a809e010f,0x0,0x0,0x11101c0825c,0x1b4423b8193,0x720085c0c400b4,0x23203a0,0x30b84de,0x7f00f481bf02ee,0xd3219fc30285b2,0x105809f0034,0x21402e0,0xb9815f02528418,0x36685210a30142c21d81d5,0x73009f809940c400bf,0x12c019d0317,0x1c7c2c20075,0x1dc829d01f603c406d800b,0x16fc15e00e6,0x179006e8084,0x5ef08860bd411081d9,0x2868042,0xc9611c41e900be]

private def p17 : Array ℕ := #[0xc8214fc14180be,0x3a584e8046406fc0510013,0x164c0d08079,0x37e8041,0x39c8113,0x1a141630016,0xcd20f4807800c3,0x30e82af,0x1e2,0x1498242840a04bc095410d0178,0xd7610a41408239,0x17080f881ce,0x346,0x3a68055,0xb8214fc1d601e7,0x137c0e580d1,0x39f065808680c00009,0xe000cf40f3002c,0x13900d70191,0x1e400af,0x1d002bd8433,0xd2c15ac1c20230,0x8a,0x6920b3e120c0f8806d,0x7620c400650003,0x133013b,0x39784d5,0x79805bc0a78053,0x1c2,0x1d1028c8354,0x37d0338,0x12b019b8155,0x0,0xca20bf80ab80e9,0x195423e021c,0x6e8,0x51f,0x5fa,0x13680ed012c,0xa0612d823e8170,0x9d00f4c15400c1,0x19081cf0015,0x14e416e01c0,0xe300d3,0x2e60378,0x0,0x25202c2,0xf3,0x295,0x2f480a7,0x1c082290074,0x68c,0x0,0x191c2c70299,0x623,0x655,0x2c7050b,0xfac10b81cb,0x171c1200027,0x13941498225,0x27484b0,0x2c9,0x4f4,0x33101d0]

private def p18 : Array ℕ := #[0xdc61b003410370,0x0,0x37c,0x3610232,0x1bec1e10290,0x4fb,0x1b5832d8627,0x1bec2f10292,0x338,0xe68164c051808a,0x0,0x195830e81b2,0x3b0064f,0x1aa0330801b,0x33d,0x4dd,0x201,0x38d84e9,0x1dd02f9839f,0xc1a14bc1fe8188,0x1abc3340150,0x10d81c100b9,0xffc1a201c3,0x37e80ff,0x38001f1,0x1cc00d7,0x27d831f,0x40f,0x91,0x556,0xbd00e9419501e5,0x624,0x3d5,0x126,0x77a07a40bd40dc0086,0x427,0x168c277805b,0x2588330,0x2718266,0x0,0xdfc09100b98015,0x3340512,0x1520095,0x17700ff004f,0x1bf00ab,0x2ad0497092c08e008280e2,0xccc100c0a60123,0x380,0x293,0x1be81928067,0x1b382ca001e,0x112,0x3140375,0x32802ca,0x77e,0x1d88391,0xb500e9,0x0,0x668,0x2a504eb,0xd8e180c139024f,0x570,0x6dd,0x8c]

private def p19 : Array ℕ := #[0x3c4,0x0,0x1d942810054,0x0,0x437,0x2ff8498,0x4fe066a0a980a600d2,0x111812b00b2,0x2da0035,0x5fc,0x35b812e,0x0,0x1e38184,0x1cc,0x0,0x0,0x4a9,0x620,0x32b,0x101,0x1db00b60152,0x12881ef023f,0x2d98560,0x1e5809f,0x0,0x0,0x0,0x1b1829a02f1,0x19c8060,0x1c283008591,0xb7,0x30e861609260db414b0104,0x0,0x2da,0x36a0012,0x0,0xe1c152c2130096,0x2af0266,0x369053809500c181060115,0x0,0x0,0x3a782fc,0x78,0x3ad0630,0xedc1bf81d480da,0x1a3c18f8111,0x180026d0403,0x1950220,0x22382ce,0xca00f281a8825f,0x23200aa,0x203,0x598,0x473,0x38d8034,0x16e027b049506aa0b740b1803c,0x26d8168,0xf28043,0x0,0x4ba,0x14c824601d2,0x1b5c0db0135,0x150824b8432,0xe3e085c073008a]

private def p20 : Array ℕ := #[0x14dc1e601cd,0x0,0x3828112,0xed213f422a02ef,0x940107,0x194826201a1,0x7250c82180826101a9,0x64807c20ce416a80cd,0x3708322,0x295,0x1a2c108801a,0x69f,0xbe00a3000c,0x30c8142,0x12d81f7,0x6220c18117419d02ed,0x441,0x36b844c080c0ef413f81e9,0x2e0845c,0xa5410d014c,0xc620b340ea802c,0x15f,0x5a70a9c1510253023a,0x247815b,0x1c780f6,0x38c037e,0x76007a805dc08f0061,0xcf816b813e805f,0x0,0xa2613241e402e8,0x3b485ca0a381168198007d,0xb5c0cf017c0035,0x2dc854209aa0f2c1ab010a,0x19dc0eb8099,0x6d80aa802a,0x71d,0x28f841405980acc0a180a5,0x35880c5,0x381,0xea00e88176800a,0xc9215e01f280ef,0x541074c0b900e7008c,0x6f4,0x7b20c281230066,0x190c22a83e2,0xc4e127422a8129,0x19c82ed843907540b101198122,0x3578538,0x37e83d807900e581098206,0xc8c16101f7,0x35e03b003c8035,0x60808480f7007a,0x0,0x13b808880e0,0x5e10a1e116813c8129,0xdca154812e005a,0x513,0xd180e800be,0xe981b1,0x57e,0x158823400e3,0x2d885600a2e10c41d0028f,0x116,0x15141c0011f]

private def p21 : Array ℕ := #[0x19e82230364,0x1bb41648181,0x35b,0x10e820100d3,0x2c4024d,0x6a7,0x16d8041,0x368,0x1d8c2830158,0x31e,0x375807c,0x3678657,0x18a81fd,0x0,0x150020b02bb,0x5ef0b660a7c0c78188,0x2ee,0x0,0x3510110,0x58a,0x68409b8067,0x462,0x135409f80b1,0xde219cc1628123,0x5a7,0x1cdc0528032,0xc3,0x16080f0,0x13b,0xc58160c1838046,0x1d843ae0613,0x5a0,0x0,0x13e81fc,0x1bdc33501e3,0x0,0x0,0x4eb,0x136c193023a,0x0,0x18a827e819f,0x2c28427,0x1ad82f9042e,0xd72196415400cf,0x23a00cd,0x471,0x386837b,0x2fe0400,0x369,0x1a80041,0x0,0x0,0x6660cb009700f60198,0x3ad03a7,0x24d8421,0x0,0x1bc82a48086,0x1d7c195016b,0x3b184ed,0xbfc11d010e,0x149c2790164,0xb3013a01f9832f,0x2f580bd,0xd4]

private def p22 : Array ℕ := #[0xd5817c81ae,0xf0,0x1608122,0x1de02ad0026,0x1a7,0x687,0x503,0x1ad82730031,0x1d5424b81a5,0x10a01598044,0xda806980c5,0xd821a502b08103,0x2f80373,0x136822f022a,0x904078002c,0x2618131,0xc4c152c12e81c0,0x458085c0fc8055002e,0x3638081,0x123,0x1d140fb011b,0x3ac,0xd5,0x63b,0x2ca845107880c8818a81ee,0xe2a135c120008b,0x24e035a,0x492,0xb280e0,0xa7,0x1a841ff029e,0x32d,0x171410b819b,0x39e05ce,0x290,0x1b18288,0x1bc,0x1860027,0x15f80f40195,0x16f8241035b,0x7e007480d5,0x30480c1,0x75308f606d00a8814e,0x18e,0x211815a,0x7640850097,0x214,0x26,0x0,0x0,0x0,0x1b3031e8469,0x1b8823c8021,0x0,0x0,0x489,0x28b82b2,0x2f402bb,0x545,0x19ec0880059,0x0,0x1d480dc014f,0x115,0x77d0d9c16f41258160]

private def p23 : Array ℕ := #[0x9d,0x2818081,0x2eb04f203d005280460015,0x22b8304,0x282,0x23c80d3,0x2ea00c2,0x342041f,0x0,0x0,0x12bc0e3004b,0x19f012a0014,0xaf00e30160,0x282,0x39503b8,0x0,0xae,0x85a0c7415b8182,0x5fd,0x35e03f6,0x2f30240,0x126017d022f,0x155021a,0x1c8828c,0x0,0x61c0b9e06e00340025,0x4a8,0x39e8367,0x431,0x12181ec,0x0,0x30d,0x16680090001,0x510,0x2b1814d,0x1e581c0,0x37606830cc40f4c0b5005a,0x46b,0x38e83f9,0x33f04f5,0x11901d5,0x332840d,0xc38135017682cc,0xa0c0db017f00c5,0x1cf821081b4,0x12a,0x23d00a4,0x9520f58148016e,0x0,0xc2,0x32e8538,0x15001988298,0x464,0xcf0056005d,0xc580f2c17c82f8,0xa560e7c08800da,0x57a,0x22d041a,0x67309b2094c119007a,0xefa16381c300fb,0x14b811d,0x14302320211,0x3aa0616089a090c054803b,0x8f60d341630056]

private def p24 : Array ℕ := #[0xd7416c411a022f,0xb2803b806e0073,0x1014089801d,0xe2c17441c081d5,0xdf407280c080f9,0xe9a1c9829c0418,0x115006e,0x76b,0x6140a1e0eb403c8010,0x35,0x13cc13400a8,0x4f708280f481450058,0x1a3c1d4809c,0x56205fe0aa80c6012c,0xadc13a425d0430,0x60708ca082007600c7,0xe02097c12481e0,0x1a00325018a,0x1ca42770342,0x2ee,0x1a981a982d1,0x2a0021a,0x39e84f6084604e409580be,0x33e051a,0x3bc0155,0x0,0x14fc13781c5,0x0,0x12b01a40299,0x6560b541674266832b,0xee8163811a0151,0x2a303cc,0x1a6c208807c,0x191,0x3a3,0x2600116,0x70e09ac126822c,0x95c0a981258210,0x170023d,0x1f18090,0x719,0x11e8199007e,0x33683f8,0x2b004b5,0x717,0x37d8628,0x660,0x1e9,0x17401560068,0x28804b0,0x18301af8283,0x3d8,0x0,0x1a942268080,0x2b881dc,0x2cb,0xf580e0,0x16502b2801d,0x6cd,0x0,0x662,0x0,0x19c81b0029d,0x1cf42e0024b]

private def p25 : Array ℕ := #[0x174,0x4cc,0x98,0x14dc22400a1,0x1ed,0x349,0x3c9,0x1de0018,0x188c20a83e2,0x2818454,0xd3c11901ee825c,0x0,0x1b8811301f3,0x1cbc1ba00d3,0x37c,0x2bd02e1,0x0,0x17001d782ff,0x3520266,0x35e8078,0x32a83c2,0x178429b01bf,0x5ba0a52119416d8185,0x0,0x2e08122,0xba211900d880df,0x71e0b38078407c8035,0x1c4833d8360,0x13841200191,0x0,0x1b9c338816c,0x1128044,0x396871d08d8105c1c300b1,0x5f30a5e09400d080b9,0x1a8431a00ac,0x769,0x1d882ed,0x3aa8727,0x4fc,0x1acc2e184e0,0xba2129418f00a7,0xd10018,0x1d1,0x22a0193,0x1cb0075,0xdda175416c814f,0x22302dd,0x32c04f3,0xef41870135,0x0,0xd6,0x28f045a,0x12b0233036f,0x19a428781ff,0x6a50c9a19281ed80b9,0x21b,0x249002d,0x54d,0x2e0847d079c0c0010d016b,0x28181e2,0xe84132018602bc,0x386011d,0x3c5,0x35d8382]

private def p26 : Array ℕ := #[0x495,0x1c5c2c6801a,0x395,0xf00145814a,0x33e0065,0x35c82e7,0x1350156,0x37f06f1,0x14a0031,0xbd411dc1c38118,0x0,0x18d41608138,0xa280f000ef,0x2990027,0x184c2be04ef,0xdb0049,0x37d0449,0x71,0x6a30a5a0fe00f1814c,0x29601d2,0x22a0130,0x31a02c3,0x60a,0x259,0x0,0x17142c6835a,0xa8613f8250842e,0x2d5825c,0x8f,0x0,0x71,0x17b,0x33885a6,0x6d107700d4015c8146,0xc6801b,0x0,0x176,0x32482f8,0x0,0x110005b,0x76b0e641be8253803f,0x358057d,0x103,0x1fb,0x5e20ad6136c1650077,0xef00e4,0x32102e8,0x27084c8,0x3b48605,0xe3012200e000da,0x3818212,0xa0811641718123,0x3a6,0x2e8,0x31f82d3,0x0,0x6ea,0x1be82ae814f,0xdb,0xe9e1b6032401e4,0xae815b0012,0x0,0x193831a8565,0xee416701a70129]

private def p27 : Array ℕ := #[0xbb416342978247,0xdfc16e824c,0x19c42e3021e,0x144c1e7816c,0x62308aa112c0d50179,0x1858220041a,0x21b83ff,0x0,0x6fe,0x0,0x93207b00bf0007,0x2d6058c,0xf4c1670140,0xe601950081,0x46d,0x1be8310017c,0xdc4112820e83b9,0x1c0822c,0xa780b64051808b,0x16e018b81f0,0x176c2c3801a,0x17242b60132,0x0,0x3af,0x70608b80d4c09f0044,0xd26181827b0174,0x6f9,0xa8010ec1568038,0xa0a13ac1998188,0x3910263,0x17482c9,0x2c50110,0x0,0x18c41e38210,0x1284221835d,0x1a3c2e0049504b609540ad0042,0xe6c13f423882ac,0x5d4075a0a40100800a,0x28e0071,0xbd4172412f81ed,0x8c80cd,0x96812bc1e18050,0x2d4058f,0x196022181ba,0x37203d0,0x84,0x23982b2,0x1da0070,0x15b029a0486,0x26503f9,0x1cb430103c8,0x36f,0xa340db80bb8104,0x85a08680ef009a,0xda40f301bf8128,0x1afc11d019e,0xed2188430e008d,0xeb21d002560096,0x327,0xd7c14780a4,0x167c27f03ab03e207b00a00100,0x5e00652053803e0001,0x38c8521,0x1b642f983eb]

private def p28 : Array ℕ := #[0x0,0x0,0x0,0xae2149415481c3,0x16680ba0136,0x2760295,0xac,0x31181fa,0x203,0x36f852a,0x3fc,0x6f10d4819ac28c035e,0xdac125815d81e9,0x163020980cb,0xd3c17a829403a1,0xd4416080a8,0x0,0x5e4,0x1c6834900f8,0x2a782e1,0x26e,0x13a414a81b4,0xba813e0262,0x13c,0x34b8120,0xb9,0x0,0x1f4,0xdf216002058267,0x3ab850e,0x12f82170215,0x37b0413,0x69e,0x3458265,0x35e0417,0x0,0x1d28321,0x1da422b825b,0x14f,0x0,0x37f8226,0xce418801d1,0x3978361,0x480,0x2f10512,0x0,0x31402ff,0x1b4c1d00148,0x110,0x584,0x2030156,0x512,0x1f783c8,0x0,0x2e28405,0xbe6128008380e2,0x94c11f41b6833e,0x0,0xe4e1c2c2f68195,0x1c0433f83fb,0x4d,0x273846c,0x34b050d,0x6240bfa17d42bf82d1]

private def p29 : Array ℕ := #[0x0,0x70b0d7615cc27200b7,0x4c4,0x39a07280d2014f,0x5c3,0x2970143,0xe9813a0094,0x185426d03cc,0x1478193,0x1810142,0x1c9c38f023e,0x0,0x3db,0x2240015,0x21f02ee,0x58f,0x112000d,0x3a40684,0x6740c4415e00d8,0x0,0x2b0,0x2898201,0x14e426f0155,0x300,0x1830112,0x25c00e7,0x0,0x1cd,0x0,0x22d8077,0x2e004c6,0x39c0118,0x12a8108,0x245,0xb2c0ce404b0060,0x27a,0x2d9008c,0xc96165c1fa800f,0x166,0xeca1c1c281027f,0x3128182,0x5f0,0x33a,0x634,0x719,0xb20103,0x0,0x237,0x3ab8372,0xff010181cd,0x18ec1a801b5,0x0,0x13c01e9000f,0x169808b,0x57005a,0x19e420382ef,0x75d,0xf0816c,0x15b,0x2dc80d9,0x2a682ea,0x0,0x31d819c,0x138c26f81f5]

private def p30 : Array ℕ := #[0x15a408e808e,0x97a12f01f60322,0x130810d0009,0x29f8484,0x0,0x331,0x2ba052c,0x28800a7,0x54f,0x571,0x3930696,0x325,0x1d9008f8062,0xa08101,0x194013301b7,0x1ae01450027,0x629,0x18bc2868246,0x5f1,0x1718288,0xfc806a809a,0x3d6,0x652,0x0,0x63c037005a,0x1eb,0x1a682eb0222,0x1dd02a1828c,0x2ae,0x1e98324,0x0,0x1aa02d4815e,0xcf412e80f6010d,0x4b5,0xe1a19fc22803f5,0x278,0x26883bb,0x85,0x39c0368020,0xc8413b40978081,0x1a2818b0113,0x1d0c1c780f6,0x6b0,0x0,0x28804af,0xa0805dc09f0024,0x1c582f183ff,0x0,0x3b300bd,0x2a080d4,0x1cfc22483e5,0x18f829403e6,0x1f2,0x1ccc0ba8022,0xe7819681d380b6,0x90610201cf00f8,0x1c102c6821a,0x303,0xe641c88378030c,0xe8219f430e0053,0x172008a,0xea015b02a40081,0x3b002c0,0x235843a0622093411501ec]

private def p31 : Array ℕ := #[0x3570241,0xd6e16d819002ac,0x51e09fc13241fc826b,0xd4014a803e803b,0xa160be00ef818f,0x287,0xa90142c1a180ce,0x37d00fa,0x23801ce,0x11e415981df,0x7480a28118,0x6f409b60b280fb80a2,0x35a85d3,0x42d,0x2d3847e,0x12a0152,0x5f20bd80d7814280fb,0xd16190c2b301a6,0x189c2cc04b208020e401880177,0x33c034c,0x58407e80f580de0115,0x12c011d8136,0x1d683378267,0x27901af,0x7700c2a12201820154,0x2fc84e9059c0a1410d0080,0x192022f832a,0x1d0009a80c2,0x2350058,0xa900b9,0x4fb09220f041cf80d1,0x3af85da,0x313,0x7050c3e15b823e80f7,0x14e00cb,0x197832903bc06a80ce018e,0x14d420e82a3,0x186c225004d,0x2d8842d,0x2c1,0x189821d8105,0xb98125c18900e8,0x52f08260bd81178181,0x175c2ab01c5,0x357044c07e80bf000b,0x50c,0x0,0x0,0x2ca0264,0xb1411c0062,0x181018b82fb,0x1880279,0x0,0x59a,0x90,0xd44139015a,0x255,0x34e06500b000bb80b5014c,0x1b0c231029f,0xe700e6c1b380b1,0x74c,0x220,0x546,0x1c0432a8094]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<1024 then (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0)))) else (if n<1536 then (if n<1280 then (if n<1152 then (if n<1088 then p16[n%64]?.getD 0 else p17[n%64]?.getD 0) else (if n<1216 then p18[n%64]?.getD 0 else p19[n%64]?.getD 0)) else (if n<1408 then (if n<1344 then p20[n%64]?.getD 0 else p21[n%64]?.getD 0) else (if n<1472 then p22[n%64]?.getD 0 else p23[n%64]?.getD 0))) else (if n<1792 then (if n<1664 then (if n<1600 then p24[n%64]?.getD 0 else p25[n%64]?.getD 0) else (if n<1728 then p26[n%64]?.getD 0 else p27[n%64]?.getD 0)) else (if n<1920 then (if n<1856 then p28[n%64]?.getD 0 else p29[n%64]?.getD 0) else (if n<1984 then p30[n%64]?.getD 0 else p31[n%64]?.getD 0)))))

private def marked (d : ℕ) : Bool :=
  let x := d-37749658
  inBucket (x/2048+1) 8 (packed (x%2048))

private def upperSums : List ℕ := [73348995, 72336607, 70252798, 70369616, 68285807, 67273419, 72601460, 71589072, 69505263, 69622081, 67538272, 66525884, 68618948, 67606560, 65522751, 73579459, 65639569, 63555760, 62543372, 71002300, 67276029, 59336139, 57252330, 56239942, 54272951, 71153543, 70141155, 68057346, 68174164, 66090355, 65077967, 67171031, 66158643, 64074834, 72131542, 64191652, 62107843, 61095455, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 73350998, 65411108, 63327299, 71384007, 63444117, 61360308, 60347920, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 72897527, 71492709, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 72303447, 69096214, 68083826, 66000017, 66116835, 64033026, 63020638, 73053592, 65113702, 72041204, 64101314, 62017505, 73800484, 70074213, 62134323, 60050514, 59038126, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 72306057, 64366167, 71293669, 63353779, 61269970, 73052949, 69326678, 61386788, 59302979, 58290591, 73417892, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 73723195, 70840198, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 72941949, 70858140, 62918250, 73572023, 69845752, 61905862, 59822053, 71605032, 67878761, 59938871, 57855062, 56842674, 73374793, 71969975, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 72275278, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 71527743, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 73731147, 71647338, 68440105, 67427717, 65343908, 73400616, 65460726, 63376917, 62364529, 72397483, 64457593, 71385095, 63445205, 61361396, 73144375, 69418104, 61478214, 59394405, 58382017, 73509318, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 73733757, 71649948, 63710058, 70637560, 62697670, 60613861, 72396840, 68670569, 60730679, 58646870, 57634482, 72761783, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 73067086, 70184089, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 72285840, 70202031, 62262141, 72915914, 69189643, 61249753, 59165944, 70948923, 67222652, 59282762, 57198953, 56186565, 72718684, 71313866, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 71619169, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 70871634, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 70228511, 71870973, 68144702, 60204812, 70858585, 67132314, 59192424, 57108615, 68891594, 65165323, 57225433, 55141624, 54129236, 73544352, 70661355, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 73326427, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 71878510, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 72861186, 71848798, 69764989, 66557756, 73485258, 65545368, 63461559, 71518267, 63578377, 61494568, 60482180, 72598943, 70515134, 62575244, 73229017, 69502746, 61562856, 59479047, 71262026, 67535755, 59595865, 57512056, 56499668, 73031787, 71626969, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 71851408, 73493870, 69767599, 61827709, 72481482, 68755211, 60815321, 58731512, 70514491, 66788220, 58848330, 56764521, 55752133, 72284252, 70879434, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 71184737, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 70403491, 72045953, 68319682, 60379792, 71033565, 67307294, 59367404, 57283595, 69066574, 65340303, 57400413, 55316604, 54304216, 73719332, 70836335, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 73501407, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 72072433, 68346162, 69988624, 66262353, 58322463, 68976236, 65249965, 57310075, 55226266, 73677618, 67009245, 63282974, 55343084, 53259275, 52246887, 71662003, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 72191613, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 71444078, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 71416324, 67690053, 69332515, 65606244, 57666354, 68320127, 64593856, 56653966, 54570157, 73021509, 66353136, 62626865, 54686975, 52603166, 51590778, 71005894, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 71535504, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 70787969, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 73661117, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 73070343, 71103352, 70090964, 68007155, 72739812, 64799922, 71727424, 63787534, 61703725, 73486704, 69760433, 61820543, 59736734, 58724346, 70841109, 72483571, 68757300, 60817410, 71471183, 67744912, 59805022, 57721213, 69504192, 65777921, 57838031, 55754222, 54741834, 71273953, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 73819845, 70093574, 71736036, 68009765, 60069875, 70723648, 66997377, 59057487, 56973678, 68756657, 65030386, 57090496, 55006687, 53994299, 73409415, 70526418, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 72371928, 68645657, 70288119, 66561848, 58621958, 69275731, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 71961498, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 72491108, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 71743573, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 70314599, 66588328, 68230790, 64504519, 56564629, 73886775, 67218402, 63492131, 55552241, 53468432, 73324602, 71919784, 65251411, 61525140, 53585250, 51501441, 50489053, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 70433779, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 69658490, 65932219, 67574681, 63848410, 55908520, 73230666, 66562293, 62836022, 54896132, 52812323, 72668493, 71263675, 64595302, 60869031, 52929141, 50845332, 49832944, 73760182, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 71903283, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 67776141, 64049870, 73765523, 72360705, 65692332, 61966061, 54026171, 72753135, 71348317, 64679944, 60953673, 53013783, 50929974, 73669141, 70786144, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 71877833, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 73526180, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 72078263, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 73912599 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<37749658 ∨ 41680962≤q-156659319-u) || marked (q-156659319-u))

private def pts0 : List ℕ := [236491748, 236529817, 236538752]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [236538973, 236613294, 236639983]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [236688203, 236707110, 236714534]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [236735329, 236858666, 236964850]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [236971171, 237013240, 237066202]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [237073738, 237145761, 237157412]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [237157699, 237157894, 237160298]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [237207840, 237208054, 237312756]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [237313861, 237324469, 237355094]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [237370386, 237387518, 237409635]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [237431021, 237471255, 237471356]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [237520005, 237612275, 237612562]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [237613380, 237620023, 237621522]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private def pts13 : List ℕ := [237626459, 237889976, 237892895]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear13 : pts13.all clearQ=true := by decide +kernel

private def pts14 : List ℕ := [237965862, 238015327, 238081176]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear14 : pts14.all clearQ=true := by decide +kernel

private def pts15 : List ℕ := [238115340, 238123999, 238170282]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear15 : pts15.all clearQ=true := by decide +kernel

private def pts16 : List ℕ := [238187630, 238202616, 238220228]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear16 : pts16.all clearQ=true := by decide +kernel

private def pts17 : List ℕ := [238253775, 238275003, 238287249]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear17 : pts17.all clearQ=true := by decide +kernel

private def pts18 : List ℕ := [238291578, 238365578, 238384434]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear18 : pts18.all clearQ=true := by decide +kernel

private def pts19 : List ℕ := [238396631, 238464712, 238625165]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear19 : pts19.all clearQ=true := by decide +kernel

private def pts20 : List ℕ := [238638701, 238649013, 238649546]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear20 : pts20.all clearQ=true := by decide +kernel

private def pts21 : List ℕ := [238767329, 238867719, 238876286]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear21 : pts21.all clearQ=true := by decide +kernel

private def pts22 : List ℕ := [238902364, 239002954, 239017875]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear22 : pts22.all clearQ=true := by decide +kernel

private def pts23 : List ℕ := [239041152, 239188659, 239195168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear23 : pts23.all clearQ=true := by decide +kernel

private def pts24 : List ℕ := [239281696, 239287222, 239302612]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear24 : pts24.all clearQ=true := by decide +kernel

private def pts25 : List ℕ := [239323541, 239339039, 239366380]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear25 : pts25.all clearQ=true := by decide +kernel

private def pts26 : List ℕ := [239444847, 239546514, 239577268]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear26 : pts26.all clearQ=true := by decide +kernel

private def pts27 : List ℕ := [239639252, 239785811, 239897676]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear27 : pts27.all clearQ=true := by decide +kernel

private def pts28 : List ℕ := [240000623, 240034986, 240152606]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear28 : pts28.all clearQ=true := by decide +kernel

private def pts29 : List ℕ := [240253173, 240254714]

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
    change d≤67345346
    change q≤156659319+83595395 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<73912599; change q≤156659319+83595395 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := RankAbsence.answer
