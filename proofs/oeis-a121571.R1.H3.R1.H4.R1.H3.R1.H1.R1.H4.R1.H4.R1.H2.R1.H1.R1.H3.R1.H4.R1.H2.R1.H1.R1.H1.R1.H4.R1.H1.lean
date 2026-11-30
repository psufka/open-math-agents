import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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

private def p0 : Array ℕ := #[0x0,0x0,0x525854d,0x13b624c81188013,0x1f561e842c8024f,0x360458d85c9,0x19f4234831e0380,0x5c5002e,0x7bd0325,0x2fa,0x0,0x1bf423181ab,0x10301d402bb,0x3e4043e8122,0x6d30142,0x27a8287,0xaac148015e,0x5f70878,0x36b05478419,0x21c0401822a,0x2df42c58243,0x2fc05510934121a1d3c30703d9,0x777027a,0x7218786,0x5770275,0x3eb024d02c1,0x14701d7c27c0338,0x18d0188c279046e,0x2b401f2,0x2a1405e801a,0x1fac329c2138386,0x66d0844,0x38b046d0122,0x125822583c280e0,0x152429e0468,0x0,0x4c6843b,0x1ea03b5c4df000e,0x1b7c301831a02f3,0x2bac1c8832b,0xe780e500e2,0x3e2,0x0,0x5b188460f4c0a7012a0121,0x2bb82e703a5,0xe4e1b8a276c3a602a5,0x377869a8634,0x7470031,0x376c34a0142,0x3e882650257,0x1f1a208c0e700aa,0x4f78960,0x1c78250442a03d4,0x0,0x0,0x77e,0x77a82b6,0x6f007d0059,0x214040402fe,0x7738959,0xe9a164826fc3300343,0xe56,0x32386030057,0x3e0068f86f6]

private def p1 : Array ℕ := #[0x7750d3719261e5c15c8189,0x24882e8,0xa910f8418f00f50120,0x77a8e011516268c2bc80ad,0x0,0xe7e189e2d8826d01ef,0x3b4c438819d,0xc43113c0fac1980002,0x82e0f0a1aec30684e2,0x38bc459084d,0xd59,0x2e1847b849d,0x38b857c,0x7cc0f571352182c2d38455,0xd8110a011bc1ed81eb,0x7038018,0x13cc1a50231,0xc1006d,0xf5715da1984109810f,0x1ef0187,0x1e8c128809d,0x776,0x2db0064,0x31bc54b05ca,0xdc8144819781c5,0x0,0x1d9c2c78342,0x0,0x1f702d6c4b688cd,0x151824d,0x6f90cb1,0xc8a,0x6b48655,0xeb50fa81b0c2f2853c,0x5f304b5,0x7388805,0xa34,0x18161e5030c02d4,0x34385bf062c,0x0,0xbbe,0x23d81d9813d,0x57c8783,0x7908595,0x4208050,0x37a453988e8,0x70509e6,0x4c204ac,0x571811a,0x93610340d280e6,0x3c3817e,0x14f81a3025d,0x3384637084f,0x2f8047e80da,0x37886bf0a08,0x921,0x6d20c3c17600a5,0xd370fca1f7830302ab04f808080e98078,0x6360274,0x11ec1d3439000b2,0x15aa16142648161,0x0,0xf3813cc1f8407f008b,0xf56]

private def p2 : Array ℕ := #[0x0,0x369861e89c8,0x0,0x386,0x7330549,0xfbc1c7c29a83ad05f8,0x3d6075907d1,0x1f002f044618371,0x1b322ee83340650,0x364c25282d6,0xe,0x3e6c38a852b,0xac6098812c01f2813a,0x3e6854c0160,0x7e60c08,0x7a500d4,0x55d,0x1984253036b05f9,0x2ca844a,0x3e2006d,0x687057b,0x346,0x19c024941d1004e,0x36a860e0598,0x3aac2838412,0x16ac1cf833f83a6,0xb5,0x14f01bb82a3819c,0x1ba033d,0x30742410300,0x3eb041b84a6,0x687882d,0x1fc63c0064509ae,0x6fd04c0,0x21f00a0,0x3a3c67301a1,0xb1e1222155c1f50074,0x397828c,0x1eb6145825a8308,0x1c4c1f303a904bc,0x61986e10cb01714127810a,0xcf8,0x19102f7c5398750,0x105412f81cf82b8,0x1390136804a,0x5288508,0x56a80fd,0x1ec43bd065305e1,0xbe916c229d013f0111,0x46d846a,0x18d82d38203,0x31400d6,0x2ee,0x22f02c6003a,0x0,0x325440182b1,0x35102b181ed,0x44f,0x2cb8519831a,0x1e7e208430304a0,0x19042a7413381ec,0x1e6a1b200be00d3,0x658893b,0x19562cc416680bf]

private def p3 : Array ℕ := #[0x50f04cc,0x34a05ad840f,0x388068a,0x121420a81110055,0x46d87020bdc17842b2838c,0x17e,0x865,0xf420f4c1a3824f,0x32ac3fc0398,0x17202a143e38451,0x5dd0502,0x79c0238,0x9e809c,0x3bbc4ce8022,0x172629383398433,0x58d0a80,0x62f8080,0xc83,0x1bda06d80cf8025,0x58c89400fd4171c1f7027b,0x732,0x5a984a6,0x325c4c3897e10061e882b101ec,0xd140eba11341db832b,0x5c68a051216205c2598201,0xd810af407580530013,0x7cd007b,0x7cf0ef019400cf80fe,0x3df07a88a6f,0x18181c5835a,0x2a5421d842c,0x6f1,0x3f6c6740afc,0x2598039,0x1e202dec4d1083c,0x7d68dba,0x785,0x7a00e3a1c54336024e,0x4d188df,0x1b96299c43c843f,0x35a43c5038c,0x324c3178135,0x6b2,0x1d462e902440481,0x0,0xa8d,0x63e8a82,0x29384f886ff,0x145010201f2,0xc68,0x614035b,0x26781b3,0x20082978337,0x104c0ca40aa8150,0xe2d0ad012840a10111,0x25003d00056,0x7b6042f,0x37f,0x7418a3c0df612641350215,0x53a8250,0x15d020b03c40187,0x144,0x69d8098,0x24680b68007]

private def p4 : Array ℕ := #[0xea4,0x180c195c09080b2,0x7070366,0x3f9479e083b,0x4fa,0xb9f16381728171011c,0xb44139c1d502a0,0xc8a13c020e423b83ce,0x12e01b901b7035a,0x2ed8441,0x334055900ee,0x112,0x37c01c6,0x3df86d28cb616d823d82c004bd,0x3cf07168d97,0xd200aa,0x0,0xbc8,0x75f8e6a,0x63284b2,0x2df8469882c,0x55a895e113e178c2a48302,0x1d46361826c8430,0x1f1437b049103d0,0x1e741e1021e,0x25580c6,0x1cac239c3d3040e,0x11d,0x3a3459a05e2,0x7cf0f97,0x1d601740206,0x3c1869c8c05,0x69f0a4113900a500998060,0x22903800430,0x1f3415841af81f8,0x558,0x2378376,0x0,0x261035e836e,0x1aa21ffc2b20183,0x10c,0x35d0397,0x471,0xb96,0x7048a93,0x7ba0d1414d81a50345,0x37746cd8ba916761f1c2288228,0xf7c167a28a82828381,0xf09,0x179,0x3ee0586022d,0x1ae424a834f03d8,0x3244281840d,0x0,0x6d98d4e,0x20982580242,0x6370187,0x198829f45128132,0xc5417562d6c25b807f,0x6a88af5,0x0,0x17a428143ee04b3,0x1fbc3b242540344,0x3dac68007b4]

private def p5 : Array ℕ := #[0xf0a1c142d6024a,0x2d1,0x3d584c60031,0x156e15941fe8192,0x0,0x6710a7e12b01908130,0x5320512,0x39d843f,0x3e6436602bc,0x38f46e70242,0x31b847c0121,0x24d8098,0x5338252,0x4f,0x4f28245,0x0,0x2bf451300c6,0x79a8d870f180fc41de807d,0x2c64326040c07020b600fa0123,0x13d0152c13081d5,0x28dc3da80ab,0xac611bc11281fb0080,0xf991c8827cc25083a4,0x640091a,0x177a1d340e0809d,0x3ab04ad04b0,0x1bd2105816b0155,0xb98,0x68e09a6,0x7f20857,0x7a1027b,0x7ed0215,0x1eaa269409d80fa,0x1aa0333449a888c0f8417a42e38476,0x2fd03c48237,0xe0f,0x1d24388831a00e2,0xa5512b01fb40f1015f,0xf581df436a06ae,0x6a687750d500cc81508223,0x1e1c32786270274,0x272823c0338,0x18680c8,0xf5a1dce282044d8586,0x0,0x1b2421a02dd,0x0,0x19a832443570379,0x4d8,0x1fac21b0126,0x3e043c4060d,0x1a582248153,0x4880704071803a,0x53a00e8,0x36bc696896f11cc1f5c1ca0303,0x7350316,0x516065f,0x12ac19f01a1012a,0xfbc1eb62f9435e0241,0x78b0d90180c1af023983cf,0x6a70c7d,0xf1c,0x41a03db,0x0]

private def p6 : Array ℕ := #[0x1d92339814f01d0,0x6df8a49,0x241044c,0x7550331,0x58e,0x948,0x0,0x76c,0xa4811ec1b781fd8334,0x76b0c70188e2d803d00221,0x289c4c18431,0x36c069c03c4,0x104,0x37a03b500d9,0x9c,0x214812101ca,0x5558561,0xa58146c257c32404e4,0x61808e5,0xe34,0xccd18a626f439d84c6,0x9cd,0x7978e5a,0x25b04740009,0x2f0858889bf12781b800af80f6,0xa9d13ca273c29703ed,0x3d4853f03c1,0xf5911b61ae00f30166,0x2fb85f40054,0x650,0x2a64205822c,0x1de03238402,0x2a602cb0347,0x2f6847e816f,0x3a5838c8498,0x1c5e1038072005b,0x7c08074,0x8da0b9615900920093,0xd2216f4194031b,0x1c1,0x19662b884d0844f,0xfbc160821181ef,0xd5b13ca1f7438d067108900ffc0690096,0x4d48005,0x1e36396432a017d,0x589075d,0x26d8232044d,0x304447d80dc,0xeb11a961c8c1d68069,0x7ba,0xf49101a0cac0d58130,0x1b4014a80a3,0x58c05c6,0x19f2233c1be832b,0x0,0xa03,0x0,0x7cc8ef8148e1a1809a0097,0x73f0924,0x7310c5413400ef81a7,0x3e5866a05af,0xf43184a286043f86fb,0x0,0xe8112c21adc30e840f]

private def p7 : Array ℕ := #[0x63c8006,0x7d5875f,0x269c19c8105,0x1ce839245bd065f,0x1bd02fe049888ec0b0c15d823283d9,0x43d,0x1630169c28a033f,0xbe0,0xf5a0dd00ee80f6808a,0x19e029cc44d062f,0x793,0x49e06ae,0x5f903ec,0x5cf062c,0x1d2a270c4af80e2,0x3c003f5,0x29381c6,0x1aee2bf83c402a0,0x18bc2e2024e,0x16742ca82ec051c,0x299c38683e1,0xa8b,0x18d82590328,0x7600df,0x2f184c101f2,0xc,0xf8e,0x3d486fa,0xc0017c02500347031a,0x3cf86928399,0x838,0xde9,0x34f03f50092,0x5f188020d220ac00b8806e,0x7030b8c1054194430c057e,0xf9e1eda29a42a9007f,0x1d7c2d203c08434,0xf1018d82cb,0x22002e102e8,0x2d5438b0430,0xe1b,0x11d215cc23e02de,0x32f05970812,0xef41884156005d0006,0x3c0014,0x508,0xf7d1e1c2360166814e,0x367869a00f4,0xd3c188a21902aa0432,0x5e40593,0x56582dd,0xbaa15d627a02f80496,0x37b04bc08cf10fe12c4213037d,0x16ec158819d01ec,0x381456e08dc0acc12482308150,0xd2617bc18e803c,0x3db859385d5,0x371860186c7,0x2d744df05ba,0x43382a9,0xf0610ac12f80a4007a,0x7460c69039a06c00c18022,0x6a2,0x0]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0)))

private def marked (d : ℕ) : Bool :=
  let x := d-44498634
  inBucket (x/512+1) 9 (packed (x%512))

private def upperSums : List ℕ := [73348995, 72336607, 70252798, 70369616, 68285807, 67273419, 72601460, 71589072, 69505263, 69622081, 67538272, 66525884, 68618948, 67606560, 65522751, 73579459, 65639569, 63555760, 62543372, 71002300, 67276029, 59336139, 57252330, 56239942, 54272951, 71153543, 70141155, 68057346, 68174164, 66090355, 65077967, 67171031, 66158643, 64074834, 72131542, 64191652, 62107843, 61095455, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 73350998, 65411108, 63327299, 71384007, 63444117, 61360308, 60347920, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 72897527, 71492709, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 72303447, 69096214, 68083826, 66000017, 66116835, 64033026, 63020638, 73053592, 65113702, 72041204, 64101314, 62017505, 73800484, 70074213, 62134323, 60050514, 59038126, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 72306057, 64366167, 71293669, 63353779, 61269970, 73052949, 69326678, 61386788, 59302979, 58290591, 73417892, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 73723195, 70840198, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 72941949, 70858140, 62918250, 73572023, 69845752, 61905862, 59822053, 71605032, 67878761, 59938871, 57855062, 56842674, 73374793, 71969975, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 72275278, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 71527743, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 73731147, 71647338, 68440105, 67427717, 65343908, 73400616, 65460726, 63376917, 62364529, 72397483, 64457593, 71385095, 63445205, 61361396, 73144375, 69418104, 61478214, 59394405, 58382017, 73509318, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 73733757, 71649948, 63710058, 70637560, 62697670, 60613861, 72396840, 68670569, 60730679, 58646870, 57634482, 72761783, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 73067086, 70184089, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 72285840, 70202031, 62262141, 72915914, 69189643, 61249753, 59165944, 70948923, 67222652, 59282762, 57198953, 56186565, 72718684, 71313866, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 71619169, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 70871634, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 70228511, 71870973, 68144702, 60204812, 70858585, 67132314, 59192424, 57108615, 68891594, 65165323, 57225433, 55141624, 54129236, 73544352, 70661355, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 73326427, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 71878510, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 72861186, 71848798, 69764989, 66557756, 73485258, 65545368, 63461559, 71518267, 63578377, 61494568, 60482180, 72598943, 70515134, 62575244, 73229017, 69502746, 61562856, 59479047, 71262026, 67535755, 59595865, 57512056, 56499668, 73031787, 71626969, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 71851408, 73493870, 69767599, 61827709, 72481482, 68755211, 60815321, 58731512, 70514491, 66788220, 58848330, 56764521, 55752133, 72284252, 70879434, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 71184737, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 70403491, 72045953, 68319682, 60379792, 71033565, 67307294, 59367404, 57283595, 69066574, 65340303, 57400413, 55316604, 54304216, 73719332, 70836335, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 73501407, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 72072433, 68346162, 69988624, 66262353, 58322463, 68976236, 65249965, 57310075, 55226266, 73677618, 67009245, 63282974, 55343084, 53259275, 52246887, 71662003, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 72191613, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 71444078, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 71416324, 67690053, 69332515, 65606244, 57666354, 68320127, 64593856, 56653966, 54570157, 73021509, 66353136, 62626865, 54686975, 52603166, 51590778, 71005894, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 71535504, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 70787969, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 73661117, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 73070343, 71103352, 70090964, 68007155, 72739812, 64799922, 71727424, 63787534, 61703725, 73486704, 69760433, 61820543, 59736734, 58724346, 70841109, 72483571, 68757300, 60817410, 71471183, 67744912, 59805022, 57721213, 69504192, 65777921, 57838031, 55754222, 54741834, 71273953, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 73819845, 70093574, 71736036, 68009765, 60069875, 70723648, 66997377, 59057487, 56973678, 68756657, 65030386, 57090496, 55006687, 53994299, 73409415, 70526418, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 72371928, 68645657, 70288119, 66561848, 58621958, 69275731, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 71961498, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 72491108, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 71743573, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 70314599, 66588328, 68230790, 64504519, 56564629, 73886775, 67218402, 63492131, 55552241, 53468432, 73324602, 71919784, 65251411, 61525140, 53585250, 51501441, 50489053, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 70433779, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 69658490, 65932219, 67574681, 63848410, 55908520, 73230666, 66562293, 62836022, 54896132, 52812323, 72668493, 71263675, 64595302, 60869031, 52929141, 50845332, 49832944, 73760182, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 71903283, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 67776141, 64049870, 73765523, 72360705, 65692332, 61966061, 54026171, 72753135, 71348317, 64679944, 60953673, 53013783, 50929974, 73669141, 70786144, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 71877833, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 73526180, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 72078263, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 73912599 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<44498634 ∨ 46585237≤q-156659319-u) || marked (q-156659319-u))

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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := RankAbsence.answer
