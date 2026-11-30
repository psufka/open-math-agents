import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private abbrev cap : ℕ := 83595395
private abbrev rank : ℕ := 5
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([236491748,236529817,236538752,236538973,236613294,236639983,236688203,236707110,236714534,236735329,236858666,236964850,236971171,237013240,237066202,237073738,237145761,237157412,237157699,237157894,237160298,237207840,237208054,237312756,237313861,237324469,237355094,237370386,237387518,237409635,237431021,237471255,237471356,237520005,237612275,237612562,237613380,237620023,237621522,237626459,237889976,237892895,237965862,238015327,238081176,238115340,238123999,238170282,238187630,238202616,238220228,238253775,238275003,238287249,238291578,238365578,238384434,238396631,238464712,238625165,238638701,238649013,238649546,238767329,238867719,238876286,238902364,239002954,239017875,239041152,239188659,239195168,239281696,239287222,239302612,239323541,239339039,239366380,239444847,239546514,239577268,239639252,239785811,239897676,240000623,240034986,240152606,240253173,240254714] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 59352790

private def p0 : Array ℕ := #[0x8e,0x7830ec40e8e15e81e00028,0x2d4c51f001d,0x466885a903216c62b801948289,0x158105f407f4090800d,0xabd917421ec43846110113,0x8a38acb,0x2696473031600da,0xf9b,0x51642d785880476079805a0021,0x2ec8087,0x159c260e46c03ee82b0,0xab41219,0x56048170943,0x275630782d9046d,0x1cd0349c24f8010,0x5dc,0x263840986ef85bd,0x445c84a0fb61e1a390c635084a,0x7dd8c5c,0x8eb059b,0x83f8aaa,0x1902202834701c1,0x154f242a3ff46c20d2f,0x2b1e2d8c2d6032a,0x2b1e4d18951063b,0x4dc8429,0x3fc848f,0x0,0x16cc28842678025,0x22e2428c574895e,0x3a0052e070d,0x4d54291051b,0x4fdc90f0b59,0x12101cd82adc241821b,0x5a787fd,0x9a98d17159416d028d02d3,0x46284aa08020cdc0af013c,0x56c499c12e321ea1da417f0150,0x72c0a7e,0x4c104cb81a9,0x1297215a33801ef8362,0x7eb8dad10b60c8417902780492088c07700d1,0x46102ea,0x2a0c3e18796,0x213a2d2c29f81d7,0x1434,0x13b7159e29702be8410,0xfcc,0x1346,0x43f48318e1c,0x20fc3fcc7a50849,0x123004d,0x2a623b7068e8360,0x15b320643f2457007d0,0x140125803ca0423820b,0x4a506a10c37,0x2b1640e470785e9,0x73b0e091248228822d834c,0x0,0x144a21fe1e2c2d081d4,0x546826581b0,0x146924342cc4587075a,0xac01042]

private def p1 : Array ℕ := #[0x4804461814a,0x0,0x270833783a9,0x52787b304c0,0x5590a48083a,0x212836102f885be,0xa6e1322,0x4bd88f58418,0x26364b487b48103,0x3b6025e8488,0x96a106620a039903da041c,0x12b,0xec818002de8212,0xd0e0f781b5418a8042,0x334464984f8,0x39dc49288ad,0x11b8,0x1eec28904ae8002,0x7380536,0x0,0x35705b90620,0x173426a00ea,0xc4c0f4a11681810282,0x7e889a9,0x21083e40532,0x4e8c85902c5,0xd6e,0xe5e19fc31543e3045d,0x1ae0322439b8534,0x12470c2415682a202e3,0x76c8ac7,0x52985a58ace,0x24183f6068e075d,0x153215d40bd00e28187,0xe3b,0x4c405ea06ac,0x27ce484834f014c,0x48002390364,0x2b0a3d74505800d,0xa81021e,0x26fa421043c8327,0x15811b74098c0a000d9,0xa0904c5,0xa7f8ceb,0xfb5178c225c4140516,0x2c4c13101d9,0x254c42647d5855a06a407c80f30149,0x68709b1,0x1502292e348464f0a90,0x9f78e9d,0x2568434c6f0052b,0x3c30700,0x1509270a47ec5130298,0xfbf1f64176c201032f,0x218a1f4817d81f4,0x46d8245,0x40b868d08920ef4162813b,0x35a44370444,0x2ac24dc48f684c7,0x578,0x431c69782ae,0x161c29b42de01fb,0x3d9450989f3,0x2ac841102548045]

private def p2 : Array ℕ := #[0x152428a22c2c0920007,0x33543cd058d,0xab79307,0x4a5c8f709f609ac08b010a8192,0x11bb171e26d831e8464,0x36383d402d4,0x39485e4851c,0x11b113fa21e43778262,0x129807d80eb,0x29ec4468529,0x1bee1a3408e0089,0x27b64c6c97180f1,0x20422dc0567825d,0x28983fc87e38865,0x98280e6,0x2588223,0x8d80767,0x4da46af0cdb,0x138425f249dc9280538,0x50d4978920d1f0c38745f88a18,0x4d088118e30,0x15662a8c53083fd82fd,0x8160f161b88162005d,0xa190f541abc34f814d,0x47587208add11de177025a8282,0x3000402,0x13911a121a940d58027,0x42808418ef5,0x2aea1eb439d84f7,0x0,0xb03,0xcf3,0x507c3ba84b5,0x3b945ea8ab3,0xa310cde,0x64f095e,0x458835f,0x156223f03c0043c0377,0x11f70e020e7c0e581c6,0x7518b1315c4177828b80c7,0x176826d840b06bd,0x7f104a5,0x250849e81fa8137,0x2a0e30ec365028b,0x0,0xfe80e8,0x458835181ba,0x53480cd,0x1067,0x10fc,0x4c807890c7c,0x53808658913,0x105b1f6422c41ec80c9,0x6080570,0x14ff172419000fb0192,0xc710e3e1574210000b,0x13ca2414340052b04ed089611101fa0026,0x13cc1bac1f203d0,0x143a12f4194406d8007,0x35185940164,0x2b8c34e014a,0xad90c5712761de03b7023c,0x7fa0e1b17c417d8299812f,0xfb2]

private def p3 : Array ℕ := #[0xb75,0x7de,0xc3e,0xee0,0x2a0c47107418cdb,0x8fe8bf4,0x49c084e0fb41e7a334c4ea05bf,0x12b424683c642a784a6,0x530c7310b1f1330111818a8104,0x116e11ea1a3c14a013d,0x49dc22301b0,0x3b306ef86fe,0xaee,0x3c0c5d50658,0x559880a001c,0x132722522f5c1af0271,0x3df06d78c7b,0x156e28f818500d6,0x4a9848d04a6,0x2f241ea8069,0x151d,0x27283ec,0x14cd,0x287c27e81f20377,0x474037880ff,0xec812a02020182,0x54c890a840d,0x4db82fa,0x3ca46060662,0x2c80584800e,0x118b20b616b01e002d3,0x4d8c7298e11183e131c0cb8066,0x150e20d63fc855003f7,0x512c7bf85f9,0x5a5081b,0x218240b842702a3,0x41bc4d0044e,0x95e92021da8341c24182f9,0x2b1a4ed005e80b0,0x12ad,0x2930501,0x9b781fd,0x1a7424c83bd01a8,0x5374a3c8e88199430845e8865f,0x85e8b6b,0xce0,0x1407278a312053d8529,0x10541e7e1b5c1dd031a,0xa998fe11aec20a83310142,0xff618882a782c0,0x8918347,0x3f307210a02,0xa440f36180c2fe42398208,0x527020c803e,0xdce16d42910397,0x15b416202b18422,0x961921413601ec425a83c8,0xc8d,0x7598c13,0x88f896e,0x1294,0xadd,0x2a4e322c1be00c5,0x2b2a52dca07134422d6426060b0a5b]

private def p4 : Array ℕ := #[0x34c01d4,0x16e62a704e5013c,0xac013f61bfa20082338433,0x29d446b444986c209040fdc1a7026a,0x53f89180a5e100e0c2c16b824b,0x155a20ac0908005,0x1678130019b00f6,0x403c7b20eba14d217fc28b80ed,0x990,0x28ce2e483e1804e,0x3c884e80526,0x379c3db834c,0x6070181,0x4df891f8a1c,0x8cd,0x26da3ee062606fa,0x828028b,0x12181f96286c28e817f,0xe541c8e350c4d5890211ea20e032f863d,0x1f5831a83ff82ad,0x7428067,0x3550158,0x11e117662b2c33081d5,0x29b045f486a0724,0x11461b862fd01d40317,0x7c202ea,0x14572736392466503ae,0x13e,0xfd01eba29f84888086,0x0,0x65702db,0xab21066,0xabf94f42896352859603ef,0xa040ea9,0x1268243c218441284ac,0xa6507fe,0x11ba1c3025f81c9,0x9218c15069008dc0ac80b0,0x54e8a91126015d41d680af0029,0x26ee46a07128da313ca25702050379,0xee0,0x4ff436a8308,0x9cb13821398220837901a0,0x40c862d82b7,0x38186d00732,0xdc4,0x17b8041,0x2b5043804550451,0xa33931c,0x3cfc6ae05e7,0x144d284c2afc2ad04ea,0x13e02610020,0x79003a7,0x28d43438302000f,0x4f644df02fb,0x155124f039440590092,0x7c387e2,0x14191c6c1d5023883aa,0x248c483c8d10cbd17ac20582be0297,0x4d508e90e02,0x4de07130d95,0x22ac1ac817a,0x26fa39783f0014f,0x14a0112]

private def p5 : Array ℕ := #[0x26202e6c32482b8,0x41cc5908a9e,0x12bc155827542ad0469,0x114d1594256c1fc8350,0x4e1c7550e44,0x138e17f624683d8853c,0x56cca4b9405,0xfa5,0x4d7c94e095e,0x1271231430e05c38b3013641778167016c,0x9db0dbe162629145130345,0x27b42bd039a8437,0x1f9e243439701dc,0xc6418bc03280298019,0x4c6c7f186c6,0x133c17fa2c3c2408289,0x2a1051e486a8478,0x587060c,0x83f0973,0x51789fc0f0c,0x46bc24200d1,0x260016d,0x286a19042ed0109,0x26420e781c88338,0x11ec17242208077804b,0xa6c1372218e3f687100d29,0x14ba19d2215024c8265,0x2b34374052d88530f201b9c0a4010c,0x483c50f807b,0x233e3e447678dd20d940ac80f98007,0x9cf0b88,0x55fc9709155145813682618262,0x17c0152,0x87a0f271b821e4421180df,0x298052cc418001a,0x196c220c1d08221,0x29d03a30522,0x171c25b831e0034,0x279649a84a283f3,0x0,0x9ea1315,0x1230,0x8078f6e159e2af437e01aa,0x77a099a,0xaa2931a1d421e9c12a821d,0x100c1cc635284360625,0x7dc8c9b151c1ff03a982c4,0x8ac,0xef71a8a275c3498485,0x7c,0x128f24d41f543248050,0x6850ad6,0x28682fc036a85e8,0x4a248fe8c6e134e17f02f6044f,0x434c0d50069,0x21503b945c7019c,0x0,0x548884190711fa01d782180100,0xd66,0x53604048377,0x4bf845c0724,0x462,0x477060a06a2,0x7858ab314720e5408a0043]

private def p6 : Array ℕ := #[0x131e22001fd8308846b,0x23c,0x11311bda1ff82578316,0x103e1a941e082c4,0xbb0174019382c90040,0x36c856e8783,0x58081fe,0x401c741839e,0x2b0805880aa80d9,0x9ad0c3c,0x50041ec8082,0x315,0x81f,0xc56136c1c1002d801a,0x4f9886b0fb4,0xbc5,0xe5f,0x9d093681b64298c4300511,0x280231644ba88780e0e0c980f38016,0x11fb2044300834705f4,0x287440507f185c8,0x216a38145df07f7,0x36546760341,0x68d0c7012d01af013b,0x113c21ce2f2c25302a6,0xe91,0x65785e909f613c81bb8354,0x34c85d20888,0x1ed432e02e70579071604c003e0027,0x55a047a80ee,0x149c,0x14131fe63e101a181c4,0x1c2836a85780ac5,0xcbb11b4172825400e1,0x8888609,0x52701a98223,0x51d09dc91721cce30805b0885c,0x4d249500e821cc437dc6a708f5,0x2b6c37bc5f606ef0a2c0ec0131004a,0x52b473d8b21125c177028404d7,0x10441f800e4c17c80b2,0x7f20b9d0c960c5014481e0,0x22b038f063c8517,0x127e18c02ed83ed,0x8dd,0x83b0f7c100e06f80d180f0,0x337c1130098,0x718,0x0,0x1384,0x0,0x14b5287c506c8ea05c2,0x4eac9810088,0x1020102c18142ff02c4,0x1bec2e403ce063e,0x1ade251c35883f5,0x12e020c02ffc1bb00a3,0x7f7839a,0x26841b78015,0x4d4025a0314,0x21b01dc826c0220,0x35e02408330,0x4014202000d,0x0]

private def p7 : Array ℕ := #[0x143321941b942b502fc,0x50a80e980b0,0x49204768040,0x710848e,0x2afe4b9443c000a,0x50d85f90600,0xfde18ca26a44c1044e,0xac61269,0x13431d701fec043006e,0x3ff45b182ea,0x1021,0x155c242e1f502aa03ad,0x87d0cdd0d30159c27204e3,0x4dc0267,0x15f42110313008f,0x412c68e049c,0x6a7826c,0x55c09550ea11c0e253c37000f4,0x13d51560268448587fa,0x16f82d884dd,0x0,0x280839e04b0,0x5198343,0x40107198c7b0fb218e81b40026,0x4e245b003a0,0x13482098157,0x8f08a17,0x496,0x121617b0206c18882c9,0x2d8c321801f,0x1c7429404e5031a,0x91491a3,0x13431e0628043540156,0xa1b910721f441907280b12,0x29f82cc,0x26fc40084568243,0x29902da853c,0x4c4475888c9,0xacf118e,0x50cc88a101b,0xff,0x4c0c7e58f6a,0x9f008c40b780ce,0x11ae2318231443e8373,0xacc9117,0x5cc86d5,0x76584f3,0x31ec38500cc,0x218c3fd46ca0607,0xa0e8dac1a10203019701fe,0xe6112a2243c38e835d,0x26384b205b48af0106e1ac42cf025f,0xa32937324ec2c0053e85ee,0x0,0x8498ef317ae2efc596054f,0x23983598212,0x9740dbb197020141d28077,0x682,0x3a9049388c2,0x24,0x8a68bfb,0x518087385f1,0x8068fcc143c1b3c340002b,0x29764d549a40df61776231433484e4]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0)))

private def marked (d : ℕ) : Bool :=
  let x := d-39159179
  inBucket (x/512+1) 10 (packed (x%512))

private def upperSums : List ℕ := [67328695, 65244886, 64232498, 62265507, 68478599, 65271366, 63187557, 62175169, 60208178, 68043070, 67030682, 63823449, 61739640, 60727252, 58760261, 67295535, 66283147, 63075914, 60992105, 59979717, 58012726, 67033292, 59093402, 57009593, 55997205, 54030214, 47726784, 67822490, 64615257, 62531448, 61519060, 59552069, 67386961, 66374573, 63167340, 61083531, 60071143, 58104152, 68606417, 68723235, 66639426, 65627038, 62419805, 60335996, 59323608, 57356617, 66377183, 58437293, 56353484, 55341096, 53374105, 47070675, 68299756, 67296623, 67413441, 65329632, 64317244, 61110011, 59026202, 58013814, 56046823, 68632897, 66549088, 66665906, 64582097, 63569709, 68302366, 60362476, 58278667, 57266279, 55299288, 68046125, 64319854, 56379964, 54296155, 53283767, 51316776, 45013346, 68197368, 67184980, 65101171, 65217989, 63134180, 62121792, 66854449, 58914559, 56830750, 55818362, 53851371, 66598208, 62871937, 54932047, 52848238, 51835850, 49868859, 43565429, 65850673, 62124402, 54184512, 52100703, 51088315, 49121324, 42817894, 38835382, 66952529, 65940141, 62732908, 60649099, 59636711, 57669720, 68474736, 67471603, 67588421, 65504612, 64492224, 61284991, 59201182, 58188794, 56221803, 68807877, 66724068, 66840886, 64757077, 63744689, 68477346, 60537456, 58453647, 57441259, 55474268, 68221105, 64494834, 56554944, 54471135, 53458747, 51491756, 45188326, 67429795, 66417407, 68510471, 67498083, 65414274, 65531092, 63447283, 62434895, 67167552, 59227662, 57143853, 56131465, 54164474, 67762936, 66750548, 64666739, 64783557, 62699748, 61687360, 66420017, 58480127, 56396318, 55383930, 53416939, 66163776, 62437505, 54497615, 52413806, 51401418, 49434427, 43130997, 66315019, 65302631, 63218822, 63335640, 61251831, 60239443, 68698371, 64972100, 57032210, 54948401, 53936013, 51969022, 64715859, 60989588, 53049698, 50965889, 49953501, 47986510, 41683080, 63968324, 60242053, 52302163, 50218354, 49205966, 47238975, 40935545, 36953033, 68740677, 66773686, 65761298, 67854362, 66841974, 64758165, 64874983, 62791174, 61778786, 66511443, 58571553, 56487744, 55475356, 53508365, 67106827, 66094439, 64010630, 64127448, 62043639, 61031251, 65763908, 57824018, 55740209, 54727821, 52760830, 65507667, 61781396, 53841506, 51757697, 50745309, 48778318, 42474888, 65658910, 64646522, 62562713, 62679531, 60595722, 59583334, 68042262, 64315991, 56376101, 54292292, 53279904, 51312913, 64059750, 60333479, 52393589, 50309780, 49297392, 47330401, 41026971, 63312215, 59585944, 51646054, 49562245, 48549857, 46582866, 40279436, 36296924, 63601581, 62589193, 60505384, 68562092, 60622202, 58538393, 57526005, 65984933, 62258662, 54318772, 52234963, 51222575, 49255584, 68670794, 62002421, 58276150, 50336260, 48252451, 47240063, 45273072, 38969642, 67923259, 61254886, 57528615, 49588725, 47504916, 46492528, 44525537, 38222107, 34239595, 67880160, 66475342, 59806969, 56080698, 48140808, 46056999, 45044611, 43077620, 36774190, 32791678, 32044143, 68164819, 67161686, 67278504, 65194695, 64182307, 60975074, 58891265, 57878877, 55911886, 67729290, 66716902, 68809966, 67797578, 65713769, 65830587, 63746778, 62734390, 67467047, 59527157, 57443348, 56430960, 54463969, 68062431, 67050043, 64966234, 65083052, 62999243, 61986855, 66719512, 58779622, 56695813, 55683425, 53716434, 66463271, 62737000, 54797110, 52713301, 51700913, 49733922, 43430492, 67638952, 67755770, 65671961, 64659573, 66752637, 65740249, 63656440, 63773258, 61689449, 60677061, 65409718, 57469828, 55386019, 54373631, 52406640, 66005102, 64992714, 62908905, 63025723, 60941914, 59929526, 68388454, 64662183, 56722293, 54638484, 53626096, 51659105, 64405942, 60679671, 52739781, 50655972, 49643584, 47676593, 41373163, 64557185, 63544797, 61460988, 61577806, 59493997, 58481609, 66940537, 63214266, 55274376, 53190567, 52178179, 50211188, 62958025, 59231754, 51291864, 49208055, 48195667, 46228676, 39925246, 62210490, 58484219, 50544329, 48460520, 47448132, 45481141, 39177711, 35195199, 66982843, 67099661, 65015852, 64003464, 66096528, 65084140, 63000331, 63117149, 61033340, 60020952, 68479880, 64753609, 56813719, 54729910, 53717522, 51750531, 65348993, 64336605, 62252796, 62369614, 60285805, 59273417, 67732345, 64006074, 56066184, 53982375, 52969987, 51002996, 63749833, 60023562, 52083672, 49999863, 48987475, 47020484, 40717054, 63901076, 62888688, 60804879, 60921697, 58837888, 57825500, 66284428, 62558157, 54618267, 52534458, 51522070, 49555079, 62301916, 58575645, 50635755, 48551946, 47539558, 45572567, 39269137, 68222754, 61554381, 57828110, 49888220, 47804411, 46792023, 44825032, 38521602, 34539090, 61843747, 68771249, 60831359, 58747550, 66804258, 58864368, 56780559, 55768171, 64227099, 60500828, 52560938, 50477129, 49464741, 47497750, 68317778, 66912960, 60244587, 56518316, 48578426, 46494617, 45482229, 43515238, 37211808, 67570243, 66165425, 59497052, 55770781, 47830891, 45747082, 44734694, 42767703, 36464273, 32481761, 66122326, 64717508, 58049135, 54322864, 46382974, 44299165, 43286777, 41319786, 35016356, 31033844, 30286309, 68196691, 67184303, 65100494, 65217312, 63133503, 62121115, 64214179, 63201791, 61117982, 61234800, 59150991, 58138603, 66597531, 62871260, 54931370, 52847561, 51835173, 49868182, 63466644, 62454256, 60370447, 68427155, 60487265, 58403456, 57391068, 65849996, 62123725, 54183835, 52100026, 51087638, 49120647, 68535857, 61867484, 58141213, 50201323, 48117514, 47105126, 45138135, 38834705, 62018727, 61006339, 58922530, 66979238, 59039348, 56955539, 55943151, 64402079, 60675808, 52735918, 50652109, 49639721, 47672730, 68492758, 67087940, 60419567, 56693296, 48753406, 46669597, 45657209, 43690218, 37386788, 67745223, 66340405, 59672032, 55945761, 48005871, 45922062, 44909674, 42942683, 36639253, 32656741, 67901288, 59961398, 66888900, 58949010, 56865201, 68648180, 64921909, 56982019, 54898210, 53885822, 62344750, 58618479, 50678589, 48594780, 47582392, 45615401, 66435429, 65030611, 58362238, 54635967, 46696077, 44612268, 43599880, 41632889, 35329459, 68570891, 65687894, 64283076, 57614703, 53888432, 45948542, 43864733, 42852345, 40885354, 34581924, 30599412, 67122974, 64239977, 62835159, 56166786, 52440515, 44500625, 42416816, 41404428, 39437437, 33134007, 29151495, 28403960, 67245179, 59305289, 66232791, 58292901, 56209092, 67992071, 64265800, 56325910, 54242101, 53229713, 68357014, 61688641, 57962370, 50022480, 47938671, 46926283, 44959292, 68662317, 65779320, 64374502, 57706129, 53979858, 46039968, 43956159, 42943771, 40976780, 34673350, 67914782, 65031785, 63626967, 56958594, 53232323, 45292433, 43208624, 42196236, 40229245, 33925815, 29943303, 66466865, 63583868, 62179050, 55510677, 51784406, 43844516, 41760707, 40748319, 38781328, 32477898, 28495386, 27747851, 64409536, 61526539, 60121721, 53453348, 49727077, 41787187, 39703378, 38690990, 36723999, 30420569, 26438057, 25690522, 24242605]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 68833151 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<39159179 ∨ 42011002≤q-156659319-u) || marked (q-156659319-u))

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
    change d≤59352790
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<68833151; change q≤156659319+83595395 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := RankAbsence.answer
