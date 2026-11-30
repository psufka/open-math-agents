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

private def p0 : Array ℕ := #[0x9310eb81ac8169005d,0x8f9082a0a3412101fc,0x11ee18b42760167,0x195,0x106,0x5530136,0x26202cf0023,0x24281fa022c,0x2d88570,0x54b8246,0x85d,0xb000550083,0xa8d,0x0,0x18c42f20122,0x16b01fa81d7,0x26b022d,0x896,0x38d846f,0x4e388920f6614200eb012c,0x26803ce,0x3dc00a7,0x722,0x32,0x2900298,0x22142af8018,0x0,0xf6802b,0x52f8214,0x4b2071005ae0b380a00025,0x1d80202,0x507,0x463873f,0x8200ab,0x9f8,0x152,0x2abc54907e90f500f9018802b3,0x16840ca8046,0x220830c,0x28c8506842f,0x11bc1c101278232,0x26f408e806a,0x23303fc,0xe480de00f7,0x55309ea10700f3c17f807e,0x424,0x0,0x286431b028e,0x1ef02e0,0x158c15501fe,0x91b,0x2cd8287,0x2a2445d0731,0x358,0xe12166423000bb,0x9de0e6a14a41bc0222,0x13dc1df4399001b,0x740,0x0,0x10d219ac1ac017e,0xa8f0f8c17c821b82ee,0x0,0xa051220199c2b404d0,0xb820f301d582b2]

private def p1 : Array ℕ := #[0x161026c022f,0x46e86c8,0x39d80b0,0x2bc,0x283831904da,0x28b44eb087310341ce83008395,0x283c2f88015,0x41905f9,0x2ae029c01ae,0x117c196819e0176,0x27943cb8100,0x11981c4426882b3051607dc0d6000b,0x18b8258,0x4a0805e,0x1a9834283fd,0x2c8050909ac1108120000e,0x24983c5,0x119809400a0,0x29a003b,0xa34,0x29f,0x8ea,0x154e1dac0410016,0x9731024122010481d4,0xc081140225007b,0x174808a,0x134c227c1560247,0x299045b,0x291c44c0338,0x1b5c10880c4,0x86a0e6c0ba00a3003f,0x1db437f0558,0x7940e8011440f38038,0x407025c,0x3a1,0x78e0b4a15e4168021b,0x2acc0f180a6,0xfc80b8,0x4ae,0x237831a84aa,0x26201b20253,0x14840f28084,0x39a83e9,0x7e,0x7f,0x42905c209ca11b42100319,0x12fa20c82c48109,0x5370a170e5619642608312,0x54005e5,0x24401b0,0x8330b540d100bc011d,0x0,0x1f280f7,0x4f002b4,0x243c104001f,0x2b0852d,0xc48066,0x180,0x36703c7,0x40080a5,0xbe6114409580f8,0x431830c,0xa6f,0x0]

private def p2 : Array ℕ := #[0x1d8836404b9,0x3f7,0x12c6191406980b5,0x558,0x3fa0111,0x27b02e202ad,0x0,0xed41ba0195,0x45a,0x44a86a1,0x104,0x0,0x9c6,0x9a6,0x27b,0x4ed8793,0x6d6,0x119011080bc0146,0x20c83b106c9,0x277,0x287444f01ed,0x2a3005f8068,0x68f,0x1e581d5,0x2330434,0x6af,0x4218301,0x50d0031,0x2654413836d,0xa93,0x0,0x60f,0x2290420,0xace0bb81198157,0x275c2a8818d,0x84a0c46152429f8150,0x20503330342,0x11d60a800ee007b,0xef81bb835283fc,0x1c3826c8475,0x4a40652,0xbb609b4133008b,0x525822c,0x119a1d180e9803d,0x12ec122809480e8,0x30e,0x26f027f0494,0x150822a,0x420850d,0x0,0x47e8863104615e80ae0089,0x4a1,0xa950af410bc168827f,0x157a29584d006d6,0x119c1ecc35e82c4,0x92c10461a0c319828e,0x2a38365,0xa0c11f019b825d,0x256818b806e,0x43b04dc078406880660016,0x14c81f902d501b2,0xfb015c8235840a,0x34801c0,0x309854d]

private def p3 : Array ℕ := #[0x0,0x8540a9210d81c1806b,0x90110f21bf02a30057,0xe1216ac2ac80e4,0xf8,0x4d4,0xa6112ba24e834401b0,0x20843f7835e,0x1c603168537,0x262c1c50348,0x114e082810080da,0x11e,0x4ea88fc0f581d141f982d4,0x3bf03d4,0x8270afc0d54178004c,0x0,0xebc1a2809c,0x13340a3810a,0x17a8147008d,0x0,0x27d038a000d,0x153626f02f38176,0x2748448850c,0x415,0x97b,0x9c8136c1da023b,0x1db034403f8,0x19a025b80a7,0x11b,0x42c062f,0x0,0x8500dd80fe01bf,0x3d381f8,0x231030d8568,0x53b,0x3cd00b2,0x0,0x8d0101c1ca81088064,0x5468223,0x12981f2018e,0x515,0x4b103c2,0x6a3,0x229441e03f5,0x10fc14e807480b2,0x482078b0d70166027f01e6,0x44300e2,0x285,0x23d41e90206,0x55a062a,0x103e1a8c0ae8026,0x24802d0037e,0x20fc2f50494,0x9fa0d7812a009e,0x0,0x4328188,0x28b0288,0x25f436a03eb,0x2fa,0x0,0x7d8,0x169811d,0x2b6,0xd5813fc24e0403]

private def p4 : Array ℕ := #[0x120808140990012,0x300,0x4a8852b,0x0,0x14b81eb0253,0x9c610500e7814e011d,0x22581cd001a,0x6f907c008cc0520064,0x4d7091b,0x0,0x4fe02df,0x0,0x16b408880bb,0xa6,0x1f6436e8312,0x0,0x0,0x28f8402855c,0x0,0x96610b61bf435804db,0x20f433c0576,0x0,0xa27,0x51c835a,0x23a81a002a2,0x1eb024d0253,0x173,0x28141ca82ca,0x2e6008a,0x5b8,0x24b02528225,0x659,0x20d835e0015,0x3b0,0x3a40431,0x296029c,0xaa612841d8830a8469,0x52c080b,0x14d40cf016a8177,0x175c0a68128,0x150c091805100a0,0x287025083e0,0x2d204b3,0x114c174c2d70364,0x27803f78311,0x1354257427f81bc,0xaac,0x17d42640046,0x1a50032,0x70b074c0b500a5003c,0x100c05cc09400d3,0x4b988ef10601d0c32304be,0xa36,0x46e08d1,0x29a845201bc,0x1312261829003bc05c0077007b808f,0x1ce435d0667,0xab4,0x164c10501ae,0x32e8126,0x24b039f,0x127a127812a017b,0x3c70599,0x2db8574]

private def p5 : Array ℕ := #[0x191021201a3,0x35f0526,0x4900798,0x14ce1ec01598093,0x24083c082e2,0x51f83fb,0x31a,0x35e04b0,0x229,0x86d0b88139024401df,0x134c20000f7,0x19e40d980e1,0x3b7852e,0x2f8800d,0x4c508910df417a020400d7,0x48f080e0cea0dc4170006d,0x26604a4849d,0x24443588013,0x52c0950031,0x12b80be,0xdaa197021600e9,0xb1,0x27a81470196,0x27f03c6840c,0x113c1d5425c8380,0x7ad,0x9b0107,0x837,0xdfc15000bb,0x27704610516,0x94f0c9612a4128000a,0xa720e0019543268105,0x0,0x91e084a10100be0174,0xccc14401c1,0x49b07060ade0f0c1338212,0x38b,0x147415980be,0x7b3,0x588,0x961,0x3e1,0x1d4812a0207,0x2bd01cf,0x3ab04e2,0x4b9,0x125e249c33f02b1,0x51803d6,0x22b0170,0x31804b5,0x9d811f416b80c7,0x25d416801d0,0x1fdc2c68398,0x1f7,0xa7,0x20c81b20115,0x0,0x22d,0x2da,0x28c03c38127,0x1e4c2750362,0x256034f0255,0x12ae21d031d8151,0x49b01d0]

private def p6 : Array ℕ := #[0x9cd,0x19cc2d88308,0xb5412a81ec0301,0x630,0x17402808207,0x3cd8523,0xc7c0fbc1ca801f,0x3ce,0x624,0x0,0x5308a2c,0x3e2063c,0x0,0x0,0x28704b38885,0x153027f80e801be,0x94d0bc41374244037c,0xfdc19142ed80b5,0xa72121423a81d801bc,0x13842238238,0x29d438c040d,0x66f,0x9940f720b5c109008a,0x95a11fc10d81e782e9,0x24041a18215,0x43c8816,0x28f009a00f3,0x0,0x125,0x72f,0x1a7411481dc,0x7b70ec4195826184b9,0xa52123e1c9433b033c,0x496,0x512,0x13e41bc43738455,0xea80dbc0f900bf,0x54985b109d813841b200bf,0x98b0e2018cc2e18467,0x284c30e84ef,0xab911a01fe83058559,0x23802070239,0x183026a83d4,0x2a501b3,0x3aa,0xa140b3c12d81148080,0x1e743c9835c,0x25403c28657,0x409057e,0x20980da0117,0xf681cd038e,0x8de0c921330141019f,0x15180b98036802f,0x4868741,0xd46172416402be,0x20cc08b007e,0x11a819a80618086,0x28082d284fb,0x2468359,0x50f06c70d080f441908085,0x115e1d501ad0074,0x636,0x0,0x10b01bd42d78209]

private def p7 : Array ℕ := #[0x6d60b501238198008d,0xe7619d02858217,0x241c0ff80d1,0x2e0028c,0x2d582a0,0x2d102f9,0x1ac0220,0x723,0x43f883c0faa1c7c2720010,0x10920dfc08e8043,0x1aac201002c,0x8e00c740d380b200e4,0x14d814280b6,0x0,0x111217d412d8141,0x19481ce,0x17881ea,0x0,0xf2417f01c900eb,0x12a205400328022,0x174c1df01b5,0x47b,0x8b,0x17500e1,0x0,0x3f006dc,0x28844c30914,0xa2d13b620403ae82b6,0x0,0x4678626,0x235c2c30466,0xea813100bd8083,0x734,0x3e5006f,0x982,0x34c03c0,0x2aa445b01f3,0x136c12e01b48076,0x35383cb,0x880,0x4330056,0x52905c9,0x50082cc,0x6fa,0x12000d9412d0006,0x90810c01d00275849b,0xa2e08aa0f9c1ae81d7,0x3e0,0x26d04b8857a,0x351,0x33205ca,0x18b823a01ae,0x1e48321839a,0x1d543a28703,0x0,0x141a1fe01980077,0x58d,0x13d417cc2d30121,0x11d01e8,0x291827902e0,0x43,0x18a,0x3120174,0x7980b10104]

private def p8 : Array ℕ := #[0x9970a4a10dc18b827d,0x45206f0,0x24203698311,0x19d01788151,0x419856b,0x53707530b3c108807280de,0x4c080a8,0x10ce16f81b48213,0x119609f00be80ad,0x20e,0x17902ef8121,0x7,0x11641660232006d,0x47f0755,0x27882600486,0x280847a0557,0x27282938052,0x520,0x104410ac1700182,0x29a83890546,0x516878409ce11ec1df816a,0x31802aa,0x226039c0005,0x8fc08840ab410500ff,0x6870b4e13a00fb81cd,0x117c18541fd8195,0x35f815f,0xd1411b0060,0x0,0xef61d8002f0059,0x140421e024e0293,0x10020cb00d20012,0x1cf,0x22e0091,0x0,0x29782220412,0xa5b12141c942c202db,0x14e018e,0x38e05da09c811f0127818c,0x5bc,0x23bc42a00b2,0x41704f3,0x3dc0105,0x102005f8021,0xd1c14ac10c8007,0x0,0x27c84ac,0x23381d7,0x2300337,0x0,0x17d41ec012f,0x5b5,0x0,0x0,0x155801b,0xd821384145819f,0x4df858a,0x15241fa405d8054,0x73b,0x805,0x2948154015f,0x3c30232,0x741,0xc7a17200f38108]

private def p9 : Array ℕ := #[0x1fb039481f2,0x82b,0x247,0x231025c80c9,0x0,0x26042d18585,0x4cd86f2,0x43204c8,0x45d0169,0x2ab40dd8121,0xe0a0cfc09d805f,0x10e41f30307,0x53a0833,0x189024d,0x45102c6,0x53084cc,0x10b81af01ae80b7,0x318,0x1fb03c984ea,0x7c609100f0c10081a3,0x10f415280f9,0x9cc,0x7a2,0x4c10443,0x1fd817a,0x82f,0x4f382d1,0x5528122,0x17b02938343,0x14a01c7c1d8017f,0x187,0x7f50d52191027702ad,0x9fe,0xf8811e40f80187,0xec41a742bd853509b612e41fa00a3,0x282c38b8003,0xa9210861c842dd018e,0x0,0x4f50240,0x111a11501ff81ab,0x218042802ba,0x54805ab,0x1fe018a,0x270443f861d,0x23f834502a9,0x3308461,0x48f0675,0xa2f0a1211f807f001f,0x24ec2650199,0x10aa1e4c36705ae,0x7a80f3009180be,0x9fb118c22503ce874d0bd611e016b8187,0x69d,0x1e780b2,0x22f8242818f,0x2860034,0x520829c,0x22182d78464,0x3850307,0x27c,0x23f847601e1,0x94f,0x3f182f9,0x1d5026a8261]

private def p10 : Array ℕ := #[0xe380e1411c008c,0xa9410c61ab835303fd,0xa77118a1f382d88308,0x38380a1,0x142e276c3548028,0x4a18003,0x1cfc39986f40ba4085c0e3804f,0x2bb0117,0x11b0104814e817b,0x9d0,0x12dc198c2d880e3,0x255c4a084bb,0x507803b,0x0,0x3d78506,0x29b0289036604d2052007b80e1,0x1b5c318043c,0x2aa049008e00fda1b582f103ba,0x35a868d,0x2d482a2,0xaa210c81f902dd,0xa1912e81b5c1948080,0x4b38181,0xbbc15dc22a8280,0x93,0x88b077a05b808a004c,0x171416900ad,0x1514162c1d180f9,0x3b5,0x7e0,0x3d7854307a20eec0c40092,0x0,0x26c02928070,0x263c37301f1,0x300057c,0x3660207,0xf101ad0150,0x7f10cd204bc083805d,0x23200ac0023,0x1fd02b880e5,0x14c817c01f70151,0x1e8815f017b,0x488867d063a06d40a70068,0x347821c,0x0,0x188816a02d1,0x54c0005,0x7ff,0x4e00726,0x229,0x13841ec8238,0x7d10d3c10a821403f5,0x0,0xa46,0x84b,0x0,0xa7c0b30142013580e3,0x4a104d0091e0ec81a101e6,0x145c265013700cc,0x76f0b240e2813c006a,0x8fc,0x24ec2a0838b,0x3388266,0x54f85c9]

private def p11 : Array ℕ := #[0x793,0x44808200d66147028900db,0xf181c0836783d6,0x2fd,0x4078045,0xac8004,0x175c1258001,0x274c46d8271,0xd1813000be0105,0x297c2dd0422,0x552,0x329816f,0x22a43158324,0x252c25400d8,0x7a4050000c,0x13b4166026980f8,0x3b5,0x800,0x175c1970043,0x1154193820d,0xfb81af014d028a,0x12ce24fc34302d9,0x48602e5,0x1448269,0x44a05eb,0x54987340914068406f8051,0x125c1aa825e,0x120a1d5038705fe,0x7f0034,0x296,0x14fe164015600cd,0x0,0x41486ca0c621488157009d,0x608,0x3978012,0x99d,0x156025801a1027a,0x37b,0x0,0x12d02458462813d,0x28383b203b9,0x13ba22103b882c0,0x8b8,0xb6,0x52a891411e822402c50570,0x49907a00e0a15480be8024,0x1d6834a850d09b8130823e01ce,0x115a1db02c403e7,0x30,0x32b00d2,0x0,0x207839c061c09660a8c0a2004d,0x4ac,0x29282820439,0x32f8417,0x0,0x2a00303,0x0,0x390,0x8640bca0cec13a00e6,0x29e841607d10cea115c1a402fe,0x1d582568466,0x623,0x232030a]

private def p12 : Array ℕ := #[0x9300d0e0eb01bb821a,0xea010f,0x14700c9c0f3015f,0x39986f0,0x29ec41687130db8105015900d0,0x124a23ec1f18349,0x7df0efa0a6012e01f3,0x0,0x14e61e382620482,0x125006c80c5,0x15381e002a5,0x15562218131009d,0x11a41e1c3b48740,0x47e8460,0x3e2805f,0x2584077802e,0x253036b,0x14d228a04248664,0x272841082c6,0xddc1b042c60109,0x623,0x261025901c8,0x1ce8070,0xd1017502a7,0xc2413481cf8377,0xafe0f9412c80e0,0x0,0x64a,0x45b050e,0xab80d78158812e,0x2aa82950279,0x18b81e3,0x28384d4,0x23f,0x673,0x2c7803a,0x137226d425100de,0x35e829b,0x144212441628163,0x3d60503,0x23ac1ff0159,0x0,0x249033d81c1,0x11ce1fa03a8008c,0x210441b058b,0x20102a9817e,0x10f80c4,0x3978330,0x235,0x1d682fb8012,0x54d009f,0x4e,0x5590879,0x81e,0x23a442787dd,0x12902198380,0x252,0x12aa23782cb849b,0xc0c16f0089,0x0,0x20402d6828e,0xa8b,0xefc0e50187,0x20682bb]

private def p13 : Array ℕ := #[0x8d1,0x28f822b,0x0,0x13d6198425181c6,0x24481d4,0x221036501ec,0x569,0x157c27fc296018b,0xa42,0x16e022b8363,0xa,0x28dc45a8568078c0afc0270003,0x23a8011,0x2938467,0x266,0x1f4404b8027,0x1fe42a80505,0x11780de019300a8,0x0,0x18c03030403,0x8b5,0x7b005c,0x2a9c2328238,0x2a203348115,0xe000bf80a200eb,0x9d7,0x54c88420d4016641238103,0x0,0x741,0x0,0x1b1,0xab310541fb02bf039d,0xa05,0xd90045,0x36e824b,0x253,0x3b10336,0x1d7c2890269,0x2a28207,0x647,0x26a80dd80e4,0x116021cc2908378,0x163012200e3,0x18940bd0005,0x29342d7014a,0x55987660c5a14dc0a18050,0x677,0xa36118a1a3419a8169,0x7cf,0x2a601c88253,0xe6214b421403c3,0x251423f8065,0x543,0x8a909c20be815a0238,0x49082e2,0x12801c20339,0x253,0x3b4800d,0x16f817e,0x22202ef8424,0x10ec204419500ed,0x6,0x279818e,0x29643a90028]

private def p14 : Array ℕ := #[0x144214b427b81e0,0xa0b0d3a0fd0185024e,0x67e0ba00fe8107,0x2a7c12480a0,0x4d7064b0ba8144823b832d,0x104,0x24bc3bd06450c2614701b50056,0xdb818c,0x158814e,0x2a9c2f684f8,0x45c80cf,0x3e003c7,0xcb60b000f18083,0x1e782340247,0x2a2848380d2,0x29483e8867d,0x36705e4,0x1528239c2e100b2,0x29004d3,0x49288860ea219f024d8104,0x40985e2,0x3fb06440a9a0cc011a0087,0x1f143bd8486,0x14961d6821400c5,0x4e302bd,0x25f03a9,0x3a6,0x1eb,0x14840b30067,0x7c7,0x255c36b023a,0x4fc04e4,0x218,0x141c1fe83578551,0x4ab02ac,0x43c01bb,0x209c2870361,0x0,0x328,0x165c177005c,0x9a60f3018bc22b035d,0x0,0x26281d4,0x26503420440,0x7cd,0x5338114,0x103c18502eb,0x9a00f8,0x26244158497,0x10f0150,0x754,0x484000f,0x99f,0x4cc0833,0x138a18282e40258,0x48a,0x44e839e,0x5160673,0x9fe,0x154e29683ff02cc,0x209c3ee003d,0x6e90c5e171418e009c,0x81c08140cf00fe,0x3b88247]

private def p15 : Array ℕ := #[0x10e013e02330050,0x994,0x281c44082e9,0xa13,0x695,0xe70134,0x8cf101a1d9025d81a7,0x541898c121019e01b301b3,0x2ad,0x1d8823e0084,0x271042b80f4,0x18b812c,0xc4417d823e00ed,0x1eb423c022b,0x4ee,0x26283dd8740,0xdda0cc816000a9,0x2cc03f0,0x1eb0348,0x0,0x39306640b3e11bc2070040,0xf2a120411a81d2,0x282048d,0x491810f,0xabc,0x26501ab020b,0x50587520cb4166020300f2,0x47e04d3,0x54387de0a0a0ce412e0167,0x24302d1,0x44a81ab,0x1c8007d,0x4a1093610e420803bd86ca0c7417f815a8227,0x358030c,0x28d03ac8317,0x0,0x57f,0x5188796,0x12a80a180ea0199,0x64f0af4068006f0019,0x29a44d106be,0xa2c12681a2c0e88064,0x39d,0xab80d1e184c29b036a,0x21d435e0209,0x8c60a86121406a0090,0x19a831204d3,0x14aa259c48a058f,0x2a8015,0x32b030f,0x61e,0x1af030d05a808920ec014d0078,0x25e443c84b3,0x4ae,0x0,0x274c35681ae,0x26404b2862f095608400d08119,0x545035e,0x19a83220326,0xd4e138c20e0138,0x103a1d7003c003f,0xa99,0x223,0x27d0455867306360c24177814f]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0))))

private def marked (d : ℕ) : Bool :=
  let x := d-41680962
  inBucket (x/1024+1) 10 (packed (x%1024))

private def upperSums : List ℕ := [73348995, 72336607, 70252798, 70369616, 68285807, 67273419, 72601460, 71589072, 69505263, 69622081, 67538272, 66525884, 68618948, 67606560, 65522751, 73579459, 65639569, 63555760, 62543372, 71002300, 67276029, 59336139, 57252330, 56239942, 54272951, 71153543, 70141155, 68057346, 68174164, 66090355, 65077967, 67171031, 66158643, 64074834, 72131542, 64191652, 62107843, 61095455, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 73350998, 65411108, 63327299, 71384007, 63444117, 61360308, 60347920, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 72897527, 71492709, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 72303447, 69096214, 68083826, 66000017, 66116835, 64033026, 63020638, 73053592, 65113702, 72041204, 64101314, 62017505, 73800484, 70074213, 62134323, 60050514, 59038126, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 72306057, 64366167, 71293669, 63353779, 61269970, 73052949, 69326678, 61386788, 59302979, 58290591, 73417892, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 73723195, 70840198, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 72941949, 70858140, 62918250, 73572023, 69845752, 61905862, 59822053, 71605032, 67878761, 59938871, 57855062, 56842674, 73374793, 71969975, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 72275278, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 71527743, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 73731147, 71647338, 68440105, 67427717, 65343908, 73400616, 65460726, 63376917, 62364529, 72397483, 64457593, 71385095, 63445205, 61361396, 73144375, 69418104, 61478214, 59394405, 58382017, 73509318, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 73733757, 71649948, 63710058, 70637560, 62697670, 60613861, 72396840, 68670569, 60730679, 58646870, 57634482, 72761783, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 73067086, 70184089, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 72285840, 70202031, 62262141, 72915914, 69189643, 61249753, 59165944, 70948923, 67222652, 59282762, 57198953, 56186565, 72718684, 71313866, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 71619169, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 70871634, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 70228511, 71870973, 68144702, 60204812, 70858585, 67132314, 59192424, 57108615, 68891594, 65165323, 57225433, 55141624, 54129236, 73544352, 70661355, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 73326427, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 71878510, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 72861186, 71848798, 69764989, 66557756, 73485258, 65545368, 63461559, 71518267, 63578377, 61494568, 60482180, 72598943, 70515134, 62575244, 73229017, 69502746, 61562856, 59479047, 71262026, 67535755, 59595865, 57512056, 56499668, 73031787, 71626969, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 71851408, 73493870, 69767599, 61827709, 72481482, 68755211, 60815321, 58731512, 70514491, 66788220, 58848330, 56764521, 55752133, 72284252, 70879434, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 71184737, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 70403491, 72045953, 68319682, 60379792, 71033565, 67307294, 59367404, 57283595, 69066574, 65340303, 57400413, 55316604, 54304216, 73719332, 70836335, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 73501407, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 72072433, 68346162, 69988624, 66262353, 58322463, 68976236, 65249965, 57310075, 55226266, 73677618, 67009245, 63282974, 55343084, 53259275, 52246887, 71662003, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 72191613, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 71444078, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 71416324, 67690053, 69332515, 65606244, 57666354, 68320127, 64593856, 56653966, 54570157, 73021509, 66353136, 62626865, 54686975, 52603166, 51590778, 71005894, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 71535504, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 70787969, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 73661117, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 73070343, 71103352, 70090964, 68007155, 72739812, 64799922, 71727424, 63787534, 61703725, 73486704, 69760433, 61820543, 59736734, 58724346, 70841109, 72483571, 68757300, 60817410, 71471183, 67744912, 59805022, 57721213, 69504192, 65777921, 57838031, 55754222, 54741834, 71273953, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 73819845, 70093574, 71736036, 68009765, 60069875, 70723648, 66997377, 59057487, 56973678, 68756657, 65030386, 57090496, 55006687, 53994299, 73409415, 70526418, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 72371928, 68645657, 70288119, 66561848, 58621958, 69275731, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 71961498, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 72491108, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 71743573, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 70314599, 66588328, 68230790, 64504519, 56564629, 73886775, 67218402, 63492131, 55552241, 53468432, 73324602, 71919784, 65251411, 61525140, 53585250, 51501441, 50489053, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 70433779, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 69658490, 65932219, 67574681, 63848410, 55908520, 73230666, 66562293, 62836022, 54896132, 52812323, 72668493, 71263675, 64595302, 60869031, 52929141, 50845332, 49832944, 73760182, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 71903283, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 67776141, 64049870, 73765523, 72360705, 65692332, 61966061, 54026171, 72753135, 71348317, 64679944, 60953673, 53013783, 50929974, 73669141, 70786144, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 71877833, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 73526180, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 72078263, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 73912599 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<41680962 ∨ 44498634≤q-156659319-u) || marked (q-156659319-u))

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
private theorem micro0 : WindowCheck.clear marked 41680962 42099484 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 42099484 42491576 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 42491576 42869526 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 42869526 43224817 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 43224817 43547253 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 43547253 43824523 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 43824523 44163781 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 44163781 44498634 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 41680962≤d) (ub : d<44498634) : marked d=false := by
  by_cases cut0 : d<42099484
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 41680962 42099484 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 41680962≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<42099484)) micro0
  by_cases cut1 : d<42491576
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 42099484 42491576 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 42099484≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<42491576)) micro1
  by_cases cut2 : d<42869526
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 42491576 42869526 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 42491576≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<42869526)) micro2
  by_cases cut3 : d<43224817
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 42869526 43224817 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 42869526≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<43224817)) micro3
  by_cases cut4 : d<43547253
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 43224817 43547253 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 43224817≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<43547253)) micro4
  by_cases cut5 : d<43824523
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 43547253 43824523 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 43547253≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<43824523)) micro5
  by_cases cut6 : d<44163781
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 43824523 44163781 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 43824523≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<44163781)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 44163781 44498634 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 44163781≤d)) (by simpa only [Nat.zero_add] using (ub : d<44498634)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (41680962 ≤ d ∧ d < 44498634) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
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
  change (decide (q<156659319+u ∨ q-156659319-u<41680962 ∨ 44498634≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 41680962≤d := range.1
  have high : d<44498634 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<41680962 ∨ 44498634≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := RankAbsence.answer
