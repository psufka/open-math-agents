import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private abbrev cap : ℕ := 79814278
private abbrev rank : ℕ := 4
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([234805524,234829291,234840368,234840706,234843305,234858594,234873235,234923069,234958684,234959616,234959674,234959903,234967364,234983865,234997143,235001694,235007738,235021591,235105870,235134723,235173853,235203335,235220374,235220981,235228525,235248051,235312186,235315534,235388103,235396387,235409439,235410595,235417238,235428517,235434803,235455342,235455680,235455875,235459180,235462676,235467106,235475195,235479366,235484345,235504264,235513023,235515311,235533085,235561214,235573658,235598827,235617624,235638919,235677745,235803299,235839558,235840376,235843014,235872087,235888917,235896901,235924294,235926878,235938653,235955309,235983874,236043491,236045143,236062198,236075900,236082004,236096879,236100636,236112144,236124179,236124560,236127966,236144644,236160955,236161006,236172719,236181809,236208082,236211434,236228183,236360402,236385375,236425091,236464568,236473597] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 63564229

private def p0 : Array ℕ := #[0xae891a7,0xa78838c,0x6f90aa1,0x2bbe4a285eb89ca,0xb49,0x3f102de8359,0x59148800b02,0x84a87c3,0x13e924c62d2048d0909,0x2c4a3a0860986b2,0x0,0x0,0x38f8311825a,0x5af03bb,0x86b9048,0x5a54ad8899c,0x2b6a3bd040c0147,0x0,0x5a8c9220c9b,0xf551d7e2f383d206d0,0x29fe48d47608aee,0x5c44ab5141f1d402d4c1f78140,0x887,0xa56813f,0x177b24340eb41bd80b0,0x0,0x86b84c2,0x8c589e6,0x308823f8210,0x61008ed,0x6054b3a90a4,0x8a6843b,0x5e1,0x645,0x4c3091c0c92,0xbe90bb2,0x7ab8e0c,0x152e,0x17422cd252786538a54,0x85e0afc,0x167e16ce287046a049d,0x91b919b,0x6a80aaa,0x35e040b86ae,0x17882e405688a2a8b62,0x15742a0445a07fe0756,0x97a0788,0x0,0x10e817a,0x221039c03508527,0xa98091b,0x0,0x0,0xb968835,0x59908ae0dcf,0x16cf2b084f9880287d1,0x0,0x8050d3f1536254c1520051,0x90b06b9,0x2fc8394470d8c26,0x578ca9e92be23403a7c5660448,0x390859b8128,0x180c2cec53f457b0a61,0x5a346c28d1d173e29480af8108]

private def p1 : Array ℕ := #[0x2806423c5b88765,0x2be849c07210d5f,0x56c44ce02f9,0x0,0x402c33e046d,0x1220,0x14aa,0xb081422,0xb019117,0xbc2142d244246186a88759,0x50bc76f881a,0x2f7458d0b0091cc,0x0,0x5ce89fd0813,0xba897071bc2113820c0223,0xb6c8be01674237845d80c9,0x711843f,0xb3a8e611c1213840f3005e,0x39106450075,0x433c7ea868c,0x35c,0x543098f8b05,0x4bf488786e8,0x476c7808608,0x2ae239444ae081d,0xa798f0b,0x5bf0a1f,0xc228714,0x0,0x52407db04dc,0x17482c3e36dc6188bfe,0x30f04a987d38b03,0x50f08248d60,0xd4e,0x560,0x420,0x2ba053c8a0492b11aa02f2446e845e,0x9e09316261636b45560441,0x48d83a206cc,0x16352a423c54660890c,0x2c24081006e,0x1587231440403860575,0x3ec04fe,0x44e,0x181f,0xb71912e,0xd6e,0xa800e24,0x2a7c531445802a2,0x10c818382e342710007,0x30a84e4473a8d93,0x15b6299a28e4323035d,0x1614293e3ea46ec8040,0x12ac,0x15e5,0x2f3450301c6,0x4af893a124e1f1613ac1d500a9,0x8330716,0x512,0x9600d5f,0x3068274,0x0,0x7960cd0,0x1589]

private def p2 : Array ℕ := #[0x6700c51,0x0,0x2eb42c6057e8421,0xab18de9,0x362818a,0x58087288d7d13da26381c8023c,0x6a60aca,0xaa690531e24304454e03d6,0x1d6637d04548710,0x0,0x9c20e23,0x45d41a580f8,0xa870bc5,0xd94,0x3c8c45e835c,0x4b347cd0e43,0x0,0xb4014651e62229c29482cd,0x0,0x15fc196024e,0x16c629ec3c5477c0e41,0xa160115,0x161129de3cf869d8b60,0x93c116a,0xa70037a,0x5da48d48594,0x4e9490a10c9169419402ff84b4,0x75084b0,0x0,0x1e06356c4c08420,0x9c8905e,0x70181f3,0x42445b00391,0x9410520,0x23282cb8440,0x54745ea0105,0x27a431f40d000a9,0x0,0xaa4,0x21f0040,0x182d28f849b45148867,0x12d8231a35406070338,0x80c0875,0x5adc9f6114815441f5c2998339,0xe1f1acc2dfc4fb0151,0x53f8a710e5c,0x8bc8ec7,0xa778274,0x8440358,0xbd6924c1f50263832d8637,0x5cecaf0959f243c32603048400,0xd08,0x9070fbb,0x0,0x2c6828281d1,0x5644aa000f2,0xea0,0x0,0x5deca581251241841c842504b4,0xaaf0e2a,0x15c2,0x48f45ff0b96,0x56cc39c809f,0x41c]

private def p3 : Array ℕ := #[0x144b262045287410afb,0x971128d1bc41dd833c04c4,0xaec,0x296c4d905c708a1,0x5ab8a788aae,0x5e108c08d3817bc2a9414a8234,0x305,0x0,0xbde023b,0x2b5c453880e076d,0xe8f,0x0,0x43307e404b7,0x50c47ef866f,0xb5b,0x51dc5df86b1,0x146426a23c0c427883a,0x59485d801b5,0x55e8629095d,0x5858ada8b89,0x60681e4,0x0,0x29a4469018b,0xacc945a22b2368c57700ab,0x2ce44b546f88d81,0xae511e4,0x0,0x2d7a46406dc81a4,0x475c5d58619,0x46d82460188,0x1219,0x611ca9413c8,0x401455205dc,0x14c5,0x1876,0xaa88e5e1b5c334450a8457,0x152229be5100627890d,0xae8824f,0x5478a43121d1d86304c5d907a3,0x75a820a,0x0,0xae08066,0x178129c239f45cc0ac214ae1d581d00091,0x303431bc46903ee,0x30224a487fa0f71,0x0,0x1b1c32e835900a5,0x1144,0x15d9,0x9ec8816,0x1f7e39106ad82c5,0x5edcaf31504,0x238a404866f8ac2,0x55289858e73,0x22d82ce,0x20762b7051e8426,0xbce,0x18b82c6c541881a,0x55806de84b2,0x0,0x0,0x243435f816a8195,0xa570e17,0x5a742b704df]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0))

private def marked (d : ℕ) : Bool :=
  let x := d-46585237
  inBucket (x/256+1) 9 (packed (x%256))

private def upperSums : List ℕ := [68285807, 67273419, 69505263, 69622081, 67538272, 66525884, 68618948, 67606560, 65522751, 65639569, 63555760, 62543372, 67276029, 59336139, 57252330, 56239942, 54272951, 68057346, 68174164, 66090355, 65077967, 67171031, 66158643, 64074834, 64191652, 62107843, 61095455, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 65411108, 63327299, 63444117, 61360308, 60347920, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 69096214, 68083826, 66000017, 66116835, 64033026, 63020638, 65113702, 64101314, 62017505, 70074213, 62134323, 60050514, 59038126, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 64366167, 63353779, 61269970, 69326678, 61386788, 59302979, 58290591, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 62918250, 69845752, 61905862, 59822053, 67878761, 59938871, 57855062, 56842674, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 68440105, 67427717, 65343908, 65460726, 63376917, 62364529, 64457593, 63445205, 61361396, 69418104, 61478214, 59394405, 58382017, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 63710058, 62697670, 60613861, 68670569, 60730679, 58646870, 57634482, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 62262141, 69189643, 61249753, 59165944, 67222652, 59282762, 57198953, 56186565, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 68144702, 60204812, 67132314, 59192424, 57108615, 68891594, 65165323, 57225433, 55141624, 54129236, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 69764989, 66557756, 65545368, 63461559, 63578377, 61494568, 60482180, 62575244, 69502746, 61562856, 59479047, 67535755, 59595865, 57512056, 56499668, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 69767599, 61827709, 68755211, 60815321, 58731512, 66788220, 58848330, 56764521, 55752133, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 68319682, 60379792, 67307294, 59367404, 57283595, 69066574, 65340303, 57400413, 55316604, 54304216, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 68346162, 69988624, 66262353, 58322463, 68976236, 65249965, 57310075, 55226266, 67009245, 63282974, 55343084, 53259275, 52246887, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 67690053, 69332515, 65606244, 57666354, 68320127, 64593856, 56653966, 54570157, 66353136, 62626865, 54686975, 52603166, 51590778, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 70090964, 68007155, 64799922, 63787534, 61703725, 69760433, 61820543, 59736734, 58724346, 68757300, 60817410, 67744912, 59805022, 57721213, 69504192, 65777921, 57838031, 55754222, 54741834, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 70093574, 68009765, 60069875, 66997377, 59057487, 56973678, 68756657, 65030386, 57090496, 55006687, 53994299, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 68645657, 66561848, 58621958, 69275731, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 66588328, 68230790, 64504519, 56564629, 67218402, 63492131, 55552241, 53468432, 65251411, 61525140, 53585250, 51501441, 50489053, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 69658490, 65932219, 67574681, 63848410, 55908520, 66562293, 62836022, 54896132, 52812323, 64595302, 60869031, 52929141, 50845332, 49832944, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 67776141, 64049870, 65692332, 61966061, 54026171, 64679944, 60953673, 53013783, 50929974, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 70131482 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<46585237 ∨ 48189130≤q-156659319-u) || marked (q-156659319-u))

private def pts0 : List ℕ := [234805524, 234829291, 234840368]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [234840706, 234843305, 234858594]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [234873235, 234923069, 234958684]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [234959616, 234959674, 234959903]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [234967364, 234983865, 234997143]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [235001694, 235007738, 235021591]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [235105870, 235134723, 235173853]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [235203335, 235220374, 235220981]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [235228525, 235248051, 235312186]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [235315534, 235388103, 235396387]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [235409439, 235410595, 235417238]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [235428517, 235434803, 235455342]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [235455680, 235455875, 235459180]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private def pts13 : List ℕ := [235462676, 235467106, 235475195]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear13 : pts13.all clearQ=true := by decide +kernel

private def pts14 : List ℕ := [235479366, 235484345, 235504264]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear14 : pts14.all clearQ=true := by decide +kernel

private def pts15 : List ℕ := [235513023, 235515311, 235533085]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear15 : pts15.all clearQ=true := by decide +kernel

private def pts16 : List ℕ := [235561214, 235573658, 235598827]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear16 : pts16.all clearQ=true := by decide +kernel

private def pts17 : List ℕ := [235617624, 235638919, 235677745]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear17 : pts17.all clearQ=true := by decide +kernel

private def pts18 : List ℕ := [235803299, 235839558, 235840376]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear18 : pts18.all clearQ=true := by decide +kernel

private def pts19 : List ℕ := [235843014, 235872087, 235888917]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear19 : pts19.all clearQ=true := by decide +kernel

private def pts20 : List ℕ := [235896901, 235924294, 235926878]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear20 : pts20.all clearQ=true := by decide +kernel

private def pts21 : List ℕ := [235938653, 235955309, 235983874]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear21 : pts21.all clearQ=true := by decide +kernel

private def pts22 : List ℕ := [236043491, 236045143, 236062198]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear22 : pts22.all clearQ=true := by decide +kernel

private def pts23 : List ℕ := [236075900, 236082004, 236096879]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear23 : pts23.all clearQ=true := by decide +kernel

private def pts24 : List ℕ := [236100636, 236112144, 236124179]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear24 : pts24.all clearQ=true := by decide +kernel

private def pts25 : List ℕ := [236124560, 236127966, 236144644]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear25 : pts25.all clearQ=true := by decide +kernel

private def pts26 : List ℕ := [236160955, 236161006, 236172719]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear26 : pts26.all clearQ=true := by decide +kernel

private def pts27 : List ℕ := [236181809, 236208082, 236211434]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear27 : pts27.all clearQ=true := by decide +kernel

private def pts28 : List ℕ := [236228183, 236360402, 236385375]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear28 : pts28.all clearQ=true := by decide +kernel

private def pts29 : List ℕ := [236425091, 236464568, 236473597]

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
private theorem micro0 : WindowCheck.clear marked 46585237 46814047 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro1 : WindowCheck.clear marked 46814047 47037064 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro2 : WindowCheck.clear marked 47037064 47272752 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro3 : WindowCheck.clear marked 47272752 47476079 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro4 : WindowCheck.clear marked 47476079 47643750 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro5 : WindowCheck.clear marked 47643750 47849371 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro6 : WindowCheck.clear marked 47849371 48037845 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem micro7 : WindowCheck.clear marked 48037845 48189130 windowPlan rank 0=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem negativeWindow (d : ℕ) (dm : d ∈ sums (windowPlan.map Prod.fst) rank) (lb : 46585237≤d) (ub : d<48189130) : marked d=false := by
  by_cases cut0 : d<46814047
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 46585237 46814047 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (lb : 46585237≤d)) (by simpa only [Nat.zero_add] using (cut0 : d<46814047)) micro0
  by_cases cut1 : d<47037064
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 46814047 47037064 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut0 : 46814047≤d)) (by simpa only [Nat.zero_add] using (cut1 : d<47037064)) micro1
  by_cases cut2 : d<47272752
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 47037064 47272752 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut1 : 47037064≤d)) (by simpa only [Nat.zero_add] using (cut2 : d<47272752)) micro2
  by_cases cut3 : d<47476079
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 47272752 47476079 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut2 : 47272752≤d)) (by simpa only [Nat.zero_add] using (cut3 : d<47476079)) micro3
  by_cases cut4 : d<47643750
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 47476079 47643750 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut3 : 47476079≤d)) (by simpa only [Nat.zero_add] using (cut4 : d<47643750)) micro4
  by_cases cut5 : d<47849371
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 47643750 47849371 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut4 : 47643750≤d)) (by simpa only [Nat.zero_add] using (cut5 : d<47849371)) micro5
  by_cases cut6 : d<48037845
  · simpa only [Nat.zero_add] using WindowCheck.sound marked 47849371 48037845 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut5 : 47849371≤d)) (by simpa only [Nat.zero_add] using (cut6 : d<48037845)) micro6
  simpa only [Nat.zero_add] using WindowCheck.sound marked 48037845 48189130 windowPlan lowPlanOk highPlanOk rank (by decide) 0 d dm (by simpa only [Nat.zero_add] using (Nat.le_of_not_gt cut6 : 48037845≤d)) (by simpa only [Nat.zero_add] using (ub : d<48189130)) micro7
private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      let d := (l.map (fun i => v 50-v i)).sum; (46585237 ≤ d ∧ d < 48189130) ∧ q=156659319+d+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,range,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 9682797≤d := RankMinimum.floorD l hl
  have minU : 16250049≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤63564229
    change q≤156659319+79814278 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<70131482; change q≤156659319+79814278 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  change (decide (q<156659319+u ∨ q-156659319-u<46585237 ∨ 48189130≤q-156659319-u) || marked (q-156659319-u))=true at absent
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have ascending : d ∈ sums (windowPlan.map Prod.fst) rank := (WeightOrder.perm_mem (List.reverse_perm ([16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] : List ℕ)) rank d).mpr dm
  have present : marked d=false := negativeWindow d ascending range.1 (range.2)
  have low : 46585237≤d := range.1
  have high : d<48189130 := range.2
  have insideQ : ¬(q<156659319+u ∨ q-156659319-u<46585237 ∨ 48189130≤q-156659319-u) := by omega
  rw [decide_eq_false insideQ,equality,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := RankAbsence.answer
