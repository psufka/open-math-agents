import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private abbrev cap : ℕ := 79814278
private abbrev rank : ℕ := 5
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([234805524,234829291,234840368,234840706,234843305,234858594,234873235,234923069,234958684,234959616,234959674,234959903,234967364,234983865,234997143,235001694,235007738,235021591,235105870,235134723,235173853,235203335,235220374,235220981,235228525,235248051,235312186,235315534,235388103,235396387,235409439,235410595,235417238,235428517,235434803,235455342,235455680,235455875,235459180,235462676,235467106,235475195,235479366,235484345,235504264,235513023,235515311,235533085,235561214,235573658,235598827,235617624,235638919,235677745,235803299,235839558,235840376,235843014,235872087,235888917,235896901,235924294,235926878,235938653,235955309,235983874,236043491,236045143,236062198,236075900,236082004,236096879,236100636,236112144,236124179,236124560,236127966,236144644,236160955,236161006,236172719,236181809,236208082,236211434,236228183,236360402,236385375,236425091,236464568,236473597] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 55571673

private def p0 : Array ℕ := #[0x224e2d9059d0447,0x15292454195c3170217,0x18780eb0035,0x15b0249a1a5c1ff82ad,0x25e831005c406e005e0067,0x2a8c4118309,0xa59,0x375834784f0,0x26301dbc30f82ed,0x16181dc419781e6,0x48401b38318,0x12de,0x36182e30258,0x0,0x150,0x46243d4859b,0x1ce41c7025c,0x2f483c50097,0x1255,0x1188186c29a02e8,0x487c82b9014,0x0,0x9c50aa4,0x2574347035a813c,0x15f,0x939091b,0x34184560547,0x464,0x2ba,0x25e4300438206fd,0x298e4a0842d07d2,0xa450810,0x2b2650687da02a7,0x2798093,0x2b68388044e0407,0x9408390,0x10b8137812f,0x11fe,0x25a038ec5a00152,0x1c4c28402ef,0x3a044f0043b,0x39805f50afb,0x4ac41668210,0x153626604370846,0x483832a83d2,0x54a4707007c,0x498862d0328,0x42d86e5,0xa700f5,0x4dd88c8,0x17c625f845881a2,0x176a243833182fe,0x97d,0x0,0x521c29784bb,0xa1a8f94,0x0,0x32f,0x1e9837e867e81bf,0x24e030241ba81be,0x327824d00de,0xa0e92c4,0x0,0x702]

private def p1 : Array ℕ := #[0xe7c188c14d026501f7,0xe650f2e1d581ae8187,0x182e22c828c02b4,0x4fe8645,0x180a1d3c2fe80d8,0x1bc62b8c206012c,0x22661bb405e0066,0x14fc,0x12b0103,0xa44826a,0x1dc833f83ce,0x12520ebe19a023103ac,0x51fc69c0808,0xefd,0x807,0x10c81730192,0x1a9627504888370,0xacc,0xa658fb1,0xd03176221b8263013a,0x284242cc4e006e0,0x670,0x0,0x18fc153028c83b3,0x3c5c59084b9,0x12a818661e8031381c1,0x183827c02868114,0x36f027c02cf,0xada135018f62fa83da0129,0x4b680d7,0x75c889a,0x1f101aa027302cf,0x61d807c,0x949100f,0x118b,0x8b384be,0xb2914661cc83018243,0x212a2a1c35b05bf,0x281a48c85668967,0x14cb24b213841f480a7,0x0,0x3c586c8,0x441834d,0x122f1ad01d2c2d58199,0x0,0x51b43e8019e,0x54d05ff,0x4d8c0b780de,0x21c22a4051a82d0,0x0,0x11c920d636305e50274,0x7f386c5,0x5b98786,0x51bc799067f,0x4aec32d805c,0x1d,0x69f816d,0x5d48901,0x74d,0x4c642fb0389,0x3a901ad,0x27a643505d987ea,0x56c84a5853d,0x21ee3fa44420255]

private def p2 : Array ℕ := #[0x287,0x268048386618ba2,0x34b0256,0x288647406400a910e2017542c68104,0x14e6,0x5f0034,0x0,0x1db0383,0x0,0x123f,0x5ba0370,0x0,0x36786658265,0x18b8160017f,0x1ba026c83268006,0x53d0412,0x46385c8,0x92c8689,0xa529234208a2d0435c05eb,0x8b20504,0x1bf8096,0x0,0x159825a849b87670a1a13a026a8174,0x3fb41f08097,0x9508eb9,0x119c,0x44b040684e1,0x127f,0x15cc21203998344,0x9c20068,0x40b8313821e,0x2a784a6083a,0x3ad813a,0xa4110a8,0x7640420,0x75,0x2560300012a0113,0x2a084e70337,0x15ac26dc32c02a8,0x51b45dc0a66,0x21d44188570,0xdc1,0x635,0x37f047c0278,0x45c0348036e,0x4ec85740620,0x2b441e10387,0x6ee,0x4c1,0xa3e02f2,0xe9e1c44314832a,0x4f305c4,0x103612ec16701a6815e,0x15af2a1642282750463,0x9df061e,0x3f286f28b03,0x0,0x0,0xeb7,0x1111,0x505078583dd,0x56a0a6d057d,0x738,0x6838c1d111a18c024c8051]

private def p3 : Array ℕ := #[0x4a6048708a6,0x0,0x5bc0a7a,0x0,0xada,0xa070c6d,0x0,0x28d01b5,0x28a023583ba,0x51ac1a700ff,0x45cc4dc80a9,0xa5f9430218c36105a0861f,0x9408bf4,0xda0,0x1c822f9030283f2,0x1c10075,0x54e01fa,0x8170232,0x4b5,0x74f0739,0xa380dc1,0x8a9064e,0x55c449002fe,0xbe4,0x142323f42ce452d09020c0c12d01f38161,0x3db432e82c3,0x51186b1868f,0x296041881ad,0x0,0x75c8131,0x1f9e14d822982ef,0x28f829f,0x6298294,0x4a0879f8a69,0x3828105,0x13750ee00b1c125019d,0x0,0xed4,0x56d,0x8070a3213360ef01dc82b5,0x3230526,0x1317,0x1bca379040f8392,0x6ee,0x146d,0x4518257,0xa598c36,0x157e28f4484036b8186,0x14f3140819ac1d681d7,0xe101bb8204435c82dd,0x34903ff026d,0x25f0150,0x53ac85b0433,0x51ec78107ee,0x7f306e7,0x23862e5c56d0693,0x1368,0x4a30476,0x0,0x489,0x13f7,0x11ea21702c883210592,0x9390c8b,0x3ee065887ad]

private def p4 : Array ℕ := #[0x13c4272037446e287e9,0xb74142812a,0x29c84b70704,0x2e002d18564,0x14b611d818f41680187,0x6ca,0x0,0x0,0xeeb,0x1eec1cf8017,0x298031e835b83a8,0x64d0697,0x5a30275,0x14b525ec47208818450,0x4898400,0xd9d,0x22442d602d0,0x10ec125e1a843180108,0x10f,0x653,0x6b18c7e,0x11c,0x5168195,0x77401dc,0xd6f,0x2a4448b843b034f,0x5ee0806,0x20a425d826d,0x122a,0x4da016e,0x265a35c85d50481,0x884,0x297e456835e05f7,0x0,0x67b026d,0x1317,0xabb06d0,0x3f8,0xa4e0032,0x1b0012b81b7,0x80d0e2a,0xdba,0x0,0xafd,0x419,0x138f264c28d437c0512,0x688,0x1110,0x528437f81fb,0x15ab28b220841ac0266,0x24d04528316830e,0x2a9230c04d987360c9c16f40ab80e5,0x0,0x8590604,0x1ac22e003b5808a,0x14db,0x53109040db5,0x49c8473,0x10b1,0x105b10a014381388024,0x4a388a106e8,0x454,0x64d0abf,0x0]

private def p5 : Array ℕ := #[0x35bc486051f,0x15b423582f8457388e8,0x47905b88359,0x0,0x153e253445a0201,0x262a1d7031f056e,0x5ec8161,0x4da47b8047b,0x112b,0x27323e146dd0255,0x28984e785d8,0x4dc02a9,0x22562ea45b009e7,0x0,0x0,0x2b4c31b0226,0x74e003b,0xb04,0x2a24506c8938b40,0x216e39a03a20263,0x63d0295,0x38a83b0,0xa920067,0x12680fb,0x501c9b70c4c,0x2d6,0x34f8464,0x1f362ce033f061f,0x160818b02bb80de,0x44b0138017d,0x1fa8166,0xab6009d,0x0,0x1189,0x0,0x6290849,0x5850746,0x3f24487861b,0x563440086af,0x171025f0256,0x5148445031d,0x314c56d86ae,0x61904cd,0x39305958140,0x18481d58398829e,0x32e838d000b,0x2bf,0x85906e80dbc0dc016f02b2,0x3d806c28620,0x36b020a8398,0x128f,0x1580,0x9090435,0x568c24d832e,0x0,0x1efc31384c0,0xbd,0x112c21822a043e804e3,0x0,0x14a9,0x49b814481c6,0x12271d722ce81c0806c,0xb8a10cc19981e90340,0x1514]

private def p6 : Array ℕ := #[0x9b001ae,0x8ea,0x14180c9001c,0x4da44f489d60b1c14cc22a0284,0x53b847102a0,0x1b2019c020e,0x6b98a74,0x3830671,0x8c70a97,0x11a0,0x31004a0,0x41e871f,0xa368620,0x15b71f2c25f02a80328,0x90c,0xa1983fb,0x15d81740277,0x42c030a007e,0x15ce20e01c1029a,0x44106c90588,0x3500518,0x54b0194,0x28982a18373,0xaaa1491,0x1169,0x0,0x0,0x7388494,0x2a942e605820694,0x672,0x24681d6,0xc1218062ca844e082b,0x5080245012c,0x427065f,0x4d1895f8b3c,0x51e856600a4,0xab794cb,0x37481eb81b6,0x15b617fe0c1c1430002,0x69b0d1d,0x5c082bf,0x3a18468,0x284a29200c8004d,0x0,0x7eb033f,0x2cf,0x0,0x7280346,0x0,0x0,0xa3906700b381550106,0x914,0x14361ad8312824b,0x46cc4f708bb,0x0,0x7828994,0xa3d8580,0x0,0x0,0x2b1423cc197806e,0x11061cfc2bb0481,0xb08,0x2b7047d03f6,0x5ee89b6]

private def p7 : Array ℕ := #[0xdf3,0x7f682cd,0x5a781ec,0x7ff,0x0,0x2486319058389b5,0x14b91e901f1027200c2,0x59a0474,0x1009,0x16,0x944126d11c60fe415e816d,0x29a04abc51b87f0,0x43ec5100311,0x1090,0x7b501ad,0x1561274e3d843c2053e,0x241e1d2c34f067d,0xcdc,0x17981c58287,0x1365,0x90c014f,0x33b0043,0x0,0x27d6227844982a5,0xf2e1dac39b8158,0x12cf,0xda4,0x2e04266032b,0xa998687,0x2db03b08509,0x545457905d3,0x9388cff,0x4a406e8089e,0x5cd093f,0x9e38455,0x5600703,0x53bc8710a1a,0x13e7,0xa2692e01c8e25dc42c86ed,0x1288,0x4b9417a8022,0x866,0x2d0c54988df,0x118a17181ce81c8,0x15b,0x2f4818d,0x227243842ab032f,0x9c20a27,0x30005c,0xded16c21a202d78172,0x312,0x156422883f384ef86e0,0x91b00e2,0x381827f,0x4ba828c026e,0x22a42eb04a4,0xe1a,0x21a2411c6b1828c,0x25443be0499,0x0,0x4ba,0x238c3e88037,0xba2,0x610]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0)))

private def marked (d : ℕ) : Bool :=
  let x := d-39159179
  inBucket (x/512+1) 9 (packed (x%512))

private def upperSums : List ℕ := [64232498, 62265507, 63187557, 62175169, 60208178, 63823449, 61739640, 60727252, 58760261, 63075914, 60992105, 59979717, 58012726, 59093402, 57009593, 55997205, 54030214, 47726784, 64615257, 62531448, 61519060, 59552069, 63167340, 61083531, 60071143, 58104152, 62419805, 60335996, 59323608, 57356617, 58437293, 56353484, 55341096, 53374105, 47070675, 64317244, 61110011, 59026202, 58013814, 56046823, 64582097, 63569709, 60362476, 58278667, 57266279, 55299288, 64319854, 56379964, 54296155, 53283767, 51316776, 45013346, 63134180, 62121792, 58914559, 56830750, 55818362, 53851371, 62871937, 54932047, 52848238, 51835850, 49868859, 43565429, 62124402, 54184512, 52100703, 51088315, 49121324, 42817894, 38835382, 62732908, 60649099, 59636711, 57669720, 64492224, 61284991, 59201182, 58188794, 56221803, 64757077, 63744689, 60537456, 58453647, 57441259, 55474268, 64494834, 56554944, 54471135, 53458747, 51491756, 45188326, 63447283, 62434895, 59227662, 57143853, 56131465, 54164474, 64666739, 64783557, 62699748, 61687360, 58480127, 56396318, 55383930, 53416939, 62437505, 54497615, 52413806, 51401418, 49434427, 43130997, 63218822, 63335640, 61251831, 60239443, 64972100, 57032210, 54948401, 53936013, 51969022, 64715859, 60989588, 53049698, 50965889, 49953501, 47986510, 41683080, 63968324, 60242053, 52302163, 50218354, 49205966, 47238975, 40935545, 36953033, 64758165, 64874983, 62791174, 61778786, 58571553, 56487744, 55475356, 53508365, 64010630, 64127448, 62043639, 61031251, 57824018, 55740209, 54727821, 52760830, 61781396, 53841506, 51757697, 50745309, 48778318, 42474888, 64646522, 62562713, 62679531, 60595722, 59583334, 64315991, 56376101, 54292292, 53279904, 51312913, 64059750, 60333479, 52393589, 50309780, 49297392, 47330401, 41026971, 63312215, 59585944, 51646054, 49562245, 48549857, 46582866, 40279436, 36296924, 63601581, 62589193, 60505384, 60622202, 58538393, 57526005, 62258662, 54318772, 52234963, 51222575, 49255584, 62002421, 58276150, 50336260, 48252451, 47240063, 45273072, 38969642, 61254886, 57528615, 49588725, 47504916, 46492528, 44525537, 38222107, 34239595, 59806969, 56080698, 48140808, 46056999, 45044611, 43077620, 36774190, 32791678, 32044143, 64182307, 60975074, 58891265, 57878877, 55911886, 63746778, 62734390, 59527157, 57443348, 56430960, 54463969, 64966234, 62999243, 61986855, 58779622, 56695813, 55683425, 53716434, 62737000, 54797110, 52713301, 51700913, 49733922, 43430492, 64659573, 63656440, 63773258, 61689449, 60677061, 57469828, 55386019, 54373631, 52406640, 64992714, 62908905, 63025723, 60941914, 59929526, 64662183, 56722293, 54638484, 53626096, 51659105, 64405942, 60679671, 52739781, 50655972, 49643584, 47676593, 41373163, 64557185, 63544797, 61460988, 61577806, 59493997, 58481609, 63214266, 55274376, 53190567, 52178179, 50211188, 62958025, 59231754, 51291864, 49208055, 48195667, 46228676, 39925246, 62210490, 58484219, 50544329, 48460520, 47448132, 45481141, 39177711, 35195199, 65015852, 64003464, 63000331, 63117149, 61033340, 60020952, 64753609, 56813719, 54729910, 53717522, 51750531, 64336605, 62252796, 62369614, 60285805, 59273417, 64006074, 56066184, 53982375, 52969987, 51002996, 63749833, 60023562, 52083672, 49999863, 48987475, 47020484, 40717054, 63901076, 62888688, 60804879, 60921697, 58837888, 57825500, 62558157, 54618267, 52534458, 51522070, 49555079, 62301916, 58575645, 50635755, 48551946, 47539558, 45572567, 39269137, 61554381, 57828110, 49888220, 47804411, 46792023, 44825032, 38521602, 34539090, 61843747, 60831359, 58747550, 58864368, 56780559, 55768171, 64227099, 60500828, 52560938, 50477129, 49464741, 47497750, 60244587, 56518316, 48578426, 46494617, 45482229, 43515238, 37211808, 59497052, 55770781, 47830891, 45747082, 44734694, 42767703, 36464273, 32481761, 64717508, 58049135, 54322864, 46382974, 44299165, 43286777, 41319786, 35016356, 31033844, 30286309, 63133503, 62121115, 64214179, 63201791, 61117982, 61234800, 59150991, 58138603, 62871260, 54931370, 52847561, 51835173, 49868182, 63466644, 62454256, 60370447, 60487265, 58403456, 57391068, 62123725, 54183835, 52100026, 51087638, 49120647, 61867484, 58141213, 50201323, 48117514, 47105126, 45138135, 38834705, 62018727, 61006339, 58922530, 59039348, 56955539, 55943151, 64402079, 60675808, 52735918, 50652109, 49639721, 47672730, 60419567, 56693296, 48753406, 46669597, 45657209, 43690218, 37386788, 59672032, 55945761, 48005871, 45922062, 44909674, 42942683, 36639253, 32656741, 59961398, 58949010, 56865201, 64921909, 56982019, 54898210, 53885822, 62344750, 58618479, 50678589, 48594780, 47582392, 45615401, 65030611, 58362238, 54635967, 46696077, 44612268, 43599880, 41632889, 35329459, 64283076, 57614703, 53888432, 45948542, 43864733, 42852345, 40885354, 34581924, 30599412, 64239977, 62835159, 56166786, 52440515, 44500625, 42416816, 41404428, 39437437, 33134007, 29151495, 28403960, 59305289, 58292901, 56209092, 64265800, 56325910, 54242101, 53229713, 61688641, 57962370, 50022480, 47938671, 46926283, 44959292, 64374502, 57706129, 53979858, 46039968, 43956159, 42943771, 40976780, 34673350, 65031785, 63626967, 56958594, 53232323, 45292433, 43208624, 42196236, 40229245, 33925815, 29943303, 63583868, 62179050, 55510677, 51784406, 43844516, 41760707, 40748319, 38781328, 32477898, 28495386, 27747851, 64409536, 61526539, 60121721, 53453348, 49727077, 41787187, 39703378, 38690990, 36723999, 30420569, 26438057, 25690522, 24242605]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 65052034 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<39159179 ∨ 42011002≤q-156659319-u) || marked (q-156659319-u))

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
    change d≤55571673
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<65052034; change q≤156659319+79814278 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := RankAbsence.answer
