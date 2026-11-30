import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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

private def p0 : Array ℕ := #[0x27e01fd,0xfc80e7,0x580,0x11f8233,0x1c00362829b,0x0,0x44307ce0c781310150,0x6010b9a16b408f8028,0x37182d0,0xcae11901168055,0xa5213bc2450396,0x7770da20f540f1819d,0x2310457,0xe600ee411380bf,0x13b00f9,0x347,0x27,0x34e844b0754040002d001c,0x3558105,0x456,0x37d,0x183c19a001b,0x1db83800520,0x0,0x387,0x2fb825c,0x156818502d0,0x16382768120,0x2970394,0x326051205100998069801c,0x16500950112,0x15e014e00bd,0x9d80f6,0x0,0x2d88164,0x2750148,0x1df02788188,0x15b825b03e8,0x49a,0x4f4,0x19ec11f0071,0xe1c10f409f0086,0x1bec141806a,0x18142bd02df,0x336861d,0x16f0297,0x22a,0xd1a164c0ea80c5,0x1b800f68037,0xc7416880da,0x5300a100ad41148131,0xe5617a812e81bc,0x0,0x0,0xd8,0x17d81ba,0xaac0f98152,0x1d7,0x1b9c25800e1,0xed40ee01cc80c4,0x1960225815e,0x0,0x7000684020001f001c,0x10081ad034a]

private def p1 : Array ℕ := #[0xc620cb81140057,0x34e81aa,0xc820f2816802bb,0x0,0x5a,0x24c8245,0x11a01938211,0x1a0c24b8315,0x3278221,0x3198069,0x68a,0xfe816582b9,0x21f,0x10181ed,0x94e096809580d6,0x395,0x309051f,0x0,0x1dc409f8087,0x6b,0xd100f100ef,0x37e,0x30204ec09340e441858007,0x1c8,0x1d6,0x0,0x1c0c05e0052,0x3b4838c,0x9e80dc00a780e6,0x1e38009,0xb080d58137,0x35f04e2,0x2d58516,0x3ad8470,0x17001ac81ae,0xd0a12b01a7825c,0x21f80e6,0x30384ae,0x0,0x8700d6c040807c,0xf,0x8a40eb8048,0x3b3,0x8,0x1d4833100d9,0x741,0x0,0x38c049b,0x17741910040,0x396861b,0x3fb,0x94c055006b,0x10f81490231,0xf58096,0x13201e101e9,0xc5a12501ba017c,0x692,0x0,0x37a8175,0x1aa,0x67d0a7809b0131004f,0xee212881a000f0,0x121816982c5,0x2478009]

private def p2 : Array ℕ := #[0x9ea11f8126810c,0x2cc,0x1d8,0x55f,0x13c41ac02b9,0x465,0x1804270815f,0x1c0816a,0x339829c,0x140007a,0x3f4,0x3cf,0x60f,0x2f98432,0x3998310,0x1dd0279,0x3e8024,0x10,0x1b301e20303,0x2ee0426,0x2e90009,0x3ce,0x28883d0,0x1ac,0x3bc,0x2b08431,0x3a600e1,0x0,0x3588169,0x22,0x2990388,0x17dc2ba80c0,0x2af8096,0x2d28470,0x0,0x0,0x1c0c189012f,0x64e0404050803f,0x3ad8319,0x0,0x17dc2cf02d3,0x93808680d4,0x1b6,0x61b,0x616,0x1a7c23801a4,0x6e2,0xa7010181eb,0x1c480f3012e,0x1378040,0x0,0xa700b800cb,0x0,0x561,0x6b3,0x1d90220004f,0x1f68241,0x358,0x607,0xcee17e01e100ca,0x550,0x3cb,0x1ac0001,0x353]

private def p3 : Array ℕ := #[0x1ad,0x310,0x0,0x647,0x84,0xc8,0x0,0x217,0x145,0x3ba040f,0x14bc251821e,0x35e812a,0x32583fd,0x0,0x33b0140,0x0,0x6ec,0x0,0xa440f2414081b3,0x4bf,0x2630003,0x3b2,0x1c200f2,0x2780308,0x2be0096,0x0,0x0,0xe8c15a81f400c0,0x0,0x4db,0x412,0x3868316,0x3658512,0x6820c2814d823480ab,0x3ba8104,0x16e8170,0x2a4051f,0x12f8252,0x1a341a282fe,0x1c6410181bb,0x0,0x1c5c2fe8156,0x1a3011681f1,0x34182e9,0x0,0xe641bf81cd,0xb2015ac2418125,0x0,0x175828f8218,0x12b4206014f,0x11280d08160,0x77e0d6a127c20a8408,0x8640efc15080ef,0x199c259027c,0x5c4,0x0,0xed8191c15300d7,0x18ac1e50082,0x22b0194,0x0,0x36f050606780ce810b81d6,0x23c,0x0,0x0]

private def p4 : Array ℕ := #[0x2bc80bc,0x2cd,0x11a81ad807e,0x25c,0x1120093,0x71e,0x152,0x667,0x1ef,0x1c80301,0x187c26203b3,0xe7412a42540384,0xce018cc29783a9,0x0,0xf78135,0x346,0x1590203,0x6b90bae150426401eb,0x77f,0x3bb8200,0x593,0xd38111,0x4d5,0x46b,0x350828f,0x273,0x30a85ba,0x3b30474,0x2b600cd,0x7da0f381ae00f0,0x13880f2818a,0x5c009900dc019b0044,0x553,0x6a5,0x83,0x7000d0e173c0c80098,0x69809fa0bc013f0123,0x642,0x2ec03ea,0x23c02d0,0x3a78268,0x34a,0x146,0xdb2105c1ea8048,0x2ad02e2,0x193c2df82f7,0x128c1cd01b1,0x333863f,0x10b,0x0,0xb020bf41448205,0x290,0x583,0xe140c2005a8094,0x0,0xf540168024,0x32804b7,0x127,0x2c201b5,0x4c2,0xe580d841100087,0x0,0x52c039c06100890076,0x92]

private def p5 : Array ℕ := #[0x27e,0x6ee090c07e006b80ca,0xf901be00fc,0x378039e,0x0,0x2be,0x0,0x0,0xf801170045,0x775,0x3ac8553,0x267038d,0x4fd,0x0,0x1ff,0x6f0,0x5f3,0x11ac13480f6,0x0,0x18e818282c0,0x413,0x1d30121,0x0,0x166c0438034,0xa600c30127,0x6c0,0x211,0x66a,0x3a98278,0xc8412181eb80cb,0x0,0x610,0x176019181aa,0x2c9,0xef21c542c1042d,0x1d642c0050c,0x2898452,0x0,0xaf4119c1728042,0x2c400dc,0x0,0x30185f9,0x0,0x68f,0x1d00002,0x5e40b7e128c0e98034,0x1df433e811e,0x490,0x2928436,0x6ef,0x1a681bf,0x5cd0b7e13d81610098,0x19242d88501064e04f407a8006,0xdce175025b0452,0x3408249,0xf7c0c780c6,0x1d9817000d1,0x1a4,0x8300f90128804f,0x2c80256,0x1d443080340,0x1be01d0003d,0x2790198,0x1d6c34d00dd]

private def p6 : Array ℕ := #[0x0,0x2c8,0xc2,0x65609880738009,0x2a1804b,0x55d,0x2a60233,0x530089a08f806b0064,0x0,0x1df01d0,0x3b9,0xe3c1bdc080001d,0x457,0x5580aa8121,0x0,0x30c81cf,0x61b086a037401f0027,0x6a9083008bc0c00118,0x12601eb0254,0x1ac03460379,0xd940b2415601eb,0x3350279,0x1c1,0x3680369,0x33785cb,0x2f8,0x26d,0xfe,0x2c1019b,0xf6,0x1c882ad045b,0xff8194,0x16142310034,0x0,0x4c,0x21b0358,0x3e6,0xe50113,0x26b00b6,0x6,0x759,0x3b48354,0x160826b,0x37786c70cce119c1d60308,0x35,0x1b1c19c820d,0x6930c120e400a18002,0x14b8237,0x681,0x297,0x22f81d9,0x18c,0xd421a2c2d70251,0x342824a,0x17802c,0x0,0x4c1,0x21702b7,0x174,0x0,0x33204a6,0x0,0x10101d202df,0x760]

private def p7 : Array ℕ := #[0x428,0x1e80346,0x0,0x71b0d3a0ef80bc003e,0x0,0x4fb033805680510022,0x0,0x22203de,0x21203c2,0x17080cb,0x0,0x26e8014,0x0,0x0,0x11d40e0802d,0x2ca83a1,0x33a0482,0x118c0f5801c,0x0,0x30b,0x128c1638052,0x0,0x1ed00a8,0xb28162021781dd,0x238,0x0,0xe601ad03398181,0x34c0158,0x0,0x2f101fe,0x0,0x1340095,0x2e804da,0x2d8,0x27783d1,0x184017c01bf,0xee60df014300aa,0x4bb,0xb380d2805f8048,0x7a,0x1a1828b,0x0,0xc581628171,0x2708248,0x1160033,0x3f1,0x3d5,0x0,0x0,0x53e,0x29983ff,0x4ff09d20d9c10b80aa,0x3140015,0x116010d,0x1a74239015f,0x4b0,0xfc01a9,0x6e,0xed415501be,0x1d88399,0xde,0x134809e8053,0x0,0x6a7]

private def p8 : Array ℕ := #[0x2b8,0x2b6029c,0x36885a3,0x458063,0x31a,0x2ef85b3,0xa4,0x0,0x13d804d,0xf680a5805b,0x0,0x376,0x6950c7e18002d883db,0x0,0xee,0x92,0x20f,0x710,0x697,0x0,0x37b8667,0x2ff80a0,0x84,0xdd00c9,0x19a02b002c7,0x1dc432f81c3,0x2f104e3,0x1c783458548,0x548,0x63,0x1b2,0x62008ea0f48177011b,0x0,0x2a10173,0x0,0x1ba80f80045,0x1db02f503bb,0x0,0x33,0x1b342970434,0xdd001f,0x42c,0x71b,0xd6a110420683a5,0x0,0x18f81ca,0x1e402eb,0x1c4c1428011,0x729,0x70d,0xcaa0d7410501b2,0x698,0x2b882f9,0x1ddc16e81bd,0x34d846b,0x2d88327,0x6ec,0x2d881a3,0x26b,0x65a,0xcdc15e0169,0x458,0x123423f017e,0x725]

private def p9 : Array ℕ := #[0x12b81f5,0x0,0x2c004e,0x6de08cc0bd41600245,0x44a,0x176025f02d5,0x0,0x0,0x38f05af,0x108808e,0x1aa429f002d,0x2688429,0x1f002ee,0x1b5035d061c,0x600,0x0,0x6f8,0x28b81bb,0x32c8462,0x3b58275,0x11cc22c82c8,0x0,0x39e015e,0x1c7021b83f4,0x6ad07f807ec0e40012,0x0,0x1860125,0x390,0x0,0x76d,0x0,0x1c90227011d,0xd0811d42088359,0xa86135019e800d,0x30b02b2,0x38785e00b9c171821a82fe,0x1dd813f81e1,0xe2408980a4,0xd4612a013a009b,0x3bd8569,0x1fb0254,0x479,0x16302108131,0x34b,0x0,0x1f1,0xb76102c0ae00cd,0x0,0x0,0x68,0x39284ce,0x0,0x13d81400211,0x353,0x39182f5,0x4fb,0x685,0xb1c15681090067,0x33704b8,0x133,0x15982228146,0xb240af012a,0x4af,0xb5]

private def p10 : Array ℕ := #[0x136,0x18ec2c10148,0xa28051807f,0x2ac0488,0x651,0x11881e880e3,0x152,0x940058,0xe3a19dc31c806f,0xa,0x3f4,0xc2416c81e103a4,0x16942cb02ed052e091c10480d1,0x0,0x0,0x2cf02a3,0x3778166,0x11481ec,0x6ad,0x11,0x3780006,0x681,0x11f814a81c5,0x3898581,0xe861740160010e,0x1758251,0x77f,0x71208b40ed01bb02e3,0x18b82e701a0,0x18e0131,0xe161b5c317034f,0x1a382b8047f07040b881698265,0x3ec,0x17a,0x28582db,0x16d812f003f,0x35101a4,0x5eb,0x37700db,0x85a06180590086,0x3be,0x0,0x1b6424a8450,0xe7619d8186807e,0x0,0x0,0x7670dba08b40698065,0xf8812301c6,0x72d07aa0b9c14f8059,0x0,0x2cc03cb,0x19bc1888129,0xeea177417e816a,0x1d6431c8248,0xbcc1588168,0xc7014801ef823f,0x3ab,0x148820f8209,0x2a38033,0x7420cee10d01428244,0x738,0x16dc0e900f2,0x3b3,0x247]

private def p11 : Array ℕ := #[0x432,0x3e9,0x12b008f801c,0x2350015,0x194829c,0x83c0b540de8098,0x1d6007c,0x518,0x376,0xeb81ad035201a0,0x34403b1,0x1dc,0x1c90216025f,0xcb01840274,0x11fc1da0258,0x3b4059f,0x2b58556,0x66f,0x0,0x3c3,0x0,0x142c11f81e9,0x2bc8044,0x55d05a608a40b58066,0x1bc,0xa120f2806d8084,0x0,0x0,0x12641f08340,0x1e2812d,0x34f053c,0x36c0169,0x1bf837586650aa611041760045,0x2910373,0x14c01ab826e,0x3e,0x41607580b3811a8011,0xdcc15000d880f2,0xd9412a4220026e,0x155421b8363,0x19d812401b7,0x110,0x20803c8010,0x2818125,0xa1005f00838011,0x6a9,0x227,0x1b00069807d,0xfe815c80d8,0x3db,0x0,0x2c1843b07440a400bf0029,0xe1a097c09600b0,0x94,0x2d204e2,0x0,0x16e827d,0xf781e6,0x33e04f90524060005900a0,0x1db02e9,0x0,0x404,0x58b09d409000bc00c9,0x245]

private def p12 : Array ℕ := #[0x0,0x36701f7,0x283015b,0x2a70299,0x0,0x19780f100a1,0x2bc039c,0x1a682250359,0x18b41300176,0x10f803c,0x0,0x72a0c4c15241350033,0x1a1425901fd,0x236,0xf3,0x1f6,0x7b805040470082,0x2c8,0x35d85f6,0x17681ea03ca,0x74e,0x1b942a8837e,0x14581c6,0xb8c14c01aa,0xe781a14335041f,0x1d7415a80d9,0xd6c0f5c1c982ec,0x341036a,0x101c1d40141,0x30c032d,0x363,0xc9016842a481ef,0x72a,0x690,0x674,0x5ea08600b8810e,0x1af821d82fa,0x333,0x4c3062e044408380df,0x0,0xbb,0xca614000108016,0x93,0xae814541e1015c,0x1268245016a,0x5ee08dc09a00428029,0x489,0x1a041fd8144,0x17701aa805a,0xdf003e,0xe1416f004d,0x16a02338351,0x14400d60180,0x0,0xee616a015b8032,0x27f03c4,0x20c00e0,0xd4e0d7c1000054,0xa8012201a18178,0x1cd00ce,0x0,0x1d482fb04ca,0x0,0xe381b9]

private def p13 : Array ℕ := #[0x6ae0cac0d581aa,0x197c191009a,0x12f809c0022,0x176818c80d2,0x0,0x424,0x0,0xb0a12f012680be,0x13301ad81c1,0xd5a12c0172828f,0xb3c141c11d8149,0xcd40bac0aa808c,0x11581f201ac,0x0,0x15401ef03a4,0x317,0x2478207,0x2bc0392,0x3a3849f,0x94,0x578,0x17ac0a4008b,0x140018b80b0,0x264035e,0x24d0148,0x8640dd810b,0x1f9,0x2e181cf,0x176c286806a,0x35e8462,0x1ae8028,0xa760dc80c9808a,0x7a80d580dd,0xcc40a3408d80e1,0x6ea,0x0,0x12d015a80cf,0x66d,0x5a9,0x2b5,0xca013c0272,0x23d,0xa9405e4064009b,0x20281d7,0x2e780a1,0x4ca,0x137c20601f7,0x16b018c024a,0x34f8658,0x28a809a,0x32e,0x621,0x0,0x643,0xe8413081ba,0x3568534,0x3ac81aa,0xd6e17782d002e6,0x572,0x35b,0x4fb,0x14380d2,0x38c85c0,0x5d6]

private def p14 : Array ℕ := #[0x0,0x149,0x18000df0190,0x1a6,0x2770003,0x32b806b,0xd421a582b881d0,0x0,0x3a5870d,0x15480de,0x2640149,0x3730672,0x35a8679,0x69f,0x57e,0xf8810f,0x5f5,0xd4c17e826f,0x1d6437c8313,0x65b,0x70d,0xdbc1a6c19e8056,0x0,0x17b02a5,0x68b091e105416e8077,0x3ab06a0,0x157417202cf,0x21403fc,0x3bc805f,0x18d81930270,0x3af,0x762,0x9800f701a482b0,0x206,0x2f4857e,0x5cd,0x776,0x1b88133,0x0,0x3a3844a,0x61c,0x3650690,0x16542b48033,0xf200e60141,0x2ef049307ba0f700f60125,0x9d407f4010800c,0x135823e8165,0x4b6,0x1b9815e,0x1bac1b781c4,0x0,0x2098104,0x4a0,0x39782bb,0x0,0x514,0x70,0x2ff,0x1b0c34f813d,0xe96137c1ac8280,0x657,0x5ea,0x26f,0xcc40fb81798119]

private def p15 : Array ℕ := #[0x3ad0731,0x45e,0x2eb0580,0x232,0x28100ac,0x0,0x35d857a,0x1dd,0xa50137823600d2,0x0,0x32605d8,0x2a90424,0x8ac05bc07c00ae,0x1ff03dc,0x1c2810e01a8,0xddc18141220122,0x5cb,0x1d0c2e60154,0x2c40489073e0e4816d0030,0x11b815f00c5,0x19b,0x373807b,0x14b0158,0xa2411f80de,0x429,0x0,0x13c,0xb8616f8132821b,0x0,0xcbe18682378315,0x1dc81478161,0x18e,0xe72189c0d6813b,0x5f609fe111c1f0822f,0x5f209c010ac1de02a7,0x704,0x56b,0xce80f9816282b8,0xba414280e100b0,0x2cb02d4,0x0,0x23e0316,0x12b81a2,0x50f,0x2ee0071,0x13d,0x2fb,0x16a827900df,0x1ce01dd,0x0,0x0,0x0,0x11e,0xbee0cbc10e80f9,0x441,0x279804c,0x6010bd217a01e50123,0xee6165018781c7,0x0,0x13a80c3,0xa3212181ba0053,0x1f90343,0x7170d02197c150824c,0x2ec]

private def p16 : Array ℕ := #[0x748056,0x33a000e,0x10ac1738251,0x157409a8051,0x2d58541,0x0,0x1ad,0x1db83aa86fa,0x3808334,0x0,0x11800cc,0x67c0c440c941650107,0x38004b0,0x1a4c34280c5,0xa2,0x25603860420058805d,0xd1812f8168012f,0x6910b3010c01df0263,0x6ca09a605c80958029,0xe301ab82950476,0x389825c,0xf4,0x1dc03ad,0x9600a1807d0046,0x28a82e3,0xa700c00007,0x21b8398,0x26d0080,0x728045,0x2da,0x606,0xefc10f41f200aa,0x1e80362,0x36182df,0x1d6,0x3c9,0x16d,0x0,0x99c0d98074,0x22802e9,0x1cc40ba0044,0x9420d8007a80ea,0x16b81ed,0x1620252,0x3e2,0x1df00d5,0x85c1050188,0x1490267817f,0xa8c0288017,0x343,0x0,0xf4,0x11601cc,0x36e,0x2d5,0xd26159c0d8816e,0x1a0830704cd,0x0,0x0,0xe08137,0x252,0x27302f5,0x2d58001,0x2d2011f]

private def p17 : Array ℕ := #[0x10001c480fb,0xdb80b6,0x130805d,0x3570174,0x7fc0ba00bc,0x137c16300a0,0x5b0,0x0,0xab,0xee010d0012,0xa901058180,0xefc1398163,0x750,0x1c602a104d2,0x0,0xada13d81730236,0x223,0x2c900a2,0x2e1,0x2d38425,0x3260488,0x1b5,0x0,0x0,0x51b070e016002a8003,0x10e017680b6,0x2d0,0x2a2825e,0x35780f5,0x3328008,0x0,0x24682ff,0x1bfc201020f,0x3208235,0x1c502c900d2,0x0,0x2cf,0x2590211,0x2e4,0xab00d980e2804b,0x0,0x0,0x0,0x3190128,0x175,0x652,0x6d6,0xe121b2c1010125,0x23583a2,0x3d4,0x1a742f2803c,0x13f,0xce0187c2a3037e,0x0,0x0,0x4f9,0x1950240,0x0,0xa5814a80a3,0xc9,0x1d642530014,0xbf0096,0x36f,0x5d8]

private def p18 : Array ℕ := #[0x12e40600076,0x3ec,0x1c880b2,0x1acc1e40045,0x18f004a8089,0x70b,0x1c8021c003e,0xccc125c1d68283,0x20c,0xb6c1598069,0x106011b0008,0xe8c166c11b0067,0x0,0x3e5,0x674,0x1e3,0x55c,0x527,0x4ca,0x1f6,0x129,0xce,0x82809a,0x379,0x13602240367,0x7730b0a12f01f60175,0xe8c1a680bc,0x1418142,0xa8,0x27a834304b806a40aa808c,0x706,0xd92167c1fd01be,0x126c1ef02cc,0x21180c5,0x1c241c502d6,0xa3a0a640b78147,0x6b,0x207,0x7e,0x3bd,0x0,0x53e,0x0,0x17b82668215,0x12c00fc8129,0x54a0a6e053c07a808a,0x0,0x0,0x172415c0232,0x443,0xb700f10137,0x500076008d8009,0x0,0xf580c7,0x0,0x0,0x701,0x1418247828e,0x1d6c13900fa,0x0,0x35b86a40bb612e41310039,0xd6,0xd9419581fd,0x39b0517]

private def p19 : Array ℕ := #[0x13a01ab,0x251,0x0,0xc5a146827e8196,0x3640475,0x730,0x0,0x1bdc0fe80cd,0x17f02da0298,0x0,0x54f,0x626,0x1d40243,0x18682a204d2,0x1de02e3011f,0x18f83178318,0x0,0x12f00f50114,0x17ec1a40303,0xb34156410701ff,0x0,0x2b9,0x1ab41b5023a,0x2f70405,0x0,0x12e8166,0xdfc14c413e80e1,0x28a81be,0x0,0xe66173c1c8828c,0x0,0x0,0xc520d5c140807e,0x1da025a819f,0xd8c0dec1b6024d,0x0,0x3e3,0x30e8338,0x1ae,0x0,0x2d3,0x3ea,0x309032b,0x638,0x12a8099,0x32c043b,0x3960359,0x1b8c35f867e0bd00bc810401eb,0x5ce07ea0fa018600ce,0x40,0xc5,0x0,0x19e,0x6a5,0x51a,0xa96118c1850120,0x1af033084b6,0x3bf8688,0x33602a2,0x1e10033,0x127c1fa01d2,0x98c0d3c1480018,0x3aa8375,0x0]

private def p20 : Array ℕ := #[0x6f,0x0,0x1cb81e0,0x1e0830b04b807100928003,0x2488065,0x0,0x250000d,0x623,0x229029d,0x344040f,0x34606800380047,0x0,0x7600bc8144822083fd,0x171,0x0,0x13240ee0125,0x9580cc00da00b3,0xa0812080ee019e,0x3c9,0x2ff040b,0x19b80b800b8,0x6fe,0x123421580fe,0x5bf,0x0,0x3bc81dd,0x4c0,0x16b8284018f,0x28b03c5,0x1a48255,0xc6c08b0109016f,0x24e8321,0x17bc24580e6,0xab,0x14f8206,0x19b02d582dd,0x2b3,0x56a,0x37882e3,0x19d81d5823c,0x1f3,0x31685bf,0x0,0x246,0x4b6,0x7320cd40c7806e,0xa,0x17e01fa0253,0x21a8147,0x285840c,0x38c037d,0x0,0x6d7,0xdb,0x1d48229,0x5a2,0x21682a7,0x14802170020,0x1d701d9807a,0xe80182829d0172,0x2e682fc,0xf0,0x32b84c4,0x2d10345]

private def p21 : Array ℕ := #[0x76a0aac0ce8072,0x2cc828e,0x15302290094,0x336829e,0x12401dc,0x1f783ec,0x226811c,0x44c,0x5f5,0x0,0x1a9c16f801d,0xb50011,0x12e81c5,0x24c836f,0x6830c52173023e8277,0x145c1f9030a,0x706,0xccc16fc1b48201,0xb041298082,0xcf60ed007900e7,0x2ae03e2,0xa6c0a7c144818f,0x5b9,0x561,0x12fc2458358,0xc50106,0xd580ea00f0,0x332,0x19d82cc84bc,0x739,0x76b,0x664,0x9ac0a14056008c,0x1e00366,0x12a012f,0x21a83de,0x2a0045,0x31805d7,0xd9c1a680d380f1,0x18b02fc0203,0x273,0x9860eac14301ca,0xa781350087,0x3830095,0x0,0x0,0x3140455,0x8920f281d981f9,0x1a602e403dc,0x420,0x5a20a220e841840025,0x2350019,0x1d101340198,0x23f806d,0x339054406d6068408d80e1,0x1cf82fe,0x36d,0x1b5821683d7,0x77c,0x0,0xdbc03a00460004,0x1530272,0x0,0x0]

private def p22 : Array ℕ := #[0x300058d,0x192,0x5d7030c044808380fc,0xf541828119,0x19cc2f604da,0xe201ac41270067,0x2860373,0x1ab80f0,0x61a0b34136421180aa,0xb8014080a8,0x22e003b,0x551,0x413074a07a80e280a9,0x0,0x2c,0x3b6853c08360fec0958121,0x37b01ff,0xdb0192,0x1d3,0xcf40db810c,0x2c6,0x0,0x0,0x16401d80217,0x44d,0x1e,0x39b0196,0x6ae0858109815b,0xd4813f,0x199,0x28e,0x1b602bc80e2,0x323,0x2f902aa,0x1de413c8138,0x433055008800bc0149,0x0,0x1c2,0x1bd024d8349,0x687,0x272,0xf4014780f6,0x6b,0x0,0x0,0x572,0x0,0x5ba,0x155,0x0,0xbc8105417e82b6,0x0,0x32f,0x4b6,0x2d6,0x17081ef81d1,0x0,0xe7e15b016081d8,0x3b4,0x1cc0192,0x36f810d,0x1aac194013c,0x2c084da,0x0]

private def p23 : Array ℕ := #[0x2cb032f,0x0,0x15580aa,0x6b9,0x1bc434e838a,0x3f003a,0x1c4,0x0,0x23982f5,0x1a102908513,0xd62141417f826d,0x33e02ac,0x2a9,0x377042c,0x1408016,0x1c0c2f20291,0x3a8,0x10602070217,0x1b3c35a8680,0x17a40da006c,0x1a5425181eb,0x0,0x141812801a9,0xdc80c7,0x1bf81328073,0x151,0x7200d6,0x6ec,0x2ce,0x1f700dd,0x0,0x1f282bc,0x15ec0b4812a,0x35c0075,0x1c00321,0x6c,0x242004b,0x7130a520ef41440140,0x193004a,0xf4816001e0,0x0,0x3660243,0x1b982a200e3,0x21d8023,0x0,0x0,0x10a419b8114,0x14b8088,0x1a381e6839a,0x0,0xb980c880f081d9,0x1ae02c503bb,0x26983f5,0x31a00bd,0xce019a,0x0,0x1d98261008c,0x1c38204,0x5bc,0x0,0x3440336,0x28e0281,0x0,0x0]

private def p24 : Array ℕ := #[0xdf616ec28a0258,0x74,0x1bdc2b60504,0xc800f2c08500d7,0xf6016580e4,0xd6a0cd8184805f,0xfd416380f8,0x42c,0x371,0xeb8151c14080cb,0x1d60323029b,0x28304a3,0xd1213a807880c4,0x0,0x0,0x1e280d6,0x0,0x32500a1,0x0,0xc0610e01320251,0xe84128c1ab8075,0x21a,0x5b6,0xe98115,0xd6814081e50073,0x0,0x1d40169,0x1ab432b85c9,0x284,0x24a8383,0x243,0x0,0x0,0x32802c0,0x3d1,0x0,0x19fc31f0387,0x2ac0220,0x340,0xd0011482088094,0x20e,0x0,0x7360d461828243806d,0x15801030107,0x6dc,0x24b80e5,0xc4a0ccc0ed0092,0x6cb,0x31a82ac,0x14e8067,0x1f5,0x0,0x1b141c68205,0x49b,0x2df8546,0x155c1de037b,0x295,0x5f40b2c14901760063,0x1b340c7814e,0xd2014782720127,0x2a5,0x347,0x4d2,0x5ea08320b3c07700b4]

private def p25 : Array ℕ := #[0xd640ea0148,0x1b10070,0x13f817800a2,0x19001b901f0,0x1bdc304049e,0x1acc2ed0440,0x49d,0x494,0x7030b92071c0370032,0x19340d5015a,0x14a0047,0x0,0x12c81698029,0x21d,0x7570bd40f3412d8221,0x2630045,0x0,0x66b07d60f70107808d,0x6c4,0x6e9,0x2d680b7,0xc140ec811d815e,0xdf41b781b7,0x39b068a0c6a180415c81db,0xc5c163817d,0x0,0x0,0x381061f,0x1bb031a038a,0x30c041f,0x1b2,0x11b81de017e,0x0,0x52f,0x0,0x138423c003e,0x24b0128,0x18c,0xedc10980e20170,0x1c282a580b1,0x24d80ef,0x144,0x1e380d7,0x3800157,0x716,0x265014f,0x29482eb,0x7400c2412a417f02d0,0x34e02e6,0x317016f,0x17941ff01ab,0xc400f10079,0x2f9,0x31c02dd,0x19dc1e5821e,0x608,0x0,0x439,0x29b8447,0x0,0x2bc,0x0,0x249843d,0x453]

private def p26 : Array ℕ := #[0x0,0x65d,0x11f41a7831503cc0750027003b,0x0,0x0,0x173c20e81ad,0x6ce,0xd3a0b8415381e6,0x16982b40375,0xa800a3c0cf8108,0x1dd81d8029e,0x0,0x0,0x18002448110,0x346,0x35f0257,0x31f85b70a0e0b8412f80b4,0x119,0x0,0x6e0,0x2c50187,0x75c,0x0,0x36a841f,0x14201fe030c,0xa3a102c1960274,0x18a819e801e,0x2de82a5,0xbec09f4047804c,0x4b3,0x2db039d,0x44e,0x707,0x5e0,0x1fd808e,0x2fb04da06c20bd0150801e,0x16b803f,0x1b0,0x32c043f,0x1d2c13e80aa,0x1cbc30f8499,0x0,0x3950228,0x29703af,0x0,0x391807a,0x2cf015c,0xcc,0x0,0x190c20c80da,0x4ce,0x35d0444,0x1ab0318831d,0x30f05ac,0x1b0410b809e,0x38c0604,0x15901eb0089,0x1ca81ee,0x1a6c2fe851c,0x6b80ba00ea01a9,0x3140134,0x385809c,0x2c3052607260a501358085,0x364041a]

private def p27 : Array ℕ := #[0xb5c16181ff01f8,0x154826402db,0xab00f6,0x2a00298,0x2a80156,0x2050098,0x0,0x2b00110,0x15101ad8033,0xb7c0a9809b,0x1d6822a8341,0x14441508113,0x3be0209,0x500,0x587,0x7170c4015ac2918365,0x6bf,0x7c40b0c131819e,0x20283f8,0x7120d7a0f8417381f0,0xaee0a3c102817f,0x5cd,0x1b3413e8255,0x35882e2,0x193c1dd02c0,0x19000d88197,0xc0c14e827d,0x12ac16a8281,0x20f821f,0x764,0x690,0x4a,0x752,0x19a00b2,0x11501ae8260,0x341,0x322,0x135,0x71e089e072808f00db,0x362,0x0,0x1b3432c84b4,0x30c02ee,0x198c1c600f7,0x42c,0x8a40420040,0x0,0x2b5815c,0xec4128413a80bd,0x360047b,0x6b5,0x48f,0x11b0197,0x290,0x267807e,0x632,0x393,0x244045b,0x1b5,0x11841010033,0x1cb01f1,0xea80f2,0x1b601d001bf,0x9ac0b48031]

private def p28 : Array ℕ := #[0x2f40128,0x377039c,0x0,0x4ed,0xbe015a81fe8256,0x7610e6a108c1f902be,0x2c0,0x140026c00bd,0x1c0,0xc360e3c198801e,0x20d036f,0x1d1808700a8,0x0,0x32c,0x138019e,0x316,0x509,0x2b,0x2db8566,0x1b5c1e18101,0x2c8042b,0x16942c802a9,0x22a,0x32d,0x24f0472,0xdb,0x215,0x571,0x66000a,0xc88157,0x483,0x470,0x2d90021,0x39206d306d80c300860014,0x26e,0x0,0x7120dfa1a9c20b02ae,0x62c,0xbe,0x34e85b6,0x277,0x170,0x1b783130330,0x149c20f8186,0x1b903180485,0x26484a1,0x2ee81f6,0xd3,0x2c382b4,0xfe0071,0xf001ad,0x0,0x55c0548049,0x38a83c9,0x1504242005d,0x12a41f203de,0x2dd,0x66a,0x6940c2416d02c602f3,0x1d902f90079,0xc6c172017580fd,0xbb40d8c0748090,0x60009900f100c9,0x2108285]

private def p29 : Array ℕ := #[0x1de,0x1aa,0x0,0x1c502f402c4,0x5cc,0x1ab80b800c9,0x2bc0127,0x21801b8,0xd7e155c0ce0106,0x721,0x7980a4011b,0x2d5826a,0x1fd,0x396034f,0x1,0xbd8028,0x317,0x19e803d,0x5f2,0x116,0x4a6,0xb38154818d,0xb3a0c940bf8104,0xebc1968184807f,0xca0076,0x2d182b5,0x0,0x23702b7,0x1a5414d80d0,0x33e8568,0x2e8,0x613,0x1a9c2c98265,0x1d7c3430039,0x81,0x2db827a,0x10ec17d007a,0x518,0x62a,0x1bac0f18187,0xb,0x1a4,0x5db,0x2bb,0x36a822d,0x0,0x73d,0x38003d2,0x284005a,0x3be003e,0x30d,0x168017e,0xd0a19e01e180d8,0x26a834c,0x14d81f982f4,0xe8e19f42ac00a0,0x1bb0248,0x19302b10367,0x428,0x1cd0113,0x41f,0x34e044b,0x0,0x3ba]

private def p30 : Array ℕ := #[0x0,0x23d001b,0x0,0x245,0x32104b9,0x351838d,0xed41b14296040c,0x27183b5,0x1b3c31e0212,0x130,0x31a848307740e7014a80fc,0x39a0544,0x53a,0x51e,0x205,0x20b0304,0x7b20a1c0c4010a,0x77003e,0x2a380f7,0x0,0x185027e84fa,0x0,0x0,0x4cb,0x1cb80f200cd,0xbe012301348149,0x6b10d1419dc206828f,0x29b04f8,0x298,0xdc806c805c,0xb0613442388281,0x46404ee041806880c8,0xf0012d81ab,0x35a00e6,0x0,0x0,0x0,0x76d,0x19182c283ce,0x6a30b5e0ec81a8823a,0x6f30cfe150001b0003,0x265833d,0x2200216,0x31584a508d610140bf8024,0xe48110,0x18f81da029d,0x6720ba20e441398235,0x1fb,0x31e862f,0x165817f820e,0x2a681a1,0xe380fd,0x25f020d,0x37903ca,0x10c808e8063,0x1a883478561,0x31c04aa,0x16b41c1810b,0x342067b0c240bb00778002,0x14d413e825f,0x3bf06d7,0x354,0x1b40254,0x27e]

private def p31 : Array ℕ := #[0x1c0c2c3834e,0xce,0x85,0x17b01bd016f,0x3970679,0x28a,0x1b38297039d,0x30a01bc,0x17f0107,0x159816f,0xe1e181427b84d107be0f3014f00fe,0x1e4,0x3e1,0x1e080dc,0x6010a6c112416f80a1,0x1d2437a04bb,0x11d80488033,0x2eb0523,0x830019,0x0,0x0,0x1b580f3,0x194811a,0x23581e8,0x778,0x199013580da,0x17002bd8351,0x0,0x30d8348,0x3b7070e0c1811301c9820e,0x84809b,0x2f1811e,0x1eb,0x33e05bc09cc0ee0186,0x6b2,0x0,0x5a30a5c11281a28260,0x0,0x1470282,0x2d3012e,0x3ca02e603f8054001a,0x72d,0xac002a,0x4b5,0x180828003c8,0x4bf,0x4be,0x1ac01ff,0xa02112c1a481d2,0x2ae808f,0x0,0xe0a17802920412,0x7c20ba806880c5,0xb24155c1f7812d,0x726,0x17002d504d606c00c380f4,0x252843f,0x392012d,0x1a541c082f6,0xa6a0e040838076,0xd5a18241328075,0x17a02e9,0x66c0b840f0818e02de,0x1e3833f]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<1024 then (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0)))) else (if n<1536 then (if n<1280 then (if n<1152 then (if n<1088 then p16[n%64]?.getD 0 else p17[n%64]?.getD 0) else (if n<1216 then p18[n%64]?.getD 0 else p19[n%64]?.getD 0)) else (if n<1408 then (if n<1344 then p20[n%64]?.getD 0 else p21[n%64]?.getD 0) else (if n<1472 then p22[n%64]?.getD 0 else p23[n%64]?.getD 0))) else (if n<1792 then (if n<1664 then (if n<1600 then p24[n%64]?.getD 0 else p25[n%64]?.getD 0) else (if n<1728 then p26[n%64]?.getD 0 else p27[n%64]?.getD 0)) else (if n<1920 then (if n<1856 then p28[n%64]?.getD 0 else p29[n%64]?.getD 0) else (if n<1984 then p30[n%64]?.getD 0 else p31[n%64]?.getD 0)))))

private def marked (d : ℕ) : Bool :=
  let x := d-37749658
  inBucket (x/2048+1) 8 (packed (x%2048))

private def upperSums : List ℕ := [68285807, 67273419, 69505263, 69622081, 67538272, 66525884, 68618948, 67606560, 65522751, 65639569, 63555760, 62543372, 67276029, 59336139, 57252330, 56239942, 54272951, 68057346, 68174164, 66090355, 65077967, 67171031, 66158643, 64074834, 64191652, 62107843, 61095455, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 65411108, 63327299, 63444117, 61360308, 60347920, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 69096214, 68083826, 66000017, 66116835, 64033026, 63020638, 65113702, 64101314, 62017505, 70074213, 62134323, 60050514, 59038126, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 64366167, 63353779, 61269970, 69326678, 61386788, 59302979, 58290591, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 62918250, 69845752, 61905862, 59822053, 67878761, 59938871, 57855062, 56842674, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 68440105, 67427717, 65343908, 65460726, 63376917, 62364529, 64457593, 63445205, 61361396, 69418104, 61478214, 59394405, 58382017, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 63710058, 62697670, 60613861, 68670569, 60730679, 58646870, 57634482, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 62262141, 69189643, 61249753, 59165944, 67222652, 59282762, 57198953, 56186565, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 68144702, 60204812, 67132314, 59192424, 57108615, 68891594, 65165323, 57225433, 55141624, 54129236, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 69764989, 66557756, 65545368, 63461559, 63578377, 61494568, 60482180, 62575244, 69502746, 61562856, 59479047, 67535755, 59595865, 57512056, 56499668, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 69767599, 61827709, 68755211, 60815321, 58731512, 66788220, 58848330, 56764521, 55752133, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 68319682, 60379792, 67307294, 59367404, 57283595, 69066574, 65340303, 57400413, 55316604, 54304216, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 68346162, 69988624, 66262353, 58322463, 68976236, 65249965, 57310075, 55226266, 67009245, 63282974, 55343084, 53259275, 52246887, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 67690053, 69332515, 65606244, 57666354, 68320127, 64593856, 56653966, 54570157, 66353136, 62626865, 54686975, 52603166, 51590778, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 70090964, 68007155, 64799922, 63787534, 61703725, 69760433, 61820543, 59736734, 58724346, 68757300, 60817410, 67744912, 59805022, 57721213, 69504192, 65777921, 57838031, 55754222, 54741834, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 70093574, 68009765, 60069875, 66997377, 59057487, 56973678, 68756657, 65030386, 57090496, 55006687, 53994299, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 68645657, 66561848, 58621958, 69275731, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 66588328, 68230790, 64504519, 56564629, 67218402, 63492131, 55552241, 53468432, 65251411, 61525140, 53585250, 51501441, 50489053, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 69658490, 65932219, 67574681, 63848410, 55908520, 66562293, 62836022, 54896132, 52812323, 64595302, 60869031, 52929141, 50845332, 49832944, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 67776141, 64049870, 65692332, 61966061, 54026171, 64679944, 60953673, 53013783, 50929974, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 70131482 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<37749658 ∨ 41680962≤q-156659319-u) || marked (q-156659319-u))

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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := RankAbsence.answer
