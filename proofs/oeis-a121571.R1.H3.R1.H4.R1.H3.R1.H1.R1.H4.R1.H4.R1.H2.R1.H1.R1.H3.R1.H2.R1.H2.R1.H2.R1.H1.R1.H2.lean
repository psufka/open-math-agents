import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private abbrev cap : ℕ := 78145723
private abbrev rank : ℕ := 5
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([233894097,233905680,233922515,233928217,233979777,233990557,233992348,233998195,234032525,234043204,234043255,234044360,234046141,234076071,234092282,234101525,234205486,234227392,234260203,234266960,234371467,234371525,234371576,234372000,234372572,234375305,234375363,234379553,234380371,234383180,234383518,234383713,234384336,234388588,234391738,234391847,234392271,234395825,234399537,234407480,234407939,234412066,234418518,234429148,234429206,234429630,234449419,234455369,234455420,234457647,234458306,234464229,234477626,234477821,234478360,234489732,234489783,234490612,234501496,234501588,234505848,234522599,234533807,234534231,234536635,234545583,234557998,234566565,234569149,234569258,234570305,234572987,234617651,234618558,234626830,234629481,234631353,234636952,234652014,234657132,234683311,234687465,234690513,234697624,234741434,234743215,234747243,234777532,234804991,234805042] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 53903118

private def p0 : Array ℕ := #[0x1c09,0x3dac7220dc9921c,0x870cb388157,0xf739772,0x3178534429681e4,0x24da47da62747fb05ac,0xea49c39224405fc0490043,0x11ec01ac,0x376452948c88f44,0x125e1eee34ce685c98e81dd,0xeaa1cc434201574230838b,0x13a0200f3ba648e807c806b,0xc350418,0x82ecff11ec234486584c9d17202de4563840900ea,0xe9d01ab,0x14d7,0xec21c57,0x11439e2e329861bc3f30285,0x22da3f56496432f015d,0x2039,0x1b5e2c464dac2bd821d,0xb230bab,0x121f88cf,0x401a71d8d56186f,0x7a14d0e94c7,0x1d8838da5e2cb7e8090,0x44dc7688d5519d5,0x23d22ef853547c0859a,0xa7a12c624a24510896907b1e2b36a66ae4c1e955b,0xd5808c40a3809b,0x152ba03f3a7a4914665011a,0x12068252,0x3de46634b5c15cb,0x52167704a4382c4,0x0,0xf699b482dce51e098a00cb,0x10d70816,0x22fc,0x23d737ba47e87bd0380,0x2585405e768403e000b,0x45e68994e98822a,0x13091a3c,0x1172203d35d240d01aa02b7,0x474a830ce0b81cc,0x32a804a,0x8e78ed6986b306453248f780e9,0xa550719,0x84ccd289956285034bc29d843d,0x994cff79284,0x36aa51206cf0084,0xff01e7c38186d48d051674,0x375,0xf840108,0x7588e509ae2,0x7994298021a,0xf278034,0x11a798f9,0x3e2a6e702e282b8,0x481e5564a3e0789,0x8384dd511fc,0x40627e04eab9b68,0x10090384,0x92f8fb69897,0xef60163]

private def p1 : Array ℕ := #[0x3f607064ccd9906,0x21dc,0x0,0x228d38a05788ade1573,0x1186053d,0x2f105b188a781c3,0xb14120f,0x6528b11824f,0x1fd93a647484b0a00a9,0x457a8304ff212c5,0x8694eb2144c,0x8114e16194c,0x95c8e3688fd,0x80c4d060c1a,0x8d38ac9,0x12d21540241809e,0x12a31fe5,0x477c54ac6650955,0x852909216492c6e4f649e40133,0x116d82f7,0x52168bc11171cf3,0x98bd0c81d77,0x24b231145b9ca3c1314,0x217c3bec7794c848157,0x78b481a8170,0xd9a0010,0x117d000b,0xa854e989b252c2e2f4838d0709,0x9030c5d1782,0x6c54afc80ab,0x9cd01cb,0xdb78655,0xc1915ef,0x43627d04f981506,0x0,0x25763b6e6d0caf111db,0x153699bb,0x3fc079f08e6046b,0xeb598d8,0x1f08373a328036d8637,0x100f9f3238586fe026b80be,0x15a8,0x42fe6fa4b9d04c3,0x23b5,0x267d30ba5af4aae051c,0x3e0463dcaaa8322,0x45366d506ae050d,0x1a09,0x10371b27,0x0,0x41aa750cb6315d9,0x1059,0x3a6855641440277,0x11481e1f,0x36e66020b0c8c03,0x20e33fec5a8c6da0bfc,0x464a84408fd81c3,0x12749368,0x473812780ea,0x478a5880503891a,0xb0c806a,0xe0c18c4,0xcd900be,0x8344ff39dcd3b3e6faca631497]

private def p2 : Array ℕ := #[0xa8b0249,0x11172141370862606a5053c,0xde08483,0x453a830428781a7,0x1ee3,0x10c0976b2da4531c057008a,0x6470bb39764,0x758ce79807b,0x6234bbe0807,0xf8e1d362ef05a38a3a1446,0x8328dba008b,0x265d3c7076a8c91122b,0x42ae6b98ba811ef,0x505278a4b1715c8,0x1364a2b0432a82ad0171fff3dd47a44f319c08,0x103f14e5,0x26b538906c54c7918b2,0x60e49cd00ee,0x1c781572273c3da8787,0xd9a15c3,0x10179771243615d42b60488,0x39766c94a6f9451,0x3b6e6268bff1504,0x8b90a680cd5,0x22e043ec7f80fee1fae2c4e5858ac892af,0x8638eb59c38,0x48f491a4f7e1e6e3b263e6436d80aa,0x8ae110d9d57,0x42607bb4b79131f1208058003e8076,0x1fae3998476c559055c,0x23b5409a71684100792,0x133e9b76336c5e008e60b3f,0x8e84f811e2636ae20441910016,0x20033a787318c5693dc11a417c01ba8046,0x42566fe07ba8cce,0x116c9d83396471cca2582da,0x408e7ee4e909be9,0x8d990360660,0x487680e0c1e851c,0x85f907c9e172dd656fc0ac8061,0x95c050d,0x6c0490e81e6,0xa5291fe,0x227c3d0e5aa854186270a7a0c8c17a800f,0x3a867018d949368,0x226d34ee699857900da,0x22e83a6870e89e412df,0xea09c1b,0x106394a0,0x35ba66c8c1b149a,0xa87855e,0x3bca14fc124816d,0x54bc4f5800d,0x723cb798472,0x109392ad24e0474031000ca,0x3ae61c241c70300,0xec286ad,0x10069ff73acc68e01bf81d5,0x13b3a67a442457ac220015e,0x39946fb4cb903a1,0xb2d0241,0xf981e47,0x15bf1ca430f208b40e70092,0xe4e94a7266c17b8288808a]

private def p3 : Array ℕ := #[0x8a71001186a,0xa0d007b,0x1137933e,0x104b969e,0x896cea99cf6,0x7854e9c1019,0x1e37,0x12b39867,0x82ecd928677,0xef59a33,0x1a3631a65b88a5d075b,0xcc,0x566c62fc4ef80ad,0x3ac87310e3b8559,0x401e7a789ce835a,0x21c2,0xfc10277,0x140ca72f4a2a939c9508ec5,0x881894d11cc,0x22cc3b746eccc4c8042,0xdc08d89,0xc360f75,0x479e5a10b398086,0x37d24dac36f0074,0x966c0ae007f,0x243b404461a4bd30240,0x6d90adf80e0,0x4cc8909ce2a850d,0x2812457876209f400cc,0x258049e47c1492d00ca,0xa27d1431f0a,0x95c4ebb0e7d,0x13192350345a502435600ab,0xe9a01e5,0x407471dcb228baa,0xc7882c9,0x11e01e163a586c48d721add,0x113e21ec43b65c1897e054d,0x3da67018c64859b,0xad9d1369486,0x15b023d1398c56c416f81f2,0x849ca3b9461,0x75bce8c8ab0,0xf4b,0x7708d1c0251,0x1fce,0x7184cf2863d,0x3c1e62e4a668dad,0x36fa6bbc956824c,0x22be435a7a70da208f2,0x229f37866db89b9936d,0x274b385e6c90ca68b08,0x7990be5007b,0x39946e4cb1b80df,0x48d27fb8cb89884,0x108c9d8a36e866f40ae8073,0x3fbe61e4a9280ee,0x58602f7021a,0x3c526accc350eae,0x23d63a9c38c06ae,0xa53126a,0x136c,0x11a722713bfa6454c4e1479,0x7854e3a8391054e0424046805f]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0))

private def marked (d : ℕ) : Bool :=
  let x := d-39159179
  inBucket (x/256+1) 11 (packed (x%256))

private def upperSums : List ℕ := [62265507, 63187557, 62175169, 60208178, 61739640, 60727252, 58760261, 63075914, 60992105, 59979717, 58012726, 59093402, 57009593, 55997205, 54030214, 47726784, 62531448, 61519060, 59552069, 63167340, 61083531, 60071143, 58104152, 62419805, 60335996, 59323608, 57356617, 58437293, 56353484, 55341096, 53374105, 47070675, 61110011, 59026202, 58013814, 56046823, 60362476, 58278667, 57266279, 55299288, 56379964, 54296155, 53283767, 51316776, 45013346, 63134180, 62121792, 58914559, 56830750, 55818362, 53851371, 62871937, 54932047, 52848238, 51835850, 49868859, 43565429, 62124402, 54184512, 52100703, 51088315, 49121324, 42817894, 38835382, 62732908, 60649099, 59636711, 57669720, 61284991, 59201182, 58188794, 56221803, 60537456, 58453647, 57441259, 55474268, 56554944, 54471135, 53458747, 51491756, 45188326, 62434895, 59227662, 57143853, 56131465, 54164474, 62699748, 61687360, 58480127, 56396318, 55383930, 53416939, 62437505, 54497615, 52413806, 51401418, 49434427, 43130997, 63218822, 63335640, 61251831, 60239443, 57032210, 54948401, 53936013, 51969022, 60989588, 53049698, 50965889, 49953501, 47986510, 41683080, 60242053, 52302163, 50218354, 49205966, 47238975, 40935545, 36953033, 62791174, 61778786, 58571553, 56487744, 55475356, 53508365, 62043639, 61031251, 57824018, 55740209, 54727821, 52760830, 61781396, 53841506, 51757697, 50745309, 48778318, 42474888, 62562713, 62679531, 60595722, 59583334, 56376101, 54292292, 53279904, 51312913, 60333479, 52393589, 50309780, 49297392, 47330401, 41026971, 63312215, 59585944, 51646054, 49562245, 48549857, 46582866, 40279436, 36296924, 62589193, 60505384, 60622202, 58538393, 57526005, 62258662, 54318772, 52234963, 51222575, 49255584, 62002421, 58276150, 50336260, 48252451, 47240063, 45273072, 38969642, 61254886, 57528615, 49588725, 47504916, 46492528, 44525537, 38222107, 34239595, 59806969, 56080698, 48140808, 46056999, 45044611, 43077620, 36774190, 32791678, 32044143, 60975074, 58891265, 57878877, 55911886, 62734390, 59527157, 57443348, 56430960, 54463969, 62999243, 61986855, 58779622, 56695813, 55683425, 53716434, 62737000, 54797110, 52713301, 51700913, 49733922, 43430492, 61689449, 60677061, 57469828, 55386019, 54373631, 52406640, 62908905, 63025723, 60941914, 59929526, 56722293, 54638484, 53626096, 51659105, 60679671, 52739781, 50655972, 49643584, 47676593, 41373163, 61460988, 61577806, 59493997, 58481609, 63214266, 55274376, 53190567, 52178179, 50211188, 62958025, 59231754, 51291864, 49208055, 48195667, 46228676, 39925246, 62210490, 58484219, 50544329, 48460520, 47448132, 45481141, 39177711, 35195199, 63000331, 63117149, 61033340, 60020952, 56813719, 54729910, 53717522, 51750531, 62252796, 62369614, 60285805, 59273417, 56066184, 53982375, 52969987, 51002996, 60023562, 52083672, 49999863, 48987475, 47020484, 40717054, 62888688, 60804879, 60921697, 58837888, 57825500, 62558157, 54618267, 52534458, 51522070, 49555079, 62301916, 58575645, 50635755, 48551946, 47539558, 45572567, 39269137, 61554381, 57828110, 49888220, 47804411, 46792023, 44825032, 38521602, 34539090, 61843747, 60831359, 58747550, 58864368, 56780559, 55768171, 60500828, 52560938, 50477129, 49464741, 47497750, 60244587, 56518316, 48578426, 46494617, 45482229, 43515238, 37211808, 59497052, 55770781, 47830891, 45747082, 44734694, 42767703, 36464273, 32481761, 58049135, 54322864, 46382974, 44299165, 43286777, 41319786, 35016356, 31033844, 30286309, 63133503, 62121115, 63201791, 61117982, 61234800, 59150991, 58138603, 62871260, 54931370, 52847561, 51835173, 49868182, 62454256, 60370447, 60487265, 58403456, 57391068, 62123725, 54183835, 52100026, 51087638, 49120647, 61867484, 58141213, 50201323, 48117514, 47105126, 45138135, 38834705, 62018727, 61006339, 58922530, 59039348, 56955539, 55943151, 60675808, 52735918, 50652109, 49639721, 47672730, 60419567, 56693296, 48753406, 46669597, 45657209, 43690218, 37386788, 59672032, 55945761, 48005871, 45922062, 44909674, 42942683, 36639253, 32656741, 59961398, 58949010, 56865201, 56982019, 54898210, 53885822, 62344750, 58618479, 50678589, 48594780, 47582392, 45615401, 58362238, 54635967, 46696077, 44612268, 43599880, 41632889, 35329459, 57614703, 53888432, 45948542, 43864733, 42852345, 40885354, 34581924, 30599412, 62835159, 56166786, 52440515, 44500625, 42416816, 41404428, 39437437, 33134007, 29151495, 28403960, 59305289, 58292901, 56209092, 56325910, 54242101, 53229713, 61688641, 57962370, 50022480, 47938671, 46926283, 44959292, 57706129, 53979858, 46039968, 43956159, 42943771, 40976780, 34673350, 56958594, 53232323, 45292433, 43208624, 42196236, 40229245, 33925815, 29943303, 62179050, 55510677, 51784406, 43844516, 41760707, 40748319, 38781328, 32477898, 28495386, 27747851, 61526539, 60121721, 53453348, 49727077, 41787187, 39703378, 38690990, 36723999, 30420569, 26438057, 25690522, 24242605]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 63383479 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<39159179 ∨ 42011002≤q-156659319-u) || marked (q-156659319-u))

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
    change d≤53903118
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<63383479; change q≤156659319+78145723 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := RankAbsence.answer
