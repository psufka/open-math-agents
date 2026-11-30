import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private abbrev cap : ℕ := 91053164
private abbrev rank : ℕ := 4
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([240632958,240656125,240726048,240870921,240905032,240954693,241100864,241270423,242153916,242171067,242181177,242187551,242238807,242302025,242323242,242329173,242536286,242548781,242586232,242611114,242614701,242633174,242830333,242846583,243656529,243714163,243722640,243920035,244036723,244382949,244478863,245019507,245109037,245599301,245613074,246198845,246349011,247712483] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 74803115

private def p0 : Array ℕ := #[0x21503694391006f,0x4a109100ded14e013fc17200c5,0x0,0x49d88f08d67,0x244e2c804778306,0x840,0x51d06400be00b780aa,0x298c146c15a02a5,0x1173,0x1328216425683880297,0x2a46495c53c89ef,0x7d0826b,0x0,0x4b107f90268,0x40b8463,0xa020d9c,0x31305598955,0x72285dc,0x53f4a67940b,0x1d46314c2338344,0x29482a98170826c,0x38b056884e1,0xa120cd21448103c1a5825b,0x3ae072f8ac7,0x33101f2004d,0x4244816859e,0x755,0x834072e,0x1f301fb01ca8169,0xf17,0x257643c064b8570,0x78480af,0x27f24e1028904e6,0x21ee421c7d80704,0x47c08cf098e0a400fd804e,0x0,0x51e83f50022,0x99891cc1c9027c44e188ff,0x51b083d8014,0x4cc085d,0x0,0x10ca17a42ecc3860271,0x13ff19202ff03068593,0xaa60a2f,0x85c8585,0x273c492c0b40023,0x0,0x48c,0x40486b98cb8,0x77f0a7b13c61ebc3b685e4,0xab70f921e162f781f60355,0x0,0x14b5245c474c2f5857b,0x778817e,0x11751c2227a0257023c,0x12c4,0x118622ce330041286c00cd60fd40cf80ab,0x1244236030685e08866,0x0,0xa17911b,0x31dc52a00c6,0x29780c200f0,0x0,0x4c9c372036f]

private def p1 : Array ℕ := #[0x29de52c87cb8d21,0x297e46487f50406,0x4988896896a,0x236c29c0133815c,0x294a323463085c1,0x1f3838605310486,0x1155,0x63a0c1f13521d4c3240251,0x70d03e5,0xdf0,0x111b0f70179c2b3052f,0x444c26581a3,0x2024256c287810e,0x407c7f28195,0x923,0x9bb0762,0x0,0x1e3c3bc82c404ec,0x3880701,0x90a911c0e8a133c1a302b6,0x9e60940,0x0,0xccf0d540d3416f0261,0x181,0x289c4e9024d8210,0x80a0649,0xb8d,0x505480c8f0f,0x4f383ba,0x276c4cf050c060f,0x7f90b74,0x9ee,0x24b2210426c8008,0x44b847f827c,0x21a817301c6,0x6fc0840,0x765061e,0x892,0x151e29881840278034d,0x8e8114f,0x4dcc83b0587,0x45048660fa9,0x0,0x13ef1f362a384b70942,0x20303f307d8006d,0x50305690053,0x1f441af4335050d,0x95d8df5,0x276648547598830,0x94e03bf,0x27dc37d01c10136,0x79d8bd2,0x81702be,0x39946338bf2154829a43cf06f2,0xa77832e,0x299e2cec56083be,0x3d285c4,0x52dc2fc046a,0x7128ac8085e10980d80033,0x53d46160621,0x4d68477806d,0x371060f03a9,0xf0,0x2860371]

private def p2 : Array ℕ := #[0x7b706af,0xe26155a249045086ea,0x0,0x2c703308320,0xa0c91a6203a35485260790,0x23882d10538,0x1101,0x1ab214882108176,0xa8c8bac14240dc80ad80e6,0x27b2278c3a205e7,0x19,0x0,0x288c4de04ae8166,0x6a4,0x60e0015,0x2a442a5840581ee,0x108920c23b60709849b,0x5440a10,0x4e2886801f5,0x51e48000bd2,0x576028e,0x7ea0578,0x4ea82ca,0x134d1f8c3c4834d0603,0xa3d90be,0x349448685f5,0x155c,0x4fd,0x5e68b87,0x474052285ae,0x85e104a1faa36fc3d1049c,0x5930904,0xfc4,0x20ec1f243d48110,0x0,0x260e321c5760842,0x236,0x43f011b,0x21fc2edc27900c6,0x69d0273,0x4b646900aaa,0x20ba17001420012,0x1562243c2030342,0x45c85b2,0xa3c92eb1ff23d905b10219,0x1d9236a0528020f,0x554c8d40ba2,0x25e42e4c4f8007b,0x35f42128359,0x2d80061,0x123b1f78124c074001a,0x77507ea,0x280a4438367856a0a2a0ad014f80d1,0xab9850c,0x12ee,0x140c1ac020a412980d8,0xa25,0x529476186d8,0x8ee8e6d,0x2a3053589a68a250c860d5c18b0219,0x51f49ae1155,0xe94,0x1354228e3db85d6811d,0x773896d]

private def p3 : Array ℕ := #[0x485c7d28c3b169c248830a829c,0xad7148e21843c5069c,0x54e8a4f0e14,0x163c2b244340853,0x0,0x4f48118,0x211037746400807,0x9480a96,0x32304a50262,0x51347648cb6,0x133218da1f342f48254,0x8b79016,0xa240741,0x9b611611fa03b14368861b,0xc45,0x8f78748,0x69f0388,0x7dd07dc,0x5bc8936,0xc45,0x574,0x48d04048308,0x49e01f602cc,0x77f0223,0xa3e931624d430f0546824d,0x52d86438174,0x63380a7,0x12f1,0x28f238905d703bd,0x13d3203e058408b00ae,0x306c28503c4,0x28bc25b41188147,0x28604c1448783b9,0x3ba81898139,0x39a,0x4a908740e9d130e1c44276000b,0x1b2010c41228039,0x49c0100806d,0x8918520,0x4de082081e4,0x467,0x121b,0xde5,0x4f6090891621fca2860505069f,0x8f410bf209e3cbc365017b,0x6118570,0x135b1ee23c843f285c0,0x0,0x9bc88c7,0x141b13e62538403859c,0x1d3225480ec00ea,0x4f287f9,0x3da87a6,0x56a035b,0x30443cc02aa,0x284,0x9e98c610ed81d1839204d0,0x617,0x14f3218839386298a47,0x78b,0x3a7c62a09c9,0x72b0211,0x268c409c22f811f,0xa4b85b308460f3818f8158]

private def p4 : Array ℕ := #[0x11a0,0x289a1e303b68415,0x99682be,0x474c8d38910,0x121e1f0422b028a,0x49008e2876a,0x2a7c3bc80d2,0x222433603e003a8,0xd4d185e1dc41410010,0x66a,0x2830372469f83af,0x28a61ad42d20069,0xa050d40,0xf731426279c43905fc,0xab014f9,0x1bf01c98148,0x0,0x4a2c675851b,0x14441d88388c6630174,0x295a282845186be,0x360868f0542,0x0,0x86990cd216835d04328384,0x9f78f0a1a4a2c381f68072,0x3cc053b8973,0x7ab802b,0x1f8831a430301cc,0x12f4,0x3d787130bb0,0x2bb8041,0x7fb8cb0,0x2ee04df88ed,0x42a02bb8467,0x27ae23c03940315,0x2026226833f8489,0x4d7857b00ba,0x1df,0x5470a63926624a22eec49c06a0,0x14be2184359c4d087b9,0x4c5c5d68ad9,0x2a1648148450662,0x5c7,0x1fc026d82d18002,0x54485ed0424,0x8e58be5171e2cac2258203,0x22d0253,0x0,0x9388e841b282cac22902ea,0x0,0x8c711620f2a13ac22f0293,0xac,0x1af61b4c2ce03d3,0x22de31503a9029a,0x263649046b680ce,0x0,0x4e2c7bc04ed,0x70b0dea,0xf6a,0x4638405835b,0xfa3,0x26d,0xdae0f1c16882a30091,0x50e09a412d324fc40206c080ce,0x83]

private def p5 : Array ℕ := #[0x132b1a92211c3db8541,0xe41,0x190e1d941bc0288,0x227442f4427076d,0x1a08270826b,0x20d83e085480a09,0x26f,0x9cf0376,0x9ef,0x3ba0487857b,0x40146e1087f,0x53cc847830a,0x3bbc6a10b56,0x99a8d42,0x864077d,0x1edc35ac57a86c7,0x55c,0x298a1f1c3b904fc,0x69084ca,0x9a611a91d882a5440f80cd,0x2a6c3ef44e50335,0x27c631986158405,0x295446cc317056e,0x8620fa3,0x52706670a58122c158023b013f,0xa589376,0x43c45650554,0x2a32528c5b583f9,0x97b08ee,0x34c415f02b6053006f40168022,0x1522,0x157223bc2c4022c800d,0xae3,0x0,0x55389b30519,0x8c50f7e,0x24343f084dc8086,0x0,0x44981dc02bf,0x128220183f247650930,0x112d,0x0,0x88f89ea,0xea2189417c427281c2,0x9b4110310e421303b885d6,0xa37868b,0x8cd0fae1b44350c6288a0d,0xa088aa4,0x52f496884df,0x1e9a19c818b8205,0x4ff851c8154,0x1270,0x1fe82d1,0x28103d087898873,0x3b90622833e,0x272028d04b6,0x1c80210,0xfc2,0x257431345d284bd,0x9828516,0x2aac3d0461f8bca,0x558897b88cd,0x2c6013e,0x2c582fb8245]

private def p6 : Array ℕ := #[0x2a023c283dc83d3,0x1fda1a3811b8145,0xa6a93d4,0x89309b1,0x29ec531c864043f,0x29e83d0848808f2,0x51c8442,0x3e201d1,0x5f509fe0eca1bc02768008,0x4c708440139,0x32e,0x14f529ac45f84ce80c2,0x1027,0x55781b4,0x43287f987f9,0x23a2396021a80f5,0x53887f68a19,0xa948737,0x35e4117000a,0x143b1b6827cc0d68111,0x24903ba0422,0x141e24423eac4fb0731,0x28381e1430d0060,0x8cf0fb2194831d42de01c0,0x0,0x519445802a4,0x4f287a88710,0xde,0x10941dba1da02be0311,0x11b5,0x503075e86a9,0x1e8826503f8051b,0xceb,0x4e507e2,0x4da092286c5,0x170e275848884e1,0x930850e,0x24983c985e7026d,0x17b21c80154014c,0x0,0xa4f8c0f122421600d08076,0x0,0x76009e006600b480b5,0x52447bc8bbc,0x4fa0737040b,0x51c471186ff,0xa7c0f48,0x22303d1,0xa910543,0x3b1,0x7ba0181,0x5d80ac2,0x3b2064a0219,0x463466a0763,0x785,0x288a470c8b70755,0xcfb,0x5fe044c,0x2a5a2cf458e0838,0x451808180ae,0x44b01f580be,0x50f07c78974,0x297637d84c280b0,0x38dc57b8086]

private def p7 : Array ℕ := #[0x5d4806c,0x92b06a0,0x8b20d0a,0xa3e1371249028583e6827b,0x41fc6980bb9,0x89e90a91a722ae80e10196,0x0,0x95790a00b500ac40da0188,0x280038b000a,0x8788dec,0x2a403dc833105af,0x26cc38604cf81ef,0x211a3fc47370648,0x10,0x9f59270249445bc7ea063a,0x188029e04ff,0x4e789a40e88182424c043a0037,0x1aac17502af,0x105d,0x9720d1515461ce43260113,0x3a50288,0x25a04890377,0x25d0432845f,0x4b989388224,0x29cc3c2c6ee8ba0,0x5498a18022b,0x4f302ca0160,0xa110299,0x27303da006c,0x71b0e1709aa11981f280e7,0xc6d16282bc0438830c,0xe531c5017ac1b1023f,0x272e317c431850f,0x0,0x12c9236e33b41310246,0x883083c,0x0,0x8b10551,0x0,0x22a83d207930072,0xc8c,0x8e10d76,0x462,0x257635a0310058b,0x924119e1e1432c8403,0x43203b2803f,0x2af637bc5e80916,0xac3,0x32a,0x4e143c58008,0x9a58c6b,0x380c63d05d3,0xcc1,0x4fc49270f2b196a31c83c1856b,0x14da298c36881458040,0x4fd0920088e,0x460c7628413,0x5df0a16,0x6b98b3f15fa240821e041a,0xf6e,0x68c85f3,0x0,0x459868787af,0x9920ce6169a100013101c8]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0)))

private def marked (d : ℕ) : Bool :=
  let x := d-41680962
  inBucket (x/512+1) 9 (packed (x%512))

private def upperSums : List ℕ := [80538740, 79652425, 78640037, 76556228, 81288885, 73348995, 80276497, 72336607, 70252798, 78309506, 70369616, 68285807, 67273419, 80871881, 78904890, 77892502, 75808693, 80541350, 72601460, 79528962, 71589072, 69505263, 81288242, 77561971, 69622081, 67538272, 66525884, 78642647, 80285109, 76558838, 68618948, 79272721, 75546450, 67606560, 65522751, 77305730, 73579459, 65639569, 63555760, 62543372, 79075491, 77670673, 71002300, 67276029, 59336139, 57252330, 56239942, 54272951, 79423964, 77456973, 76444585, 74360776, 81177242, 79093433, 71153543, 78081045, 70141155, 68057346, 79840325, 76114054, 68174164, 66090355, 65077967, 80921001, 77194730, 78837192, 75110921, 67171031, 77824804, 74098533, 66158643, 64074834, 75857813, 72131542, 64191652, 62107843, 61095455, 80510571, 77627574, 76222756, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 80173466, 76447195, 78089657, 74363386, 66423496, 77077269, 73350998, 65411108, 63327299, 75110278, 71384007, 63444117, 61360308, 60347920, 79763036, 76880039, 75475221, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 80292646, 75780524, 72897527, 71492709, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 77366635, 75399644, 74387256, 72303447, 79119913, 80762375, 77036104, 69096214, 79749987, 76023716, 68083826, 66000017, 77782996, 74056725, 66116835, 64033026, 63020638, 78863672, 75137401, 76779863, 73053592, 65113702, 75767475, 72041204, 64101314, 62017505, 80468857, 73800484, 70074213, 62134323, 60050514, 59038126, 78453242, 75570245, 74165427, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 78116137, 74389866, 76032328, 72306057, 64366167, 75019940, 71293669, 63353779, 61269970, 81126140, 79721322, 73052949, 69326678, 61386788, 59302979, 58290591, 77705707, 74822710, 73417892, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 78235317, 73723195, 70840198, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 76668220, 72941949, 81252784, 74584411, 70858140, 62918250, 80240396, 73572023, 69845752, 61905862, 59822053, 79678223, 78273405, 71605032, 67878761, 59938871, 57855062, 56842674, 80769912, 76257790, 73374793, 71969975, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 76787400, 72275278, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 76039865, 71527743, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 76710526, 74743535, 73731147, 71647338, 78463804, 80106266, 76379995, 68440105, 79093878, 75367607, 67427717, 65343908, 77126887, 73400616, 65460726, 63376917, 62364529, 78207563, 74481292, 76123754, 72397483, 64457593, 75111366, 71385095, 63445205, 61361396, 81217566, 79812748, 73144375, 69418104, 61478214, 59394405, 58382017, 77797133, 74914136, 73509318, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 77460028, 73733757, 75376219, 71649948, 63710058, 81032204, 74363831, 70637560, 62697670, 60613861, 80470031, 79065213, 72396840, 68670569, 60730679, 58646870, 57634482, 77049598, 74166601, 72761783, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 77579208, 73067086, 70184089, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 76012111, 72285840, 80596675, 73928302, 70202031, 62262141, 80989105, 79584287, 72915914, 69189643, 61249753, 59165944, 79022114, 77617296, 70948923, 67222652, 59282762, 57198953, 56186565, 80113803, 75601681, 72718684, 71313866, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 76131291, 71619169, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 75383756, 70871634, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 80623155, 73954782, 70228511, 79944164, 78539346, 71870973, 68144702, 60204812, 78931776, 77526958, 70858585, 67132314, 59192424, 57108615, 79847782, 76964785, 75559967, 68891594, 65165323, 57225433, 55141624, 54129236, 78056474, 73544352, 70661355, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 80452356, 74073962, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 79704821, 73326427, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 78256904, 71878510, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 74828177, 80801076, 72861186, 79788688, 71848798, 69764989, 80307726, 76581455, 78223917, 74497646, 66557756, 77211529, 73485258, 65545368, 63461559, 75244538, 71518267, 63578377, 61494568, 60482180, 76325214, 72598943, 80909778, 74241405, 70515134, 62575244, 81302208, 79897390, 73229017, 69502746, 61562856, 59479047, 79335217, 77930399, 71262026, 67535755, 59595865, 57512056, 56499668, 80426906, 75914784, 73031787, 71626969, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 75577679, 71851408, 80162243, 73493870, 69767599, 61827709, 80554673, 79149855, 72481482, 68755211, 60815321, 58731512, 78587682, 77182864, 70514491, 66788220, 58848330, 56764521, 55752133, 79679371, 75167249, 72284252, 70879434, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 75696859, 71184737, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 80798135, 74129762, 70403491, 80119144, 78714326, 72045953, 68319682, 60379792, 79106756, 77701938, 71033565, 67307294, 59367404, 57283595, 80022762, 77139765, 75734947, 69066574, 65340303, 57400413, 55316604, 54304216, 78231454, 73719332, 70836335, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 80627336, 74248942, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 79879801, 73501407, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 80012323, 80145624, 78740806, 72072433, 68346162, 80944812, 78061815, 76656997, 69988624, 66262353, 58322463, 79932424, 77049427, 75644609, 68976236, 65249965, 57310075, 55226266, 77965433, 75082436, 73677618, 67009245, 63282974, 55343084, 53259275, 52246887, 76174125, 71662003, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 78570007, 72191613, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 77822472, 71444078, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 76374555, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 79356214, 79489515, 78084697, 71416324, 67690053, 80288703, 77405706, 76000888, 69332515, 65606244, 57666354, 79276315, 76393318, 74988500, 68320127, 64593856, 56653966, 54570157, 77309324, 74426327, 73021509, 66353136, 62626865, 54686975, 52603166, 51590778, 75518016, 71005894, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 77913898, 71535504, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 77166363, 70787969, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 80784079, 75718446, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 78726750, 73661117, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 81010233, 73070343, 81127051, 79043242, 71103352, 78030854, 70090964, 68007155, 78549892, 74823621, 76466083, 72739812, 64799922, 75453695, 71727424, 63787534, 61703725, 80155077, 73486704, 69760433, 61820543, 59736734, 58724346, 81235753, 74567380, 70841109, 80556762, 79151944, 72483571, 68757300, 60817410, 79544374, 78139556, 71471183, 67744912, 59805022, 57721213, 80460380, 77577383, 76172565, 69504192, 65777921, 57838031, 55754222, 54741834, 78669072, 74156950, 71273953, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 80488218, 73819845, 70093574, 79809227, 78404409, 71736036, 68009765, 60069875, 78796839, 77392021, 70723648, 66997377, 59057487, 56973678, 79712845, 76829848, 75425030, 68756657, 65030386, 57090496, 55006687, 53994299, 77921537, 73409415, 70526418, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 80317419, 73939025, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 80311818, 80445119, 79040301, 72371928, 68645657, 81244307, 78361310, 76956492, 70288119, 66561848, 58621958, 80231919, 77348922, 75944104, 69275731, 65549460, 57609570, 55525761, 78264928, 75381931, 73977113, 67308740, 63582469, 55642579, 53558770, 52546382, 76473620, 71961498, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 78869502, 72491108, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 78121967, 71743573, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 78254489, 81270787, 78387790, 76982972, 70314599, 66588328, 79186978, 76303981, 74899163, 68230790, 64504519, 56564629, 78174590, 75291593, 73886775, 67218402, 63492131, 55552241, 53468432, 80719721, 76207599, 73324602, 71919784, 65251411, 61525140, 53585250, 51501441, 50489053, 80794685, 74416291, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 76812173, 70433779, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 81130271, 76064638, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 79682354, 74616721, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 77598380, 80614678, 77731681, 76326863, 69658490, 65932219, 78530869, 75647872, 74243054, 67574681, 63848410, 55908520, 77518481, 74635484, 73230666, 66562293, 62836022, 54896132, 52812323, 80063612, 75551490, 72668493, 71263675, 64595302, 60869031, 52929141, 50845332, 49832944, 80138576, 73760182, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 81221697, 76156064, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 80474162, 75408529, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 79026245, 73960612, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 76968916, 71903283, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 75716031, 78732329, 75849332, 74444514, 67776141, 64049870, 81160642, 76648520, 73765523, 72360705, 65692332, 61966061, 54026171, 80148254, 75636132, 72753135, 71348317, 64679944, 60953673, 53013783, 50929974, 78181263, 73669141, 70786144, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 78256227, 71877833, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 79339348, 74273715, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 78591813, 73526180, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 77143896, 72078263, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 80402643, 75086567, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 79746534, 74430458, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 81370368 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<41680962 ∨ 44498634≤q-156659319-u) || marked (q-156659319-u))

private def pts0 : List ℕ := [240632958, 240656125, 240726048]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear0 : pts0.all clearQ=true := by decide +kernel

private def pts1 : List ℕ := [240870921, 240905032, 240954693]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear1 : pts1.all clearQ=true := by decide +kernel

private def pts2 : List ℕ := [241100864, 241270423, 242153916]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear2 : pts2.all clearQ=true := by decide +kernel

private def pts3 : List ℕ := [242171067, 242181177, 242187551]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear3 : pts3.all clearQ=true := by decide +kernel

private def pts4 : List ℕ := [242238807, 242302025, 242323242]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear4 : pts4.all clearQ=true := by decide +kernel

private def pts5 : List ℕ := [242329173, 242536286, 242548781]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear5 : pts5.all clearQ=true := by decide +kernel

private def pts6 : List ℕ := [242586232, 242611114, 242614701]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear6 : pts6.all clearQ=true := by decide +kernel

private def pts7 : List ℕ := [242633174, 242830333, 242846583]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear7 : pts7.all clearQ=true := by decide +kernel

private def pts8 : List ℕ := [243656529, 243714163, 243722640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear8 : pts8.all clearQ=true := by decide +kernel

private def pts9 : List ℕ := [243920035, 244036723, 244382949]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear9 : pts9.all clearQ=true := by decide +kernel

private def pts10 : List ℕ := [244478863, 245019507, 245109037]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear10 : pts10.all clearQ=true := by decide +kernel

private def pts11 : List ℕ := [245599301, 245613074, 246198845]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear11 : pts11.all clearQ=true := by decide +kernel

private def pts12 : List ℕ := [246349011, 247712483]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clear12 : pts12.all clearQ=true := by decide +kernel

private theorem none : P.all clearQ=true := by

  change (pts0 ++ pts1 ++ pts2 ++ pts3 ++ pts4 ++ pts5 ++ pts6 ++ pts7 ++ pts8 ++ pts9 ++ pts10 ++ pts11 ++ pts12).all clearQ = true

  simp only [List.all_append,clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,clear11,clear12,Bool.true_and]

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
    change d≤74803115
    change q≤156659319+91053164 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    rw [upper_correct]
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<81370368; change q≤156659319+91053164 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := RankAbsence.answer
