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

private def p0 : Array ℕ := #[0x3b0870e8424,0x0,0x23e8285835f,0x1e7c2dc0252,0x5bd,0x631,0x51b8200,0x0,0x44e0479,0x6f1,0x19662de052681d7,0x185021ac3fa04f1,0x77a803c,0xb52,0x7b40eb0174,0x37f0532,0x1d021b8c34a8350,0x1bdc2cd44f8853c,0x449052c,0x3a986068b01,0x0,0x6de,0x61a,0x66283ad,0x15b22b184c580ab,0x29f84250058,0x2d1411900cc,0xbf2,0x0,0x6f904c7,0xec01d2817280c8,0x26f431503fd,0xde2,0x2d40107,0x376c4e702d5,0xb84,0x4340582,0x9a3,0x177029f4343857b,0xa9,0x1fec3958688,0x13002578385,0x7660754,0x95,0x2c4,0xe4014481d1c25e0381,0x42e,0x0,0x1a0c0c100e4809e,0x2cc01da,0x3978699030e,0x541085c,0xeb4,0x1dc83a486ab8348,0x6cd04d2,0x186,0x29184d30789,0xbe20c6413dc12f0152,0x620853a,0x102,0x3bc05ff,0x0,0x879,0xcf]

private def p1 : Array ℕ := #[0x10e417ec0e08196,0x5cd85e8,0x34e842e0019,0x33c83c00373,0x188823e0012,0x16221f783d603be,0x0,0x6400bd1,0x1c9229502160156,0x814,0x0,0x2a602100203,0xb95,0x2a4449708cc,0x0,0x0,0x0,0x33d02f3,0x595,0x1da827643ed8075,0x1d642b3034c04c2,0x16b018a,0x3aac5a30a50,0xc7e,0x1ba032903ef,0x412044e,0x6b9064b,0x4618173,0x18102e9838503eb,0x44a,0x0,0x7f,0x340042f87d10cd00ea01a30292,0x6c18c2b,0x0,0x0,0x160407a0005,0x7100d2a,0x30b81ef0255,0x92c,0x57f08d9,0x5c0,0xd9b,0x4f20162,0x29e,0x1c042818222,0x49a,0x59c8a5c146c25084908184,0x3a1,0x781,0x33ac37081e6,0xce40ef40b6413000e2,0x17401a942fb84a7,0x35c01a3,0x1c14339046f048b,0x0,0x0,0x525,0x0,0xd57,0x381429a04fc,0x774,0x34d85fd884f,0x14340ef80f9]

private def p2 : Array ℕ := #[0x342c52d83c6,0xb29,0xb9b16b413581cd8270,0x948,0xbc7,0x38205dc0765,0x3a80351,0x3bb83d4,0x0,0x6fa0dbb1b2416a01ac003a,0x60c00c9,0x380c6da0a0b,0x0,0x36384400594,0x7e70fa209a40a7812e,0x16f,0x380c5eb0a0c,0x73a8e340cc214b8164806d,0x0,0x391060d024d,0x0,0x145418ac30a84f1,0xa51,0x5a389b0,0x6850882,0xe611bbe31741d980fa,0x64401f1,0x612,0x86e,0x150c204005c,0x32545ad098b,0x33744f5060e,0x77d8808,0x3a8,0x3bd06b88456,0x57381c7,0x14161d4034d80db,0x5d58733,0x1c422c8445f0694,0x598,0x30081ab,0x225,0x170420c8218,0x784,0xe590dae096408f008d,0x36586328702,0xcc4,0x354c1f180f8,0x682,0x24f822a0405,0x1b8211902138088,0x2c1c4ba80db,0x0,0x37ec67a8b98,0x2e5c2d2805d,0x121419f01ca,0xc7d16ee23682f604ff,0x101a1b4824a826b,0x555807f,0xa280a7807b,0x4ee0317,0x6ef0198,0x1f7,0x8d3]

private def p3 : Array ℕ := #[0xc18,0xc08171c1ccc380857e,0x729810c,0x0,0x3b8,0x7740eb61ce21cc42d7832e,0x5960618,0x595802c,0x3b78545,0x0,0x0,0x37b85f1,0x4a60472,0x77184d1,0xc23,0xc47,0x216028a8102,0xc04,0x1dba269430104aa,0x68683e7,0x18f430401ad,0x38183ef03a4,0x0,0xbb7095a122824280e7,0x1ab,0x1ac42d30158,0xd36,0x1e9,0xf380f1,0x5ee80cf,0x3370430084a,0x0,0x4d6,0x18fe2eb85bd0784,0x36a069f06c1,0x235c3e0831e,0x1d1620b837a867e,0x3200551841f,0x7488cf012f81e1c3b20577,0x366446980b7,0x4c5873c,0x2dd04b8079b,0x71b,0x14e410c0073,0x0,0x592017c,0x59d85d7,0x6e60c39,0xe8819cc26e04c0054c,0x2da,0x524046d,0x1492273c1ec8394,0x38f0628,0x7b5,0xe9a17ba07f80f40072,0x24143b882a8,0xc4a,0x749076a,0x204c31d034d,0x8a2,0x3ea,0xe15,0x31a860500ff,0x18b429084838027]

private def p4 : Array ℕ := #[0x1dd8387,0x2da80ef,0x38e842306b3,0x3520194801c,0x54788ed,0x304427e84c2,0x52585a6,0x1680198,0x11781d4,0x48a04e9,0x2e3037004dc,0x0,0x5958341,0xee4,0x1a382f8441c0835,0x34a81c5,0x6f382cb,0x3bd0684,0x60f0831,0xbc7,0x4d007d7,0x28a,0x5ee87ca,0x74104ae,0xdde11601f0c1450156,0x3db0020,0xe7517d42abc4ff07d8,0x2d7030d834e,0x0,0x51908f7,0x6820c2a0eac1c5024f,0x4ad05a5,0x8d1,0x386466982b2,0xa76,0x3af860000fa,0x22d015d81f4,0x75b82ab,0x98c,0x17142e004d8065e,0xb17,0x3a987398cd80cae0e641220118,0x314012c,0x12be216019c032a,0x8d4,0x8ef0cc814a41ee03a9,0x0,0x6ab89d0,0x7570790,0xd50,0x1db42bb01ea017c,0x6a604f7,0x0,0x264c27803ea,0x49c068f,0x6f883ab,0xb4e12621c881d5026f,0x406,0x1b480d8,0x5d70385,0x8ed047e08b808200d1,0x4d3,0xcaa,0x1b9a2b7c398034e]

private def p5 : Array ℕ := #[0x131811d8100,0x1b8c33b814181ad,0x5c507d1,0x17082a14524056d,0x3a306c4,0x70b0566,0x342838d,0x324,0x318c34000c7,0x71c03b2,0x16f02a082c38389,0x19bc1c942840070,0x0,0x29d04e001d1,0x1b7224744540318,0x4f7,0x2ae8174,0x65782f9,0x357c4238559,0x2c20380,0xdd1,0xad,0x17f827f80f2,0x12b40e840fd813e,0x448013d,0x0,0x9ff,0xfa,0x35784590051,0x5fb85f2,0xcf812e,0x0,0x281c32585d3,0x6928397,0x32d04cc,0x2c7,0x42800de,0x1dee281818a00ff,0x670,0x9d71096123822e0417,0xaf1,0x3ba80d1,0x4eb,0x0,0x4d501cd,0x18162b403ac015f,0x0,0x18082b244928489,0xe480d3,0xb94,0x55182f8,0x30902ef00c5,0x581076f,0x35083fd,0x33585430768,0x372c4e382ca,0x0,0x4d680ea,0xcc2,0x265c42e056b,0x1dca36a861581ee,0x0,0x62e0763,0x6d700b7]

private def p6 : Array ℕ := #[0xe6e,0x0,0xc1f11701f6c35005b9,0x49d,0x1a702e4,0xce3,0x6508058,0xf48049,0xc87,0x298c32e836a,0x31c459b0441,0x57,0x1a782c9c49483db,0x0,0x104416b00e8,0x5c206a5,0x4dc,0x2ad4500897a,0x698,0xec0,0x73d,0x34bc12a811a,0x254c39686c7,0xcb5,0x3b7449b839b,0x2b582678275,0x71808f1,0x38046018438,0x58880d7,0x2e640a98131,0x2e082dd8146,0x2e483db03a3,0x161a29e82eb009f,0x0,0x0,0x78b,0x53602ad,0x68d0c2d,0xbc3,0x5ca01b7,0x2e103d48270,0x13bc1e681a7,0x3acc3978712,0x124a20bc19a0136,0x1ce62d7821680db,0x0,0x7698391,0x0,0x150019301610187,0xd4d,0x301452e07690ce615b41c680c3,0x35182c38050,0x1c4,0x74e84ed,0x0,0x397837504e6,0x3e4832d,0x39645d4863d,0xdb017fe2c243070410,0x5b10685,0x0,0x68a8c43,0x39f,0x6ad0127]

private def p7 : Array ℕ := #[0x0,0x1a6c290c4a683e3,0xad2,0x13c80c6,0xc7e17b62d6440a87c7,0x1e3,0x335044304dc,0x607,0x2b0c48b841e,0x1b001920126,0x1ff43d780bd,0x1bee19641b5827e,0x2afc2c60451,0x41506e0,0x7f8033,0x6920907,0x35e825f,0xdac,0x2a98501,0x3ad47198ca5,0xaa0,0x0,0x6da,0x72486f8,0x319c61a899a0f421ca012b0157,0x2a244558397,0x33a85d788aa,0xc35,0x0,0x13b8229,0x245034f,0x35745e30539,0x128015a,0x6ab07db,0xee3,0x125824581b30294,0x0,0x58f8381,0x5eb0a8c,0x14f627202b300cc,0x5c28246,0x0,0x2dbc302022c,0x0,0x158618bc1928028,0x6e00ae9138e1d903148284,0x6718114,0x0,0x890,0xcc5,0x17e01a20320054d,0x33fc66a02a0,0x92d,0x2c9c55e895d,0x328832b03a6,0x33ec2900474,0x822,0x506,0x2d0c3290442,0x49b,0x6e1851a,0x0,0x34c043f850e,0x706]

private def p8 : Array ℕ := #[0x563,0x22e839d0356,0xde,0x39c460386d9,0x73f,0x3e38102,0x74e,0x3a7,0x53e0534,0x0,0x6d88cdd18f02e085618775,0x6d80170,0xc11,0x5ac80cc,0x146027804960418,0x72a,0x5ca01c0,0x6d782f9,0x0,0x742013a,0x79a0bc0129419a0122,0x6ae81ca,0x4230153,0x35584d7080e,0x29604c80241,0x367427e8350,0xcc8,0x77584f6,0x48782b2,0xc06116820ac379053d,0xecd,0x0,0x0,0x1c4a2b642db8354,0x198418582e60414,0x0,0xad9,0x99d,0x6440c72,0x1448214,0x7d7,0x160c1d342df02c0,0x2de8428,0x5f4862f,0x72f0a7c,0x86c,0xb90130811280cd,0x930,0x32e,0x401,0x0,0x6d980d0,0x29480408031,0x6d70d3509fa11980480046,0x6668563,0x32d455b8553,0xeb31bc031785fa8898,0x3e184d5,0x121223fc241846d,0x22a412b807c,0x1d2c2fc85a30038,0x11441b6827983a7,0x1ab8258436f00a9,0x2e643298049]

private def p9 : Array ℕ := #[0x55702e6,0x3630042,0x29881d50020,0x6960cda,0x2dcc2b7052e,0x0,0x0,0x0,0x162820a03d78313,0x747,0x9f4119014c409500ad,0x3b3042e0129,0x71e0d15,0xd8f,0x1b7424b4191813d,0x362048c066c,0x4fa85dc,0x29783d8,0x55e80cd,0x528,0x19f40d58195,0x4da,0x1d461f1c37d025d,0x183226642f684c5,0x38405540689,0x1744287c202010c,0x629888d,0xffc1f7014f,0xaf,0x801068408780b70108,0xd4717e4297416b0246,0x289845b02bb,0x40486b2,0x834,0x2738392,0xe611a4c12ec23781dc,0x7da,0x4ea0537,0x18180ff,0x6c100f7,0x3a9467c8ae2,0x91c,0x19922d8836c8069,0x522,0x65787e5,0x171c1ce80bc,0x2ca8165,0x339c54307dd,0xb59,0x3e082ca,0xe81,0x789,0x3ac84bd84d3,0x35803d9,0x2a603108046,0x5b78254,0x785,0x230009a,0x238,0x247c40b055c,0x27a0396,0x347826a,0x358055b8461,0x38cc394825f]

private def p10 : Array ℕ := #[0x184426b8041,0x0,0x500,0x3d685d3,0x9f1,0x2b2447d8077,0x268c39905dc,0xc5,0x17c,0x28904d6,0x2b604408746,0x6748995,0x5688115,0x0,0x998069,0x366,0x109,0x68e,0xb2d,0x6f78da5,0x0,0x2a5,0x307410e00f6,0x0,0x29884508864,0xdb216b628804048056,0xd97,0x189,0x5db00e9,0x267817d81c0,0x640,0x1b42326c354066b,0xd7f,0xa61,0x2a8,0x77f070c,0x1c301e0016b0108,0x3bdc52d86a2,0x66b0c3f,0x1a782dec59f069e,0x999,0x34e8697,0x42,0x18b81d0c16f011a,0xc78153e21541418128,0x8bd,0x982,0x1e0,0x1a7630bc20c023f,0x33a,0x69e0122,0x2dd051c87f9,0xd35,0xef816981c60215007b,0x4bc04dc,0xedd,0x26a811c,0x7570393,0xe0e,0x6b68c4c,0x2e5c4e1026e,0x98d,0x18382d70284,0x185e245828c81ac]

private def p11 : Array ℕ := #[0x11cc19b8197,0x629,0x5d88207,0x3ec807f,0x38983820268,0x39584c207b6,0xcb3,0x0,0x10c0192,0x0,0x4ab8469,0x1938152008600ac,0x6338928,0x222c444018f,0x2cc04fb86c6,0x238843c,0x54a06b0,0x7458088,0x40506a9,0x542,0x325037005a5,0x4ba0059,0x253,0x69909fd,0x0,0x724,0x11641c3019b,0x421019d,0x6248b65,0x60f052e,0xe6816ec122821e025e,0x6db0d6e18f6262841f00c0,0x305,0x1df013f,0xaa3,0x1db02c082ab041b,0x19fe31380450008,0x6560280,0x0,0x0,0x17922cfc4ff03ee,0xf341ccc22c81cc,0x3a6c23b80ba,0x0,0x3720404019e,0x716,0x73402bb,0x5df,0x2a4834c0360,0xe6d,0x10601bd42bb02b8,0x0,0x55a,0x6f9,0x25c44a90348,0x3a8c6da8bb7,0x3aa053a089e,0x0,0x3b6,0x22b0357,0x159810a01f9,0xe2e12c624544770383,0xa27,0x1ad8215c42103ae]

private def p12 : Array ℕ := #[0x68c8b3f,0x850,0x95e,0x50c,0x14881e9c33704b9,0x20382cc,0x53f001f,0x34c,0x50,0xbc1,0x14f418c414f8088,0x348,0x30f4351826f,0x0,0x20a010d0190,0xe191a8831383a98555,0xe04,0x2ba02ff002c,0x2d1,0x71c0d1e19fa2a043c984e4,0x77d,0x0,0x73d8458,0x5ab04be,0x74d8e85,0xb9,0x0,0x97d,0x63b,0x14b8240427a031e,0x13c,0x40a0661,0x23603ff005d,0x6ef07af,0x30ac3df04a9,0x5bb,0x78,0x66305f2,0x3bc47310c0311641ddc1e903cb,0x1c4034c01f7,0x0,0x5e7887f,0x704072d,0x0,0x1a7811b,0x142821ec20b0035,0xdf4,0x379c56c0031,0x6a406c3,0x62e0c4c12e012b4018801b,0x14700db,0x0,0x63a8858,0x76e8a410d581a941ca829f,0x24343e90035,0x0,0x6c,0x50389f1,0x62808900ad,0x86b,0xadb,0x3c781a7,0x583015c,0x74f000b]

private def p13 : Array ℕ := #[0x18b231282f582f5,0x742,0x359c357840a,0x38a06e30007,0x77f0d1b,0x66f,0x832,0x785,0x27c,0x19ac1c3824c,0x3bf4538089c,0x1bce36d46190974,0x4b3,0x1bc029444740601,0x3aac1728073,0x6318c15158023142c38555,0xc6a13e822c8209,0x2b783700580,0x48c02e1,0xa18065,0x445,0x3f086a80c1604b4094811a,0x840,0x176424f02ad,0xc50,0x0,0x33d44c084a2,0x449871a,0x32d85e100e5,0x3238313,0x7778861,0x152819982958466,0x6dc0362,0x300459c8925,0x697,0x353c38580af,0x4c10157,0xcd9,0x1b5e2e3844d87a5,0x0,0x0,0x3be0479,0x27d02a7803b,0x2e3c4138408,0x24842f680f5,0x1a7e27483b78646,0x1dc436a40ca016d,0x1c36362c6170ad3,0x1db6060c06b00c1,0x971,0x4f28682,0x174421880a2,0x27dc33d85b3,0x111,0xc04,0x2ac8085,0x6458753,0x4148315,0xb01,0x309043083cf,0xb21,0x5468a48,0x36f015081ef,0x0]

private def p14 : Array ℕ := #[0x34b837e05c3099a10381a300c0,0x95c,0x11562254402855c,0x70f0cd1,0x0,0x2de00a8,0x76e804b,0xdf4159c2388252,0x0,0x6db,0x77f00e5,0x326860586a8,0x36646b381df,0x9dd,0x15ee1a7831402db,0xbb113ac245437405f4,0x71d0d67,0xc8b15be20d80be8120,0x9b3,0x2e740bb003d,0x36504408818,0x215827f,0x6e5852c,0x17561dc034c8498,0x1dd239c45020036,0x4ab8116,0x3b944bf844e,0x0,0x4870255,0x168c25b448108f4,0xe8b17de1c503428122,0x0,0x22b8151,0x5c00a2,0x39dc405062b,0x0,0x3828253,0x0,0x3a1430b84eb,0x0,0x6648a5f,0xc59,0x418,0x5a6,0x188e1cc830c01ff,0x53288c5,0x3ff01e3,0x935,0x71d,0x75101f4,0x30601f503aa,0x1a162f8c0470025,0x1f8035382ac,0x13d81f143210027,0x3b8,0x3aac0108011,0x4,0x2f30379018c,0xe44,0x192426c811b,0x3b1c5cf8666,0x56c0382,0x0,0x5d20a9e13ee20783950092]

private def p15 : Array ℕ := #[0x199c31e033f,0x38386698684,0x52f0787,0x1574260436d0197,0x38dc48e0705,0x692,0xe52120c23cc3dc0785,0x26c,0x1b6431dc2330408,0x72b,0x0,0x31ec5dc0937,0x7798112,0xa33,0x1bf435e05760a04,0xc1a128224581ac00e0,0x2904357859e,0x1ee02b00003,0x146014c01a4,0x5fe00b6,0x1d40004,0x26f03920201,0x3b202ac0154,0x21c817f,0x0,0x8cc,0xc11,0x9ad,0xd0d,0x371861c08ce,0x387c31903b1,0x3b0821d,0x1992185030504ad,0x45787f2,0xff81f0,0x129,0xdaa,0x2c48276,0x67404a4,0x0,0x5c20b22,0x942,0x6438488,0xe8a,0x5d404a3,0x607,0x427,0x2b184e408e4,0x692029c,0x76a8d9c17ce2d082d68209,0x1db,0x3c28084,0x2a804c4,0x77e,0x881,0x1c1825803ae00ff,0x6a00a76,0x1d882e0824d,0x0,0x156a22f83be800d,0xe81190614642228216,0xc1a,0x482025c,0x385c7008ab1]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<512 then (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0))) else (if n<768 then (if n<640 then (if n<576 then p8[n%64]?.getD 0 else p9[n%64]?.getD 0) else (if n<704 then p10[n%64]?.getD 0 else p11[n%64]?.getD 0)) else (if n<896 then (if n<832 then p12[n%64]?.getD 0 else p13[n%64]?.getD 0) else (if n<960 then p14[n%64]?.getD 0 else p15[n%64]?.getD 0))))

private def marked (d : ℕ) : Bool :=
  let x := d-37749658
  inBucket (x/1024+1) 7 (packed (x%1024))

private def upperSums : List ℕ := [80538740, 79652425, 78640037, 76556228, 81288885, 73348995, 80276497, 72336607, 70252798, 78309506, 70369616, 68285807, 67273419, 80871881, 78904890, 77892502, 75808693, 80541350, 72601460, 79528962, 71589072, 69505263, 81288242, 77561971, 69622081, 67538272, 66525884, 78642647, 80285109, 76558838, 68618948, 79272721, 75546450, 67606560, 65522751, 77305730, 73579459, 65639569, 63555760, 62543372, 79075491, 77670673, 71002300, 67276029, 59336139, 57252330, 56239942, 54272951, 79423964, 77456973, 76444585, 74360776, 81177242, 79093433, 71153543, 78081045, 70141155, 68057346, 79840325, 76114054, 68174164, 66090355, 65077967, 80921001, 77194730, 78837192, 75110921, 67171031, 77824804, 74098533, 66158643, 64074834, 75857813, 72131542, 64191652, 62107843, 61095455, 80510571, 77627574, 76222756, 69554383, 65828112, 57888222, 55804413, 54792025, 52825034, 80173466, 76447195, 78089657, 74363386, 66423496, 77077269, 73350998, 65411108, 63327299, 75110278, 71384007, 63444117, 61360308, 60347920, 79763036, 76880039, 75475221, 68806848, 65080577, 57140687, 55056878, 54044490, 52077499, 80292646, 75780524, 72897527, 71492709, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 77366635, 75399644, 74387256, 72303447, 79119913, 80762375, 77036104, 69096214, 79749987, 76023716, 68083826, 66000017, 77782996, 74056725, 66116835, 64033026, 63020638, 78863672, 75137401, 76779863, 73053592, 65113702, 75767475, 72041204, 64101314, 62017505, 80468857, 73800484, 70074213, 62134323, 60050514, 59038126, 78453242, 75570245, 74165427, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 78116137, 74389866, 76032328, 72306057, 64366167, 75019940, 71293669, 63353779, 61269970, 81126140, 79721322, 73052949, 69326678, 61386788, 59302979, 58290591, 77705707, 74822710, 73417892, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 78235317, 73723195, 70840198, 69435380, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 76668220, 72941949, 81252784, 74584411, 70858140, 62918250, 80240396, 73572023, 69845752, 61905862, 59822053, 79678223, 78273405, 71605032, 67878761, 59938871, 57855062, 56842674, 80769912, 76257790, 73374793, 71969975, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 76787400, 72275278, 69392281, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 76039865, 71527743, 68644746, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 76710526, 74743535, 73731147, 71647338, 78463804, 80106266, 76379995, 68440105, 79093878, 75367607, 67427717, 65343908, 77126887, 73400616, 65460726, 63376917, 62364529, 78207563, 74481292, 76123754, 72397483, 64457593, 75111366, 71385095, 63445205, 61361396, 81217566, 79812748, 73144375, 69418104, 61478214, 59394405, 58382017, 77797133, 74914136, 73509318, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 77460028, 73733757, 75376219, 71649948, 63710058, 81032204, 74363831, 70637560, 62697670, 60613861, 80470031, 79065213, 72396840, 68670569, 60730679, 58646870, 57634482, 77049598, 74166601, 72761783, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 77579208, 73067086, 70184089, 68779271, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 76012111, 72285840, 80596675, 73928302, 70202031, 62262141, 80989105, 79584287, 72915914, 69189643, 61249753, 59165944, 79022114, 77617296, 70948923, 67222652, 59282762, 57198953, 56186565, 80113803, 75601681, 72718684, 71313866, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 76131291, 71619169, 68736172, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 75383756, 70871634, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 80623155, 73954782, 70228511, 79944164, 78539346, 71870973, 68144702, 60204812, 78931776, 77526958, 70858585, 67132314, 59192424, 57108615, 79847782, 76964785, 75559967, 68891594, 65165323, 57225433, 55141624, 54129236, 78056474, 73544352, 70661355, 69256537, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 80452356, 74073962, 69561840, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 79704821, 73326427, 68814305, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 78256904, 71878510, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 74828177, 80801076, 72861186, 79788688, 71848798, 69764989, 80307726, 76581455, 78223917, 74497646, 66557756, 77211529, 73485258, 65545368, 63461559, 75244538, 71518267, 63578377, 61494568, 60482180, 76325214, 72598943, 80909778, 74241405, 70515134, 62575244, 81302208, 79897390, 73229017, 69502746, 61562856, 59479047, 79335217, 77930399, 71262026, 67535755, 59595865, 57512056, 56499668, 80426906, 75914784, 73031787, 71626969, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 75577679, 71851408, 80162243, 73493870, 69767599, 61827709, 80554673, 79149855, 72481482, 68755211, 60815321, 58731512, 78587682, 77182864, 70514491, 66788220, 58848330, 56764521, 55752133, 79679371, 75167249, 72284252, 70879434, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 75696859, 71184737, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 80798135, 74129762, 70403491, 80119144, 78714326, 72045953, 68319682, 60379792, 79106756, 77701938, 71033565, 67307294, 59367404, 57283595, 80022762, 77139765, 75734947, 69066574, 65340303, 57400413, 55316604, 54304216, 78231454, 73719332, 70836335, 69431517, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 80627336, 74248942, 69736820, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 79879801, 73501407, 68989285, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 80012323, 80145624, 78740806, 72072433, 68346162, 80944812, 78061815, 76656997, 69988624, 66262353, 58322463, 79932424, 77049427, 75644609, 68976236, 65249965, 57310075, 55226266, 77965433, 75082436, 73677618, 67009245, 63282974, 55343084, 53259275, 52246887, 76174125, 71662003, 68779006, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 78570007, 72191613, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 77822472, 71444078, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 76374555, 69996161, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 79356214, 79489515, 78084697, 71416324, 67690053, 80288703, 77405706, 76000888, 69332515, 65606244, 57666354, 79276315, 76393318, 74988500, 68320127, 64593856, 56653966, 54570157, 77309324, 74426327, 73021509, 66353136, 62626865, 54686975, 52603166, 51590778, 75518016, 71005894, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 77913898, 71535504, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 77166363, 70787969, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 80784079, 75718446, 69340052, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 78726750, 73661117, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 81010233, 73070343, 81127051, 79043242, 71103352, 78030854, 70090964, 68007155, 78549892, 74823621, 76466083, 72739812, 64799922, 75453695, 71727424, 63787534, 61703725, 80155077, 73486704, 69760433, 61820543, 59736734, 58724346, 81235753, 74567380, 70841109, 80556762, 79151944, 72483571, 68757300, 60817410, 79544374, 78139556, 71471183, 67744912, 59805022, 57721213, 80460380, 77577383, 76172565, 69504192, 65777921, 57838031, 55754222, 54741834, 78669072, 74156950, 71273953, 69869135, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 80488218, 73819845, 70093574, 79809227, 78404409, 71736036, 68009765, 60069875, 78796839, 77392021, 70723648, 66997377, 59057487, 56973678, 79712845, 76829848, 75425030, 68756657, 65030386, 57090496, 55006687, 53994299, 77921537, 73409415, 70526418, 69121600, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 80317419, 73939025, 69426903, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 80311818, 80445119, 79040301, 72371928, 68645657, 81244307, 78361310, 76956492, 70288119, 66561848, 58621958, 80231919, 77348922, 75944104, 69275731, 65549460, 57609570, 55525761, 78264928, 75381931, 73977113, 67308740, 63582469, 55642579, 53558770, 52546382, 76473620, 71961498, 69078501, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 78869502, 72491108, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 78121967, 71743573, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 78254489, 81270787, 78387790, 76982972, 70314599, 66588328, 79186978, 76303981, 74899163, 68230790, 64504519, 56564629, 78174590, 75291593, 73886775, 67218402, 63492131, 55552241, 53468432, 80719721, 76207599, 73324602, 71919784, 65251411, 61525140, 53585250, 51501441, 50489053, 80794685, 74416291, 69904169, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 76812173, 70433779, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 81130271, 76064638, 69686244, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 79682354, 74616721, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 77598380, 80614678, 77731681, 76326863, 69658490, 65932219, 78530869, 75647872, 74243054, 67574681, 63848410, 55908520, 77518481, 74635484, 73230666, 66562293, 62836022, 54896132, 52812323, 80063612, 75551490, 72668493, 71263675, 64595302, 60869031, 52929141, 50845332, 49832944, 80138576, 73760182, 69248060, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 81221697, 76156064, 69777670, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 80474162, 75408529, 69030135, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 79026245, 73960612, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 76968916, 71903283, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 75716031, 78732329, 75849332, 74444514, 67776141, 64049870, 81160642, 76648520, 73765523, 72360705, 65692332, 61966061, 54026171, 80148254, 75636132, 72753135, 71348317, 64679944, 60953673, 53013783, 50929974, 78181263, 73669141, 70786144, 69381326, 62712953, 58986682, 51046792, 48962983, 47950595, 78256227, 71877833, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 79339348, 74273715, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 78591813, 73526180, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 77143896, 72078263, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 80402643, 75086567, 70020934, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 79746534, 74430458, 69364825, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 81370368 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<37749658 ∨ 41680962≤q-156659319-u) || marked (q-156659319-u))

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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := RankAbsence.answer
