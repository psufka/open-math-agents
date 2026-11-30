import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private abbrev cap : ℕ := 78145723
private abbrev rank : ℕ := 4
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([233894097,233905680,233922515,233928217,233979777,233990557,233992348,233998195,234032525,234043204,234043255,234044360,234046141,234076071,234092282,234101525,234205486,234227392,234260203,234266960,234371467,234371525,234371576,234372000,234372572,234375305,234375363,234379553,234380371,234383180,234383518,234383713,234384336,234388588,234391738,234391847,234392271,234395825,234399537,234407480,234407939,234412066,234418518,234429148,234429206,234429630,234449419,234455369,234455420,234457647,234458306,234464229,234477626,234477821,234478360,234489732,234489783,234490612,234501496,234501588,234505848,234522599,234533807,234534231,234536635,234545583,234557998,234566565,234569149,234569258,234570305,234572987,234617651,234618558,234626830,234629481,234631353,234636952,234652014,234657132,234683311,234687465,234690513,234697624,234741434,234743215,234747243,234777532,234804991,234805042] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 61895674

private def p0 : Array ℕ := #[0x5358a478b15,0x30500c5,0x10d113b4122007f8015,0x152f29c84ffc9df0ab1100c157c15a01f5,0x4e604b409210e7210581e7800b,0x48cc88c05f4,0x14572814158c2980011,0x27ec270442807c60ea2191031684ba08de109017f025d,0x55309e11354,0x21c036285c908b8094c0b98006,0x9ba0397,0x140511100cd810181fc,0x2964312c3f30294,0x9108e5d,0xa9202b4,0x28ba1d482eb84ce,0x52708a309a8,0x2afc28f03598557,0x2a8c2c4c43403cc,0x1394260c41b8246,0x4dd440483dc,0x14b9258419c82e284be,0x7d40a2313b022c8308829b,0x25c647f87d28f04,0x100e1c9c30602b5,0x4f849eb094b,0x23a821d015f,0x28b03928424073b,0x1e,0x43404f0,0x0,0x29fc506c9fe93a625324a084af8398,0x271,0x9de8c5b,0x995046c,0x9718990,0x29c83f701ea,0x512042784c705fa0b040a88016,0x2ab221800bc0131,0x245821a42bc03dc,0x4d10509,0x75f0cbc12700e88060,0x14ba28884dec2d70499,0x183,0x51782f705a4,0x4b1c8b38098,0x94c0d1215441898064,0x7aa8160,0x9398fb5,0x8df80a7,0xa9f1495,0x0,0x11e418e622c438284f206fe0b700d98009,0x4fd88a280ff,0x5390596047e,0x20de1ce433802fa,0x3e047630c12,0x286a2d884778579,0x2120017,0x8a18b58,0x472484d0e3f,0xf1618d6231c2d28375,0x549c6e68d86086a0f00159829c,0xab4949d2256185c2290083]

private def p1 : Array ℕ := #[0x122122bc426c4e4065b,0x13b42664389865a8759,0x50703c00467,0x4f8c6ec0b2a0ece16f4254806b,0x92186b3,0xaa3144019da28c805e8048,0x189622b81ae0246,0x46a877c005f,0x165a1e4c2ed841d,0x1465289847d04ec0380,0x8d287d1,0x23c00ea,0x451c49482e1,0xa278f9b,0x4e2c3288637,0xb1c0eac1c8801b,0x2ac61844278029b,0xabf8a1b,0x63606710c3e0bec0b30100,0x153f,0x2944227c231015f,0x55a48fd0910,0x2958529490605fd,0x994926c22b02e3c4e8847f,0x49a03d7,0x9d913ae,0x510489e869e,0x13bd0b6014dc11d0098,0x553c906119a,0x141d,0x173c1c0807d,0xa218cb4109e0bf40bc00d7,0x146728be32bc24783ce,0x53308ff88af0f1017201ae8252,0xfab,0x162027e825d,0x13d8,0x295e48105d8813f,0x136626b84c7c8dd0a33,0x23d0056,0x8a28f6108b8058807300be,0x157d29464efc92708bb,0xfdc193019e829c,0x13712186175c1308161,0x4dd04778579,0x9430935114a1e0432b06310bc2135025e840b,0x23c82da845887e1,0x498c3470646,0x9308911100c1c7423902b4,0x155f2a4e17502c6818e,0x97a0ab1,0x241046300e781a3,0xde618b425e0214,0x3f0c24f8467,0x4e0c1988286,0x15151a581dfc34d0148,0x54b427a03c8,0x10a0202022901e1,0xa071205102a1a6429f82c3,0x23ba2cb42ed8502,0x38e06050b95151029c44df846d,0x8c78a22,0x49987dd831f,0xa859440223a43584340050]

private def p2 : Array ℕ := #[0x36dc68988bd,0x68c005f,0x11c122ec40147c90672,0x15630c880e0016700bf,0x55dc73d0a1b,0x473,0x81e86fc0cb816dc1208101,0x124d1f3616600af80a6,0x4b7,0x2196378c6268877,0x1459171e2ad826a015e,0x4fb09820a21,0x0,0x156f29ce434c2ae800b,0x2a7c52889f80399,0x5ef,0x12cc0d0617f029b0286,0x26c6488c71b075a0dbc12bc1b40013,0x232824d0441074a0c2217282df84bb08fc0cc00d30016,0x50b8a0f0fbc,0x20c,0x4a005f787f50d6a19a827c82a3,0x553ca211103,0x9f4836e,0xa34,0x5538a5d8cb40e2419d029881c0,0x258e123c1c101f7,0x275034502dc0242,0x291444d42df8025,0x4a6833d,0x4ac45d181cf,0xa8194f5258a47b441d02e8,0x200824702e383ca,0x2ace28c84720371,0x1570,0x1e6021a8422,0x468c6298857,0x14a41f7621f828404a7,0x26c81f382580458,0x5e9,0x26a04ba8956118b0f881dd022700e3,0xa7e0936,0xa95921418d61fd829982a4,0x3ad0501,0x0,0x2c7,0x555caa2089c,0x75d097e,0xa020229,0xabd137c25922bfc18f81ae,0xa2009e913ac1a782420328,0x55c028d04f8,0xab78c7a1578296c2b50092,0x1f2428303cc84ba,0xe24173a19101c002ce,0x14e9140420fc2580005,0x83e1073,0x4f3c42c02e1,0x0,0x7ff02a3,0x8658505,0x290e512897d02cb,0x146e1ae41a1c1888207,0x0]

private def p3 : Array ℕ := #[0x3f342ae800b,0x14a227e049348318a3811b80f1c1c5004a,0x1d7012c,0x12e2255a455888c0b1e,0x29b831e8511,0x5360a0a093411041680198022a,0x8278a64,0x270818501a5,0x740,0x50cc20c022e,0x85904e1,0x15c02b3823b,0x14e923d8339c25d8006,0x4c984628373,0x51b,0x62d05bf,0x9a6131212f624f82fb02e3,0x266,0x1204230c42d840e84a7,0x86f0b77,0x5594a9d08e40fbc155c14601e6,0x0,0x1f582a402cc,0x93f08b40ae010e001e,0x5378a1609cc,0x4c2888a10981b08327c2a18212,0xa361425200836042d0822b,0x454,0xa47921322cc419c8320927,0xa9594c526a81d402d30472,0x13bd,0x28ee472438e83a7,0x3cf,0xa12138c14b6142427b835f,0x153f25d445008320170,0x42000ec,0x460462d8306,0x146e269a3e8c33d05aa,0x2e904f6,0x4b8c2408092,0x2670492c3cc8502,0x14e8294c21d840087df0de81b74315850009160df81b3828d,0xa649404,0xa788fbb,0x221638ec2760278,0x27c0428,0x26163c844ad8409,0xf5b1ce2260c2ac00d5,0x79f0abd0ed01bd82ce804b,0x399c3438311,0xa430e4f,0x0,0xaab950f29405224940020b,0x7e50558,0x5094971096a1172150c28383c6,0x11f322e82ad839103ac,0xaa51058156828fc49a0932123621042b104ed092e113c1f003c9,0x45305058760,0x156f1384230843d81c9,0x1353222035045500180,0x50cc4ee04bd,0x26f448d87aa,0xa8784af,0x339c30f85ff0b401410277022a]

private def p4 : Array ℕ := #[0x4628373,0x29d0500c91c07e2,0x14ce26341d002308321,0x55c4a36826b,0xabf0946,0x15ee25e82d28343,0x2580207037e,0x34a858b0aa1140626504be8265,0x4d2c68904be,0x3eb051f,0x134c241219a02dc8243,0x4078499,0x47d073004a6,0x1451219a40dc2c40233,0x22b8310c55c07de0ec21a78194028c,0x927,0x1f5426b41ca016b,0xdd6157c1c8800d,0x4c8c3e10517,0x4f2c33c8632,0x4f507638b59,0x4d944e10274,0x14ba0da416882b0822c,0x50289630462,0x3f7c1eb0166,0x144a280043043fb82a5,0x1fde29342cc84fb0588093c0a1012b,0xa7290d11d801ea427b8206,0x296651589d90471,0x2370420038a,0xf03,0x2abc195432102df,0x12b625142e0852b,0x9a711db22e81ca03638351,0x3d6c33c00d5,0xa3d92da1888202424f0493,0x55c0a66066e,0x29043eac3f0028e,0x1461,0x12800a300eec1b28307,0x370042c8170,0x26802abc0b8814b,0xa0b940122d8280832f83a1,0x4b3894384d3,0x51cc76f893e,0x5354a5b918b1d92138c0e48176,0x99391b6112617142a40341,0x9619271,0x238240ac48283b3,0x150f,0x2a8c47b88db8f191d48365c6c00a470b4013d4277022a,0x8a60821,0x155f27f2434c4210560,0xa619353,0x8ee0486,0x4ecc65d014d,0x7a3049f,0x4aa8517,0x6950531,0x524c6890007,0x23da4244404025d,0x146d269823d42f38271,0xa87,0x14cd22da3d704b380ec]

private def p5 : Array ℕ := #[0x12f2206e371433f818e,0xda015521f78225028c,0x765,0x1459288e1ad420b01b4,0x0,0xc9614741aac31c02c2,0x985126e,0xa7d0387,0xa06139320f43bd0621835a,0x2188186,0x12c605d00a8410901ae,0x8ee89c4,0x236a20942ec02d3,0x233c24ac1a081d0,0x50903638206,0x3e4c2c28045,0x9f213592632210005c80a3,0x67e8208,0xa6194a91f360b380b30115,0x18b814ac11f0162,0x9250eb210ec14a41920257,0x146225703ef83d485bf,0x115b127623582c3044b,0x2950350441f0809,0x515ca19818a,0x450,0x14b2287a4cc098c809b,0x20d6221c2e3856e,0x242017bc1cb8279,0x209,0x551c7f50187,0xc45,0x9588748,0xaa78cab,0x4b0c243847c,0x83088d8,0x122d1f281c881d601f1,0x8de8b3a0e401aac2cf0587,0x3b006e2,0x53d4a5c939b,0x9c3135e19f01c302590396,0x13392220193c32402d2,0x7918d6a,0x28de4be48bd8d52129620b416d81cf,0xeac,0x242817d029882e0,0x2b00035,0x14ce2926485838203af,0x14a024be47703b785c0,0x54384de,0x12321d8c2f30270,0x5520a5c141324d247d087390d01eba25802e6040e,0x146727e819bc17c819f,0x133e,0xa100086,0x99811c4129415ec24403f8,0x14b1110c19481d38334,0x142427f84c2,0x14d1264c4c184478085,0x47d483d0c430e4811281d70104,0x14e9289618102b103f1,0x5160a239392,0x54e899b8e6f12c6099812301cb,0x506c96d0517]

private def p6 : Array ℕ := #[0x4be89560429,0x222a20901c382d2,0xa8889c2,0x14c9115a12dc1ad8247,0x0,0xf35,0x29a048988da8c8a165e26b03ae86e80bb6171023183ab,0xa8991de180c256c47406b9,0xa6d1414242a2af453b07dc,0x146827103e4c29300dd,0x962107c1ae02a40410,0x552ca88109b162c26943a786d0,0x52a468a022e,0x5418a11881a0b620ea011d803d,0x336c2b704ad,0x4ee866c,0x4a4449d8886,0x1154,0x14bc26064024487844c,0x45a87a0,0x51147d60609,0x24041e500b80135,0x52c08308876,0x4f808b60c26,0x2a8e53289ae9091,0x4e2015a,0x224643f41f80096,0x4e1896404ff,0x4ae08e10fde121c14e826e,0x2b88351,0x45ec800058f,0x53e83598208,0x3f947ca8750,0x8bd8593,0x1493,0xab014a027924c948ee0034,0x506,0x151226cc32480e780bd,0x47682e0824b,0x250022f,0x14ff21fe24c037b0423,0x41204d202a6,0x4b8850b011a,0x14e3217425984288585,0x8260172,0x299c47f06e2895c,0x2a50488c2a5844a,0xaa4862d,0x16e,0x9b68daf,0x9fe0ceb0d4c11a022f8330,0x489,0x279048788b30ec3,0x3ff82ad,0x49d025b8186,0x557ca878836,0x42d015e,0x47a02838491,0x0,0x1c9c32243ee044f,0x22b63fe87c9853c,0x28a43448367001a,0x5ae,0x12e3]

private def p7 : Array ℕ := #[0x20f01bc021d8195,0x50e08e40dce13882568392,0x33f,0x1280103e1f342d38231,0xa2f91141cf4371c430871d,0x0,0x15712340428438980bc,0x27fa4a087ed0712,0x135,0x1568,0x50085018738,0xaa38216,0x2af232082b904a2,0x122b,0x1543286c507c9a991bb,0x12302056121c13700e8,0x52c04a305ed,0x115c,0x15100fca1e982180293,0xa170170,0x30142c983f0,0x135e,0xaa815392792315022802bb,0x4da800f,0xb6e12641208202,0x4d2099e01f2,0x94204ce,0x289e50885930175,0x146428b84dc82eb0450,0x5548a1f8c31,0x538c9b41292,0x2a241ce41c78092,0x5cc,0xab9146720ce27904238492,0x392051f,0x4d8c91111b91cd6269027780f4,0x2afc4b8845a85b6,0x2ab24aac50204f909e40e9c12c81ba,0x3f8827b829c,0x10631d861fd415180f9,0x97d9242,0x0,0x14b1,0x51d82e78259,0x13fc26c047a08f2823b,0x0,0x445450709991286223043a8490,0x25f645f463203b6,0x2aa25324523076c0d9c14640bb0125,0x7238560,0x87f8f75,0x27c040ec3cd8425,0x48ac4ad88720b8e156c27e0251,0x7290dc40ecc1b60207,0x4dec42b881f,0x282a4d742e70324,0x3c1061109e010301ab029b,0x4d6,0x5360847880d090c10f015d8110,0x53e897211441a9229443f7838c,0x1fb222e832482d3,0xeae0cd8169c1c10231,0x154723da46f8831096a,0x4dcc64102ae]

private def inBucket (needle : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,v => if v=0 then false else if v%32768=needle then true else inBucket needle k (v/32768)

private def packed (n : ℕ) := (if n<256 then (if n<128 then (if n<64 then p0[n%64]?.getD 0 else p1[n%64]?.getD 0) else (if n<192 then p2[n%64]?.getD 0 else p3[n%64]?.getD 0)) else (if n<384 then (if n<320 then p4[n%64]?.getD 0 else p5[n%64]?.getD 0) else (if n<448 then p6[n%64]?.getD 0 else p7[n%64]?.getD 0)))

private def marked (d : ℕ) : Bool :=
  let x := d-41680962
  inBucket (x/512+1) 14 (packed (x%512))

private def upperSums : List ℕ := [68285807, 67273419, 67538272, 66525884, 67606560, 65522751, 65639569, 63555760, 62543372, 67276029, 59336139, 57252330, 56239942, 54272951, 68057346, 68174164, 66090355, 65077967, 67171031, 66158643, 64074834, 64191652, 62107843, 61095455, 65828112, 57888222, 55804413, 54792025, 52825034, 66423496, 65411108, 63327299, 63444117, 61360308, 60347920, 65080577, 57140687, 55056878, 54044490, 52077499, 64824336, 61098065, 53158175, 51074366, 50061978, 48094987, 41791557, 68083826, 66000017, 66116835, 64033026, 63020638, 65113702, 64101314, 62017505, 62134323, 60050514, 59038126, 67497054, 63770783, 55830893, 53747084, 52734696, 50767705, 64366167, 63353779, 61269970, 61386788, 59302979, 58290591, 66749519, 63023248, 55083358, 52999549, 51987161, 50020170, 62767007, 59040736, 51100846, 49017037, 48004649, 46037658, 39734228, 62918250, 61905862, 59822053, 67878761, 59938871, 57855062, 56842674, 65301602, 61575331, 53635441, 51551632, 50539244, 48572253, 67987463, 61319090, 57592819, 49652929, 47569120, 46556732, 44589741, 38286311, 67239928, 60571555, 56845284, 48905394, 46821585, 45809197, 43842206, 37538776, 33556264, 68440105, 67427717, 65343908, 65460726, 63376917, 62364529, 64457593, 63445205, 61361396, 61478214, 59394405, 58382017, 66840945, 63114674, 55174784, 53090975, 52078587, 50111596, 63710058, 62697670, 60613861, 60730679, 58646870, 57634482, 66093410, 62367139, 54427249, 52343440, 51331052, 49364061, 62110898, 58384627, 50444737, 48360928, 47348540, 45381549, 39078119, 62262141, 61249753, 59165944, 67222652, 59282762, 57198953, 56186565, 64645493, 60919222, 52979332, 50895523, 49883135, 47916144, 67331354, 60662981, 56936710, 48996820, 46913011, 45900623, 43933632, 37630202, 67988637, 66583819, 59915446, 56189175, 48249285, 46165476, 45153088, 43186097, 36882667, 32900155, 68144702, 60204812, 67132314, 59192424, 57108615, 65165323, 57225433, 55141624, 54129236, 62588164, 58861893, 50922003, 48838194, 47825806, 45858815, 66678843, 65274025, 58605652, 54879381, 46939491, 44855682, 43843294, 41876303, 35572873, 65931308, 64526490, 57858117, 54131846, 46191956, 44108147, 43095759, 41128768, 34825338, 30842826, 67366388, 64483391, 63078573, 56410200, 52683929, 44744039, 42660230, 41647842, 39680851, 33377421, 29394909, 28647374, 66557756, 65545368, 63461559, 63578377, 61494568, 60482180, 62575244, 61562856, 59479047, 67535755, 59595865, 57512056, 56499668, 64958596, 61232325, 53292435, 51208626, 50196238, 48229247, 61827709, 60815321, 58731512, 66788220, 58848330, 56764521, 55752133, 64211061, 60484790, 52544900, 50461091, 49448703, 47481712, 68301740, 66896922, 60228549, 56502278, 48562388, 46478579, 45466191, 43499200, 37195770, 68319682, 60379792, 67307294, 59367404, 57283595, 65340303, 57400413, 55316604, 54304216, 62763144, 59036873, 51096983, 49013174, 48000786, 46033795, 66853823, 65449005, 58780632, 55054361, 47114471, 45030662, 44018274, 42051283, 35747853, 66106288, 64701470, 58033097, 54306826, 46366936, 44283127, 43270739, 41303748, 35000318, 31017806, 68346162, 66262353, 58322463, 65249965, 57310075, 55226266, 67009245, 63282974, 55343084, 53259275, 52246887, 67374188, 60705815, 56979544, 49039654, 46955845, 45943457, 43976466, 67679491, 64796494, 63391676, 56723303, 52997032, 45057142, 42973333, 41960945, 39993954, 33690524, 66931956, 64048959, 62644141, 55975768, 52249497, 44309607, 42225798, 41213410, 39246419, 32942989, 28960477, 65484039, 62601042, 61196224, 54527851, 50801580, 42861690, 40777881, 39765493, 37798502, 31495072, 27512560, 26765025, 67690053, 65606244, 57666354, 68320127, 64593856, 56653966, 54570157, 66353136, 62626865, 54686975, 52603166, 51590778, 68122897, 66718079, 60049706, 56323435, 48383545, 46299736, 45287348, 43320357, 67023382, 64140385, 62735567, 56067194, 52340923, 44401033, 42317224, 41304836, 39337845, 33034415, 66275847, 63392850, 61988032, 55319659, 51593388, 43653498, 41569689, 40557301, 38590310, 32286880, 28304368, 64827930, 61944933, 60540115, 53871742, 50145471, 42205581, 40121772, 39109384, 37142393, 30838963, 26856451, 26108916, 67282723, 62770601, 59887604, 58482786, 51814413, 48088142, 40148252, 38064443, 37052055, 35085064, 28781634, 24799122, 24051587, 22603670, 68007155, 64799922, 63787534, 61703725, 61820543, 59736734, 58724346, 60817410, 67744912, 59805022, 57721213, 65777921, 57838031, 55754222, 54741834, 63200762, 59474491, 51534601, 49450792, 48438404, 46471413, 68009765, 60069875, 66997377, 59057487, 56973678, 65030386, 57090496, 55006687, 53994299, 62453227, 58726956, 50787066, 48703257, 47690869, 45723878, 66543906, 65139088, 58470715, 54744444, 46804554, 44720745, 43708357, 41741366, 35437936, 66561848, 58621958, 65549460, 57609570, 55525761, 67308740, 63582469, 55642579, 53558770, 52546382, 67673683, 61005310, 57279039, 49339149, 47255340, 46242952, 44275961, 67978986, 65095989, 63691171, 57022798, 53296527, 45356637, 43272828, 42260440, 40293449, 33990019, 67231451, 64348454, 62943636, 56275263, 52548992, 44609102, 42525293, 41512905, 39545914, 33242484, 29259972, 66588328, 68230790, 64504519, 56564629, 67218402, 63492131, 55552241, 53468432, 65251411, 61525140, 53585250, 51501441, 50489053, 67021172, 65616354, 58947981, 55221710, 47281820, 45198011, 44185623, 42218632, 65921657, 63038660, 61633842, 54965469, 51239198, 43299308, 41215499, 40203111, 38236120, 31932690, 65174122, 62291125, 60886307, 54217934, 50491663, 42551773, 40467964, 39455576, 37488585, 31185155, 27202643, 68238327, 63726205, 60843208, 59438390, 52770017, 49043746, 41103856, 39020047, 38007659, 36040668, 29737238, 25754726, 25007191, 65932219, 67574681, 63848410, 55908520, 66562293, 62836022, 54896132, 52812323, 64595302, 60869031, 52929141, 50845332, 49832944, 66365063, 64960245, 58291872, 54565601, 46625711, 44541902, 43529514, 41562523, 65265548, 62382551, 60977733, 54309360, 50583089, 42643199, 40559390, 39547002, 37580011, 31276581, 64518013, 61635016, 60230198, 53561825, 49835554, 41895664, 39811855, 38799467, 36832476, 30529046, 26546534, 67582218, 63070096, 60187099, 58782281, 52113908, 48387637, 40447747, 38363938, 37351550, 35384559, 29081129, 25098617, 24351082, 65524889, 61012767, 58129770, 56724952, 50056579, 46330308, 38390418, 36306609, 35294221, 33327230, 27023800, 23041288, 22293753, 20845836, 67776141, 64049870, 65692332, 61966061, 54026171, 64679944, 60953673, 53013783, 50929974, 62712953, 58986682, 51046792, 48962983, 47950595, 67365711, 64482714, 63077896, 56409523, 52683252, 44743362, 42659553, 41647165, 39680174, 67895321, 63383199, 60500202, 59095384, 52427011, 48700740, 40760850, 38677041, 37664653, 35697662, 29394232, 67147786, 62635664, 59752667, 58347849, 51679476, 47953205, 40013315, 37929506, 36917118, 34950127, 28646697, 24664185, 65699869, 61187747, 58304750, 56899932, 50231559, 46505288, 38565398, 36481589, 35469201, 33502210, 27198780, 23216268, 22468733, 63642540, 59130418, 56247421, 54842603, 48174230, 44447959, 36508069, 34424260, 33411872, 31444881, 25141451, 21158939, 20411404, 18963487, 62986431, 58474309, 55591312, 54186494, 47518121, 43791850, 35851960, 33768151, 32755763, 30788772, 24485342, 20502830, 19755295, 18307378, 16250049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_correct : upperSums = clipped upper rank 0 68462927 := by decide +kernel

private def clearQ (q : ℕ) := upperSums.all (fun u => decide (q<156659319+u ∨ q-156659319-u<41680962 ∨ 44498634≤q-156659319-u) || marked (q-156659319-u))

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
    change d≤61895674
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
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<68462927; change q≤156659319+78145723 at limit; omega,um⟩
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


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := RankAbsence.answer
