import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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

private def cheapD : Finset ℕ := (List.range' 44 7).toFinset
private def cheapU : Finset ℕ := (List.range' 51 7).toFinset

def floorD (t : List ℕ) (h : t∈(List.range 51).sublistsLen 7) :
    26470748 ≤ (t.map costDown).sum :=
  minimumList (List.range 51) List.nodup_range costDown 6233969 7 26470748 cheapD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

def floorU (t : List ℕ) (h : t∈(List.range' 51 26).sublistsLen 7) :
    43871086 ≤ (t.map costUp).sum :=
  minimumList (List.range' 51 26) List.nodup_range' costUp 10188008 7 43871086 cheapU
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t h

end RankMinimum
namespace RankAbsence
open Sparse148Arithmetic
private abbrev cap : ℕ := 78145723
private abbrev rank : ℕ := 7
private def upper : List ℕ := (List.range' 51 26).map (fun i => v i-v 50)
private def P : List ℕ := ([233894097,233905680,233922515,233928217,233979777,233990557,233992348,233998195,234032525,234043204,234043255,234044360,234046141,234076071,234092282,234101525,234205486,234227392,234260203,234266960,234371467,234371525,234371576,234372000,234372572,234375305,234375363,234379553,234380371,234383180,234383518,234383713,234384336,234388588,234391738,234391847,234392271,234395825,234399537,234407480,234407939,234412066,234418518,234429148,234429206,234429630,234449419,234455369,234455420,234457647,234458306,234464229,234477626,234477821,234478360,234489732,234489783,234490612,234501496,234501588,234505848,234522599,234533807,234534231,234536635,234545583,234557998,234566565,234569149,234569258,234570305,234572987,234617651,234618558,234626830,234629481,234631353,234636952,234652014,234657132,234683311,234687465,234690513,234697624,234741434,234743215,234747243,234777532,234804991,234805042] : List ℕ)

private def qp : P.all (fun q => decide (156659319≤q ∧ q≤156659319+cap))=true :=
  by decide +kernel

private theorem cardinality_cost (q : ℕ) (inside : q∈P) : 156659319≤q ∧ q≤156659319+cap :=
  of_decide_eq_true (List.all_eq_true.mp qp q inside)

private abbrev rowCap : ℕ := 34274637

private def costs1 : List ℕ := [0,2482181,2942989,4257627,5079448,5474534,6233969,8279194]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state1 : List ℕ := eval% AbsenceRows.run rank rowCap [1] costs1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def eq1 : AbsenceRows.run rank rowCap [1] costs1=state1 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem good1 : AbsenceRows.Exact rank rowCap state1 [8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have e := AbsenceRows.run_exact rank rowCap [1] [] costs1 (AbsenceRows.base rank rowCap)
  rw [eq1] at e
  exact e

private def costs2 : List ℕ := [10003695,10262448,10756825,10992761,12066012,12260418,12805754,13297207]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state2 : List ℕ := eval% AbsenceRows.run rank rowCap state1 costs2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def eq2 : AbsenceRows.run rank rowCap state1 costs2=state2 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem good2 : AbsenceRows.Exact rank rowCap state2 [13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have e := AbsenceRows.run_exact rank rowCap state1 [8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] costs2 (good1)
  rw [eq2] at e
  exact e

private def costs3 : List ℕ := [13596726,14006470,14371835,14484340,14982604,15070211,15310942,15454089]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state3 : List ℕ := eval% AbsenceRows.run rank rowCap state2 costs3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def eq3 : AbsenceRows.run rank rowCap state2 costs3=state3 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem good3 : AbsenceRows.Exact rank rowCap state3 [15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have e := AbsenceRows.run_exact rank rowCap state2 [13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] costs3 (good2)
  rw [eq3] at e
  exact e

private def costs4 : List ℕ := [15858661,15949866,15991860,16069063,16104440,16169153,16276599,16340282]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state4 : List ℕ := eval% AbsenceRows.run rank rowCap state3 costs4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def eq4 : AbsenceRows.run rank rowCap state3 costs4=state4 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem good4 : AbsenceRows.Exact rank rowCap state4 [16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have e := AbsenceRows.run_exact rank rowCap state3 [15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] costs4 (good3)
  rw [eq4] at e
  exact e

private def costs5 : List ℕ := [16375733,16419699,16432143,16454062,16480334,16487536,16505148,16517693]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state5 : List ℕ := eval% AbsenceRows.run rank rowCap state4 costs5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def eq5 : AbsenceRows.run rank rowCap state4 costs5=state5 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem good5 : AbsenceRows.Exact rank rowCap state5 [16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have e := AbsenceRows.run_exact rank rowCap state4 [16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] costs5 (good4)
  rw [eq5] at e
  exact e

private def costs6 : List ℕ := [16523780,16526251,16530216,16534177,16535078,16536859,16537482,16537677]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state6 : List ℕ := eval% AbsenceRows.run rank rowCap state5 costs6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def eq6 : AbsenceRows.run rank rowCap state5 costs6=state6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem good6 : AbsenceRows.Exact rank rowCap state6 [16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have e := AbsenceRows.run_exact rank rowCap state5 [16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] costs6 (good5)
  rw [eq6] at e
  exact e

private def costs7 : List ℕ := [16537906,16537964,16538015]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def state7 : List ℕ := eval% AbsenceRows.run rank rowCap state6 costs7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def eq7 : AbsenceRows.run rank rowCap state6 costs7=state7 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem good7 : AbsenceRows.Exact rank rowCap state7 [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by
  have e := AbsenceRows.run_exact rank rowCap state6 [16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] costs7 (good6)
  rw [eq7] at e
  exact e

private def bitmap : ℕ := AbsenceRows.lookup state7 rank
private def upperSums : List ℕ := clipped upper rank 0 51674976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def none : P.all (fun q => upperSums.all (fun u =>
    decide (q<156659319+u) || !(bitmap.testBit (q-156659319-u))))=true := by decide +kernel

private def downWeights : (List.range 51).map (fun i => v 50-v i)=[16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] := by decide +kernel

private theorem no_rank (q : ℕ) (hq : q∈P) :
    ¬ ∃ l ∈ (List.range 51).sublistsLen rank, ∃ h ∈ (List.range' 51 26).sublistsLen rank,
      q=156659319+(l.map (fun i => v 50-v i)).sum+(h.map (fun i => v i-v 50)).sum := by
  rintro ⟨l,hl,h,hh,eq⟩
  let d := (l.map (fun i => v 50-v i)).sum
  let u := (h.map (fun i => v i-v 50)).sum
  have total : q=156659319+d+u := eq
  have ⟨_,limit⟩ := cardinality_cost q hq
  have minD : 26470748≤d := RankMinimum.floorD l hl
  have minU : 43871086≤u := RankMinimum.floorU h hh
  have scope : d≤rowCap := by
    change d≤34274637
    change q≤156659319+78145723 at limit
    omega
  have dm : d∈sums [16538015,16537964,16537906,16537677,16537482,16536859,16535078,16534177,16530216,16526251,16523780,16517693,16505148,16487536,16480334,16454062,16432143,16419699,16375733,16340282,16276599,16169153,16104440,16069063,15991860,15949866,15858661,15454089,15310942,15070211,14982604,14484340,14371835,14006470,13596726,13297207,12805754,12260418,12066012,10992761,10756825,10262448,10003695,8279194,6233969,5474534,5079448,4257627,2942989,2482181,0] rank := by
    rw [← downWeights,sums_eq]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  have um : u∈sums upper rank := by
    rw [upper,sums_eq]
    exact List.mem_map.mpr ⟨h,hh,rfl⟩
  have candidate : u∈upperSums := by
    unfold upperSums
    exact (clipped_iff _ _ _ _ _).mpr ⟨Nat.zero_le _,by change u<51674976; change q≤156659319+78145723 at limit; omega,um⟩
  have absent := List.all_eq_true.mp (List.all_eq_true.mp none q hq) u candidate
  have nsmall : ¬ q<156659319+u := by omega
  have equality : q-156659319-u=d := by omega
  have present : bitmap.testBit d=true := (good7 rank (le_refl _) d scope).mpr dm
  rw [equality,decide_eq_false nsmall,present] at absent
  simp only [Bool.false_or,Bool.not_true] at absent
  exact Bool.noConfusion absent


theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  exact no_rank
end RankAbsence

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := RankAbsence.answer
