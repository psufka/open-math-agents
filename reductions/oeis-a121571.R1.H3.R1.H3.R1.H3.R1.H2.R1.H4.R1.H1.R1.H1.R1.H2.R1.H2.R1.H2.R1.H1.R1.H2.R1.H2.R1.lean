import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq

namespace FourthQuotientCount
open Finset

private def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

private theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

private theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

private theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

private theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount
namespace FourthQuotientCount
open Finset

private def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

private def trim (v cap : ℕ) : ℕ := if v.log2 ≤ cap then v else v % (1 <<< (cap+1))

private theorem trim_bit (v cap q : ℕ) (le : q ≤ cap) : (trim v cap).testBit q = v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, show q < cap+1 by omega]

private def newCell (cap d : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => lookup old 0
  | k+1 => if d ≤ cap then lookup old (k+1) ||| ((trim (lookup old k) (cap-d)) <<< d)
            else lookup old (k+1)

private def advance (C H d : ℕ) (old : List ℕ) : List ℕ :=
  (List.range (C+1)).map (newCell H d old)

private def ExactRows (w : ℕ → ℕ) (P : Finset ℕ) (C H : ℕ) (old : List ℕ) : Prop :=
  ∀ k q, k ≤ C → q ≤ H → ((lookup old k).testBit q = true ↔ Reach w P k q)

private theorem start_exact (w : ℕ → ℕ) (C H : ℕ) : ExactRows w ∅ C H [1] := by
  intro k q _ _
  cases k with
  | zero => simp [lookup,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k =>
    simp only [lookup, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨s,sub,sz,_⟩
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz

private theorem advance_exact {w : ℕ → ℕ} {P : Finset ℕ} {C H p : ℕ} {old : List ℕ}
    (prev : ExactRows w P C H old) (fresh : p ∉ P) :
    ExactRows w (insert p P) C H (advance C H (w p) old) := by
  intro k q cardBound qBound
  have idx : k < C+1 := by omega
  have get : lookup (advance C H (w p) old) k = newCell H (w p) old k := by
    simp [advance, lookup, List.getElem?_range idx]
  rw [get]
  cases k with
  | zero =>
    change ((lookup old 0).testBit q = true ↔ _)
    rw [prev 0 q (Nat.zero_le _) qBound,empty_card,empty_card]
  | succ k =>
    rw [reach_step fresh]
    by_cases fits : w p ≤ H
    · simp only [newCell, if_pos fits, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      rw [prev (k+1) q cardBound qBound]
      by_cases reached : w p ≤ q
      · have smaller : q-w p ≤ H-w p := by omega
        rw [trim_bit _ _ _ smaller,prev k (q-w p) (by omega) (by omega)]
      · simp [reached]
    · have under : ¬ w p ≤ q := by omega
      simp [newCell, fits, under, prev (k+1) q cardBound qBound]

/-- Force each quotient bitmap to a numeral before reusing it in several rows. -/
private def strictRows {α : Type} : List ℕ → (List ℕ → α) → α
  | [], done => done []
  | v::tail, done => match v with
    | 0 => strictRows tail (fun rest => done (0::rest))
    | pred+1 => strictRows tail (fun rest => done ((pred+1)::rest))

private theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

private def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

private theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

private def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

private theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount


namespace FourthPop

private def recMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 4294967296 * recMask n + 1

private def digitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digitCount n (x >>> 32) + if x.testBit 0 then 1 else 0

private def fastMask (n : ℕ) : ℕ := ((1 <<< (32*n))-1) / 4294967295

private theorem recMask_id (n : ℕ) : 4294967295 * recMask n + 1 = 4294967296 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recMask, pow_succ, ← ih]; omega

private theorem fastMask_eq (n : ℕ) : fastMask n = recMask n := by
  have p : (2:ℕ)^(32*n) = 4294967296^n := by rw [pow_mul]; rfl
  rw [fastMask,Nat.shiftLeft_eq,one_mul,p,← recMask_id]
  omega

private theorem digitCount_le (n x : ℕ) : digitCount n x ≤ n := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih => have bound := ih (x>>>32); rw [digitCount]; split <;> omega

set_option maxRecDepth 3000 in
private theorem column (n x : ℕ) (lim : n < 4294967295) :
    (x &&& recMask n) % 4294967295 = digitCount n x := by
  induction n generalizing x with
  | zero => simp [digitCount,recMask]
  | succ n ih =>
    let q := (x >>> 32) &&& recMask n
    let d := if x.testBit 0 then 1 else 0
    have mod0 : (x &&& recMask (n+1))%2^32 = d := by
      rw [Nat.and_mod_two_pow]
      have h : recMask (n+1) % 2^32 = 1 := by rw [recMask]; change (4294967296*recMask n+1)%4294967296=1; omega
      rw [h,Nat.and_one_is_mod]
      dsimp [d]; rw [Nat.testBit_zero]; split <;> simp_all
    have div0 : (x &&& recMask (n+1))/2^32 = q := by
      rw [Nat.and_div_two_pow]
      have h : recMask (n+1) / 2^32 = recMask n := by rw [recMask]; change (4294967296*recMask n+1)/4294967296=recMask n; omega
      rw [h,← Nat.shiftRight_eq_div_pow]
    have decomp := Nat.div_add_mod (x &&& recMask (n+1)) (2^32)
    rw [mod0,div0] at decomp
    have equiv : (x &&& recMask (n+1)) % 4294967295 = (q+d)%4294967295 := by
      have repr : (x &&& recMask (n+1)) = q+d+4294967295*q := by omega
      rw [repr,Nat.add_mul_mod_self_left]
    have iq : q%4294967295 = digitCount n (x>>>32) := ih _ (by omega)
    have dl : d ≤ 1 := by dsimp [d]; split <;> omega
    have dsmall : d%4294967295 = d := Nat.mod_eq_of_lt (by omega)
    have val := digitCount_le n (x>>>32)
    rw [equiv,Nat.add_mod,iq,dsmall,Nat.mod_eq_of_lt (by omega)]
    rfl

private def fastCount (n x : ℕ) : ℕ :=
  let mask := fastMask n
  ∑ i ∈ Finset.range 32, ((x >>> i) &&& mask) % 4294967295

private theorem digitSum (n x : ℕ) :
    ∑ i ∈ Finset.range 32, digitCount n (x >>> i) =
    ∑ j ∈ Finset.range (32*n), (if x.testBit j then 1 else 0 : ℕ) := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih =>
    have s (i : ℕ) : (x>>>i)>>>32 = (x>>>32)>>>i := by rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm i 32]
    simp only [digitCount,s,Finset.sum_add_distrib, Nat.testBit_shiftRight,Nat.add_zero,ih]
    have size : 32*(n+1)=32+32*n := by omega
    rw [size, Finset.sum_range_add, Nat.add_comm]

private theorem fastCount_spec (n x : ℕ) (lim : n < 4294967295) :
    fastCount n x = ∑ q ∈ Finset.range (32*n), (if x.testBit q then 1 else 0 : ℕ) := by
  simp only [fastCount,fastMask_eq,column n _ lim]
  exact digitSum n x

end FourthPop


namespace FourthAssembly
open Finset

private def missing (v len : ℕ) : ℕ := (v % (1 <<< len)) ^^^ ((1 <<< len)-1)

private theorem bit_missing (v len i : ℕ) : (missing v len).testBit i =
    (decide (i<len) && !(v.testBit i)) := by
  simp only [missing,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : i<len <;> cases v.testBit i <;> simp [h]

private theorem missing_count (v l n : ℕ) (enough : l ≤ 32*n) (small:n<4294967295) :
    FourthPop.fastCount n (missing v l) = ((range l).filter (fun i => v.testBit i=false)).card := by
  rw [FourthPop.fastCount_spec n _ small]
  calc
    _ = ∑ i ∈ range l, (if (missing v l).testBit i then 1 else 0 : ℕ) := by
      symm
      apply Finset.sum_subset (range_mono enough)
      intro i _ notMember
      have hi : ¬i<l := by simpa using notMember
      simp [bit_missing,hi]
    _ = ∑ i ∈ range l, (if v.testBit i=false then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      cases h : v.testBit i <;> simp [bit_missing,mem_range.mp hi,h]
    _ = _ := by simp


end FourthAssembly
namespace FourthNative

private def sumN (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

private def countBits (n x : Nat) : Nat :=
  let m := ((1 <<< (32*n))-1)/4294967295
  sumN 32 (fun i => ((x >>> i) &&& m) % 4294967295)

private def missing (v l : Nat) := (v % (1 <<< l)) ^^^ ((1 <<< l)-1)


private theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem bits_eq (n x : ℕ) : countBits n x=FourthPop.fastCount n x := by
  simp [countBits,FourthPop.fastCount,FourthPop.fastMask,sumN_eq]


end FourthNative
namespace FourthPaged

universe u

private def forceNat {β : Type u} (x : Nat) (cont : Nat → β) : β :=
  match x with | 0 => cont 0 | n+1 => cont (n+1)


private def strictSum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x::xs, acc => forceNat (acc+f x) (fun value => strictSum f xs value)


@[simp] private theorem forceNat_eq {β : Type u} (x : ℕ) (cont : ℕ → β) : forceNat x cont = cont x := by
  cases x <;> rfl



private theorem strictSum_eq (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
    strictSum f xs acc = acc+(xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp [strictSum]
  | cons x xs ih => simp [strictSum,ih,Nat.add_assoc]




private def denseCell (w : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => FourthQuotientCount.lookup old 0
  | k+1 => FourthQuotientCount.lookup old (k+1) ||| (FourthQuotientCount.lookup old k <<< w)

private def denseUp (C w : ℕ) (old : List ℕ) := (List.range (C+1)).map (denseCell w old)

private def dense (C : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => denseUp C w (dense C ws)


private def limited (C H : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => FourthQuotientCount.advance C H w (limited C H ws)

private theorem dense_limited (C H : ℕ) (ws : List ℕ) (k q : ℕ) (hk:k ≤ C) (hq:q ≤ H) :
    (FourthQuotientCount.lookup (dense C ws) k).testBit q =
    (FourthQuotientCount.lookup (limited C H ws) k).testBit q := by
  induction ws generalizing k q with
  | nil => rfl
  | cons w ws ih =>
    have index : k < C+1 := by omega
    have pgVal : FourthQuotientCount.lookup (dense C (w::ws)) k = denseCell w (dense C ws) k := by
      simp [dense,denseUp,FourthQuotientCount.lookup,List.getElem?_range index]
    have dVal : FourthQuotientCount.lookup (limited C H (w::ws)) k = FourthQuotientCount.newCell H w (limited C H ws) k := by
      simp [limited,FourthQuotientCount.advance,FourthQuotientCount.lookup,List.getElem?_range index]
    rw [pgVal,dVal]
    cases k with
    | zero => exact ih 0 q (by omega) hq
    | succ k =>
      change (FourthQuotientCount.lookup (dense C ws) (k+1) ||| (FourthQuotientCount.lookup (dense C ws) k <<< w)).testBit q = _
      have same := ih (k+1) q hk hq
      by_cases good : w ≤ H
      · simp only [FourthQuotientCount.newCell,if_pos good,Nat.testBit_lor,Nat.testBit_shiftLeft,same]
        by_cases le : w ≤ q
        · have below : q-w  ≤  H-w := by omega
          rw [FourthQuotientCount.trim_bit _ _ _ below,ih k (q-w) (by omega) (by omega)]
        · simp [le]
      · have below : ¬ w ≤ q := by omega
        simp [FourthQuotientCount.newCell,good,Nat.testBit_shiftLeft,below,same]


end FourthPaged


namespace FourthWindow

private structure Window where
  offset : Nat
  bits : Nat

private def empty : Window := ⟨0,0⟩
private def expanded (x : Window) := x.bits <<< x.offset

private def trim (x n : Nat) : Nat := if x >>> n = 0 then x else x % (1 <<< n)

private def crop (x : Window) (hi : Nat) : Window := ⟨x.offset, trim x.bits (hi-x.offset)⟩

private def shift (x : Window) (w : Nat) : Window := ⟨x.offset+w,x.bits⟩

private def union (x y : Window) : Window :=
  if x.bits=0 then y else if y.bits=0 then x else
  let lo := min x.offset y.offset
  ⟨lo,(x.bits <<< (x.offset-lo)) ||| (y.bits <<< (y.offset-lo))⟩

private def row (xs : List Window) (k : Nat) := xs[k]?.getD empty
private def limit (xs : List Nat) (k : Nat) := xs[k]?.getD 0

private def before (C w : Nat) (after : List Nat) :=
  (List.range (C+1)).map fun k => max (limit after k) (limit after (k+1)-w)

private def next (w : Nat) (old : List Window) (after : List Nat) : Nat → Window
  | 0 => crop (row old 0) (limit after 0)
  | k+1 =>
    let hi := limit after (k+1)
    union (crop (row old (k+1)) hi) (crop (shift (row old k) w) hi)

private def run (C : Nat) : List Nat → List Nat → List Window
  | [], _ => [⟨0,1⟩]
  | w::ws, after =>
    let old := run C ws (before C w after)
    (List.range (C+1)).map (next w old after)

private def need (n k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,z)::xs => if j=k then max (n-z) (need n k xs) else need n k xs

private def needs (n C : Nat) (opts : List (Nat × Nat)) := (List.range (C+1)).map fun k => need n k opts

private def merged (pg : List Window) : List (Nat × Nat) → Window
  | [] => empty
  | (k,z)::xs => union (shift (row pg k) z) (merged pg xs)

private def missingCount (w : Window) (n : Nat) :=
  let l := n-w.offset
  min n w.offset + FourthNative.countBits ((l+31)/32) (FourthNative.missing w.bits l)

private def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  let pg := run C ws (needs n C opts)
  missingCount (merged pg opts) n

private def forceNats {β : Type} : List Nat → List Nat → (List Nat → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x (fun v => forceNats xs (v::acc) cont)

private def forceWindows {β : Type} : List Window → List Window → (List Window → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x.offset (fun lo => FourthPaged.forceNat x.bits
      (fun bits => forceWindows xs (⟨lo,bits⟩::acc) cont))

private def strictRun {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, cont => cont [⟨0,1⟩]
  | w::ws, after, cont =>
    forceNats (before C w after) [] (fun prev => strictRun C ws prev (fun old =>
      forceWindows ((List.range (C+1)).map (next w old after)) [] cont))

private def strictCount (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => strictRun C ws after
    (fun pg => forceWindows [merged pg opts] [] (fun xs => missingCount (row xs 0) n)))

private def picks (r : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,e)::xs =>
    if (k+e)%240 = r then (k,(k+e)/240)::picks r xs else picks r xs

private def lower (infty : Nat) (xs : List Nat) (k : Nat) := xs[k]?.getD infty

private def lowerNext (infty C w : Nat) (xs : List Nat) := (List.range (C+1)).map fun k =>
  match k with
  | 0 => lower infty xs 0
  | i+1 => min (lower infty xs (i+1)) (lower infty xs i + w)

private def lowers (infty C : Nat) : List Nat → List Nat
  | [] => [0]
  | w::ws => lowerNext infty C w (lowers infty C ws)

end FourthWindow


namespace FourthWindow

@[simp] private theorem expand_empty : expanded empty = 0 := rfl
@[simp] private theorem expand_shift (x : Window) (w : ℕ) : expanded (shift x w) = expanded x <<< w := by
  simp [expanded,shift,Nat.shiftLeft_add]

@[simp] private theorem expand_union (x y : Window) : expanded (union x y) = expanded x ||| expanded y := by
  by_cases zeroX : x.bits=0
  · simp [union,zeroX,expanded]
  by_cases zeroY : y.bits=0
  · simp [union,zeroX,zeroY,expanded]
  simp only [union,zeroX,zeroY,if_false,expanded,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add]
  have a : x.offset - min x.offset y.offset + min x.offset y.offset = x.offset := Nat.sub_add_cancel (min_le_left ..)
  have b : y.offset - min x.offset y.offset + min x.offset y.offset = y.offset := Nat.sub_add_cancel (min_le_right ..)
  rw [a,b]

private theorem trim_bit (x n q : ℕ) (h : q < n) : (trim x n).testBit q = x.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,h]

private theorem crop_bit (x : Window) (n q : ℕ) (h : q < n) : (expanded (crop x n)).testBit q = (expanded x).testBit q := by
  simp only [expanded,crop,Nat.testBit_shiftLeft]
  by_cases b : x.offset ≤ q
  · simp [b, trim_bit x.bits (n-x.offset) (q-x.offset) (by omega)]
  · simp [b]

private theorem before_get (c w : ℕ) (after : List ℕ) (k : ℕ) (hk : k ≤ c) :
    limit (before c w after) k = max (limit after k) (limit after (k+1)-w) := by
  have h : k < c+1 := by omega
  simp [limit,before,List.getElem?_range h]

private theorem run_correct (c d : ℕ) (ws : List ℕ) (after : List ℕ) (k q : ℕ)
    (cd : c ≤ d) (hk : k ≤ c) (hq : q < limit after k) :
    (expanded (row (run c ws after) k)).testBit q = (FourthQuotientCount.lookup (FourthPaged.dense d ws) k).testBit q := by
  induction ws generalizing after k q with
  | nil => cases k <;> simp [run, FourthPaged.dense, row, FourthQuotientCount.lookup,expanded,empty]
  | cons w ws ih =>
    have h1 : k < c+1 := by omega
    have h2 : k < d+1 := by omega
    have old := ih (before c w after) k q hk (by rw [before_get _ _ _ _ hk]; omega)
    simp only [run,row,List.getElem?_map,List.getElem?_range h1,Option.map_some,Option.getD_some,
      FourthPaged.dense,FourthPaged.denseUp,FourthQuotientCount.lookup,List.getElem?_range h2]
    cases k with
    | zero =>
      change (expanded (crop _ _)).testBit q = _
      rw [crop_bit _ _ _ hq]
      exact old
    | succ k =>
      rw [next,expand_union, Nat.testBit_lor, crop_bit _ _ _ hq, crop_bit _ _ _ hq, expand_shift]
      change _ = (FourthQuotientCount.lookup (FourthPaged.dense d ws) (k+1) ||| FourthQuotientCount.lookup (FourthPaged.dense d ws) k <<< w).testBit q
      rw [Nat.testBit_lor,old,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
      by_cases bound : w ≤ q
      · have hk' : k ≤ c := by omega
        have hq' : q-w < limit (before c w after) k := by rw [before_get _ _ _ _ hk'];omega
        simp [bound,ih _ k (q-w) hk' hq']
      · simp [bound]

end FourthWindow


namespace FourthWindow

private theorem forceNats_eq {β : Type} (xs acc : List ℕ) (cont : List ℕ → β) :
    forceNats xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceNats]
  | cons x xs ih => simp [forceNats,ih,List.append_assoc]

private theorem forceWindows_eq {β : Type} (xs acc : List Window) (cont : List Window → β) :
    forceWindows xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceWindows]
  | cons x xs ih => simp [forceWindows,ih,List.append_assoc]

private theorem strictRun_eq {β : Type} (C : ℕ) (ws : List ℕ) (after : List ℕ) (cont : List Window → β) :
    strictRun C ws after cont = cont (run C ws after) := by
  induction ws generalizing after cont with
  | nil => rfl
  | cons w ws ih => simp [strictRun,run,forceNats_eq,forceWindows_eq,ih]

private theorem strictCount_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) :
    strictCount n c ws opts = count n c ws opts := by
  simp [strictCount,count,forceNats_eq,strictRun_eq,forceWindows_eq,row]

end FourthWindow


namespace FourthWinFast
open FourthWindow

private def crop {β : Type} (w : Window) (n : Nat) (ret : Window → β) : β :=
  match w with
  | ⟨lo,x⟩ =>
    if n ≤ lo then ret ⟨lo,0⟩ else
    let width := n-lo
    if x >>> width = 0 then ret ⟨lo,x⟩ else
    FourthPaged.forceNat (x &&& ((1 <<< width)-1)) (fun v => ret ⟨lo,v⟩)

private def unite {β : Type} (a b : Window) (ret : Window → β) : β :=
  match a,b with
  | ⟨s,x⟩,⟨t,y⟩ =>
    if x=0 then ret ⟨t,y⟩ else if y=0 then ret ⟨s,x⟩ else
    if s ≤ t then FourthPaged.forceNat (x ||| (y <<< (t-s))) (fun z => ret ⟨s,z⟩)
    else FourthPaged.forceNat ((x <<< (s-t)) ||| y) (fun z => ret ⟨t,z⟩)

private def cell {β : Type} (w : Nat) (old : List Window) (after : List Nat) : Nat → (Window → β) → β
  | 0, ret => crop (row old 0) (limit after 0) ret
  | k+1, ret =>
    let hi := limit after (k+1)
    crop (row old (k+1)) hi (fun x => crop (shift (row old k) w) hi (fun y => unite x y ret))

private def build {β : Type} (w : Nat) (old : List Window) (after : List Nat) : List Nat → List Window → (List Window → β) → β
  | [], acc, ret => ret acc.reverse
  | i::is, acc, ret => cell w old after i (fun a => build w old after is (a::acc) ret)

private def table {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret [⟨0,1⟩]
  | w::ws, after, ret => forceNats (before C w after) [] (fun prev => table C ws prev (fun old => build w old after (List.range (C+1)) [] ret))

private def pop (len x : Nat) :=
  FourthPaged.forceNat (FourthNative.missing x len) (fun holes =>
    FourthPaged.forceNat (((1 <<< (32*((len+31)/32)))-1)/4294967295) (fun mask =>
      FourthPaged.strictSum (fun i => ((holes >>> i) &&& mask) % 4294967295) (List.range 32) 0))

private def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => table C ws after (fun pg =>
    forceWindows [merged pg opts] [] (fun xs =>
      let a := row xs 0
      min n a.offset + pop (n-a.offset) a.bits)))

end FourthWinFast


namespace FourthWinFast
open FourthWindow

private theorem trim_zero (x : ℕ) : trim x 0 = 0 := by
  by_cases h : x=0 <;> simp [trim,h,Nat.mod_one]

@[simp] private theorem crop_eq {β : Type} (a : Window) (n : ℕ) (ret : Window → β) : crop a n ret = ret (FourthWindow.crop a n) := by
  obtain ⟨lo,x⟩ := a
  by_cases h : n ≤ lo
  · simp [crop,FourthWindow.crop,h,Nat.sub_eq_zero_of_le h,trim_zero]
  · by_cases t : x >>> (n-lo) = 0
    · simp [crop,FourthWindow.crop,trim,h,t]
    · simp [crop,FourthWindow.crop,trim,h,t,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

@[simp] private theorem unite_eq {β : Type} (a b : Window) (ret : Window → β) : unite a b ret = ret (union a b) := by
  obtain ⟨s,x⟩ := a; obtain ⟨t,y⟩ := b
  by_cases l : x=0
  · simp [unite,union,l]
  by_cases r : y=0
  · simp [unite,union,l,r]
  by_cases eq : s ≤ t
  · simp [unite,union,l,r,eq,min_eq_left eq]
  · simp [unite,union,l,r,eq,min_eq_right (by omega : t ≤ s)]

@[simp] private theorem cell_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (k : ℕ) (ret : Window → β) :
    cell w old after k ret = ret (next w old after k) := by
  cases k <;> simp [cell,next]

private theorem build_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (inds : List ℕ) (acc : List Window) (ret : List Window → β) :
    build w old after inds acc ret = ret (acc.reverse ++ inds.map (next w old after)) := by
  induction inds generalizing acc with
  | nil => simp [build]
  | cons i is ih => simp [build,ih,List.append_assoc]

private theorem table_eq {β : Type} (c : ℕ) (ws after : List ℕ) (ret : List Window → β) :
    table c ws after ret = ret (run c ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [table,run,forceNats_eq,ih,build_eq]

private theorem pop_eq (l x : ℕ) : pop l x = FourthNative.countBits ((l+31)/32) (FourthNative.missing x l) := by
  simp [pop,FourthNative.countBits,FourthNative.sumN,FourthPaged.strictSum_eq]

private theorem count_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) : count n c ws opts = FourthWindow.strictCount n c ws opts := by
  simp [count,FourthWindow.strictCount_eq,FourthWindow.count,forceNats_eq,table_eq,forceWindows_eq,row,pop_eq,missingCount]

end FourthWinFast

namespace FourthWindow
open Finset

private def rawMerge (v : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,z)::xs => (v k <<< z) ||| rawMerge v xs

private theorem need_member (n k z : ℕ) (opts : List (ℕ × ℕ)) (mem : (k,z) ∈ opts) : n-z ≤ need n k opts := by
  induction opts with
  | nil => simp at mem
  | cons o os ih =>
    obtain ⟨j,e⟩ := o
    simp only [List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | mem
    · simp [need]
    · by_cases h : j=k <;> simp [need,h,ih mem]

private theorem need_get (n c k : ℕ) (opts : List (ℕ × ℕ)) (hc : k ≤ c) : limit (needs n c opts) k = need n k opts := by
  have h : k < c+1 := by omega
  simp [limit,needs,List.getElem?_range h]

private theorem merged_bit (pg : List Window) (v : ℕ → ℕ) (opts : List (ℕ × ℕ)) (n q : ℕ) (bound : q < n)
    (ok : ∀ k z, (k,z) ∈ opts → ∀ t, t < n-z → (expanded (row pg k)).testBit t = (v k).testBit t) :
    (expanded (merged pg opts)).testBit q = (rawMerge v opts).testBit q := by
  induction opts with
  | nil => simp [merged,rawMerge]
  | cons o os ih =>
    obtain ⟨k,z⟩ := o
    have tail := ih (fun a b hab => ok a b (List.mem_cons_of_mem _ hab))
    simp only [merged,rawMerge,expand_union,expand_shift,Nat.testBit_lor,Nat.testBit_shiftLeft,tail]
    by_cases inside : z ≤ q
    · have lt : q-z < n-z := by omega
      simp [inside,ok k z (by simp) (q-z) lt]
    · simp [inside]

private theorem run_merged (c d n q : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (bound : q < n) (cd : c ≤ d)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) :
    (expanded (merged (run c ws (needs n c opts)) opts)).testBit q =
      (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense d ws)) opts).testBit q := by
  apply merged_bit _ _ _ n q bound
  intro k z mem t ht
  have hk := ks k z mem
  apply run_correct _ _ _ _ _ _ cd hk
  rw [need_get _ _ _ _ hk]
  exact lt_of_lt_of_le ht (need_member n k z opts mem)


private theorem missing_eq (x : Window) (n : ℕ) (small : (n+31)/32 < 4294967295) :
    missingCount x n = ∑ q ∈ range n, (if (expanded x).testBit q = false then 1 else 0 : ℕ) := by
  rw [missingCount,FourthNative.bits_eq]
  change min n x.offset + FourthPop.fastCount ((n-x.offset+31)/32) (FourthAssembly.missing x.bits (n-x.offset)) = _
  rw [FourthAssembly.missing_count _ _ _ (by omega) (by omega)]
  by_cases h : x.offset ≤ n
  · rw [min_eq_right h]
    have splitLen : n = x.offset + (n-x.offset) := by omega
    conv_rhs => rw [splitLen, Finset.sum_range_add]
    have left : (∑ q ∈ range x.offset, (if (expanded x).testBit q = false then 1 else 0 : ℕ)) = x.offset := by
      calc
        _ = ∑ _q ∈ range x.offset, (1:ℕ) := by
          apply sum_congr rfl
          intro q hq
          have lo : ¬ x.offset ≤ q := by simpa using mem_range.mp hq
          simp [expanded,Nat.testBit_shiftLeft,lo]
        _ = _ := by simp
    rw [left]
    simp [expanded,Nat.testBit_shiftLeft]
  · have h' : n ≤ x.offset := by omega
    rw [min_eq_left h',Nat.sub_eq_zero_of_le h']
    simp only [range_zero,filter_empty,card_empty,Nat.add_zero]
    symm
    calc
      _ = ∑ _q ∈ range n, (1:ℕ) := by
        apply sum_congr rfl
        intro q hq
        have v := mem_range.mp hq
        have lo : ¬ x.offset ≤ q := by omega
        simp [expanded,Nat.testBit_shiftLeft,lo]
      _ = _ := by simp


end FourthWindow



namespace FourthRep
open Finset
open Finset

private abbrev B : ℕ := 340250525752

private def primes (n : ℕ) : Finset ℕ := (range n).filter (fun p => 7 ≤ p ∧ p.Prime)
private def offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
private def weight (p : ℕ) : ℕ := p^4/240

private def BRep (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4

private def Reach (k q : ℕ) : Prop :=
  ∃ s ⊆ primes 764, s.card=k ∧ (∑ p ∈ s, weight p) = q

private theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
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

private def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
private def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


private theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

private theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

private theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

private theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

private theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

private theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

private theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

private theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

private theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

private theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

private theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

private theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

private theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

private theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

private theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
private theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

private theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

private theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

private theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

private theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

private theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

private theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

private theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

private theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

private theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

private theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

private theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

private theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

private theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

private theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

private theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
private theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

private theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

private theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

private theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

private theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

private theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

private theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

private theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

private theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

private theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

private theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

private theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

private theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

private theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

private theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

private theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
private theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

private theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

private theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

private theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

private theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide


end FourthRep

namespace FourthRep
open Finset
private theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
  have div (d : ℕ) (n1 : 1<d) (n2 : d<7) : p%d ≠ 0 := by
    intro h
    have h' := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 := div 2 (by decide) (by decide)
  have h3 := div 3 (by decide) (by decide)
  have h5 := div 5 (by decide) (by decide)
  have tbl : ∀ u ∈ range 240, u%2≠0 → u%3≠0 → u%5≠0 → u^4%240=1 := by decide +kernel
  have t := tbl (p%240) (mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega) (by omega)
  rw [← Nat.pow_mod] at t
  unfold weight
  omega


end FourthRep

namespace FourthRep
open Finset
private theorem count_as_sum (n : ℕ) : (primes n).card = ∑ p ∈ range n, countVal p := by
  simp [countVal,primes]

private theorem powers_as_sum (n : ℕ) : (∑ p ∈ primes n, p^4) = ∑ p ∈ range n, powVal p := by
  simp [powVal,primes,sum_filter]

private theorem prime_weight_at (n p : ℕ) (h : p ∈ primes n) : p^4=240*weight p+1 := by
  have hp : 7 ≤ p ∧ p.Prime := (mem_filter.mp h).2
  exact large_weight hp.2 hp.1

private theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  exact ⟨(count_as_sum 402).trans front402.1,(powers_as_sum 402).trans front402.2,
    prime_weight_at 764,by decide +kernel⟩

end FourthRep

namespace FourthRep
open Finset
private theorem bounded_card {s : Finset ℕ} (hp : s ⊆ primes 764) (bound : (∑ p ∈ s,p^4) ≤ B) :
    s.card ≤ 75 := by
  have bval : B=340250525752 := rfl
  by_contra bad
  have card : (primes 402).card ≤ s.card := by rw [facts.1]; omega
  have small : ∀ p ∈ primes 402, p^4 ≤ 401^4 := by
    intro p h
    have lt := mem_range.mp (mem_filter.mp h).1
    exact Nat.pow_le_pow_left (by omega) 4
  have big : ∀ p ∈ s\primes 402, 401^4 ≤ p^4 := by
    intro p h
    have hm := mem_sdiff.mp h
    have hbig := (mem_filter.mp (hp hm.1)).2
    have lim : ¬ p < 402 := fun lt => hm.2 (mem_filter.mpr ⟨mem_range.mpr lt,hbig⟩)
    exact Nat.pow_le_pow_left (by omega) 4
  have low := minimum_sum (primes 402) s (fun p => p^4) (401^4) small big card
  rw [facts.2.1] at low
  omega


end FourthRep

namespace FourthRep
open Finset
private theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


end FourthRep

namespace FourthRep
open Finset
private theorem rep_iff {m : ℕ} (leB : m ≤ B) : BRep m ↔
    ∃ e ∈ offsets, ∃ k ≤ 75, ∃ q ≤ B/240, 240*q+k+e=m ∧ Reach k q := by
  have bval : B=340250525752 := rfl
  constructor
  · rintro ⟨s,hprime,htotal⟩
    let t := s.filter (fun p => 7 ≤ p)
    have ts : t ⊆ s := filter_subset _ _
    have valid : t ⊆ primes 764 := by
      intro p hp
      have h := mem_filter.mp hp
      have powBound : p^4 ≤ ∑ j ∈ s,j^4 := single_le_sum (f:=fun j : ℕ => j^4) (fun j _ => Nat.zero_le _) h.1
      have pBound : p < 764 := by
        by_contra bad
        have high := Nat.pow_le_pow_left (show 764 ≤ p by omega) 4
        omega
      exact mem_filter.mpr ⟨mem_range.mpr pBound,h.2,hprime p h.1⟩
    have minor : s\t ⊆ ({2,3,5}:Finset ℕ) := by
      intro p hp
      have h := mem_sdiff.mp hp
      have hpr := hprime p h.1
      have low : p < 7 := by
        by_contra notLow
        exact h.2 (mem_filter.mpr ⟨h.1,by omega⟩)
      have check : ∀ p ∈ range 7, p.Prime → p ∈ ({2,3,5}:Finset ℕ) := by decide
      exact check p (mem_range.mpr low) hpr
    let e := ∑ p ∈s\t,p^4
    have he : e ∈ offsets := by
      rw [← facts.2.2.2]
      exact mem_image.mpr ⟨s\t,mem_powerset.mpr minor,rfl⟩
    have sep := sum_sdiff (f:=fun p : ℕ => p^4) ts
    have low : (∑ p ∈t,p^4) ≤B := by omega
    have w := sum_weights valid
    refine ⟨e,he,t.card,bounded_card valid low,∑ p ∈ t,weight p,?_,?_,t,valid,rfl,rfl⟩
    · omega
    · dsimp [e]; omega
  · rintro ⟨e,he,k,hk,q,hq,hm,t,sub,n,sw⟩
    rw [← facts.2.2.2] at he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    have minor := mem_powerset.mp hs
    have dis : Disjoint t s := by
      rw [Finset.disjoint_left]
      intro p ht hs
      have high := (mem_filter.mp (sub ht)).2.1
      have low := minor hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at low
      omega
    have issmall : ∀ p ∈ ({2,3,5}:Finset ℕ), p.Prime := by decide
    refine ⟨t∪s, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp (sub h)).2.2
      · exact issmall p (minor h)
    · rw [sum_union dis, sum_weights sub,sw,n]; exact hm.symm


end FourthRep


namespace FourthQuotientCount.DAG.Audit.Data
private def primes : Array ℕ := #[7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]
private def atPrime (i : ℕ) := primes[i]?.getD 0
private def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data




namespace FourthWindowCheckpoint
open FourthWindow

private abbrev Saved := List (Nat × Nat)
private def pack (rows : List Window) : Saved := rows.map fun a => (a.offset,a.bits)
private def unpack (rows : Saved) : List Window := rows.map fun a => ⟨a.1,a.2⟩
private def seed : Saved := [(0,1)]

private def fronts (c : Nat) : List Nat → List Nat → List Nat
  | [], after => after
  | w::ws, after => fronts c ws (before c w after)

private def runFrom (c : Nat) (old : List Window) : List Nat → List Nat → List Window
  | [], _ => old
  | w::ws, after => (List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)

private def strictFrom {β : Type} (c : Nat) (old : List Window) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret old
  | w::ws, after, ret => forceNats (before c w after) [] (fun pre => strictFrom c old ws pre (fun tbl =>
      FourthWinFast.build w tbl after (List.range (c+1)) [] ret))

private def advance (c : Nat) (old : Saved) (ws after : List Nat) : Saved :=
  strictFrom c (unpack old) ws after pack

private def finish (n : Nat) (s : Saved) (opts : List (Nat × Nat)) : Nat :=
  FourthWindow.forceWindows [merged (unpack s) opts] [] (fun out =>
    let a := row out 0
    min n a.offset + FourthWinFast.pop (n-a.offset) a.bits)

end FourthWindowCheckpoint


namespace FourthWindowCheckpoint
open FourthWindow

@[simp] private theorem unpack_pack (xs : List Window) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp only [pack,unpack,List.map_cons,List.cons.injEq,true_and] at ih ⊢; exact ih

private theorem strictFrom_eq {β : Type} (c : ℕ) (old : List Window) (ws after : List ℕ) (ret : List Window → β) :
    strictFrom c old ws after ret = ret (runFrom c old ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [strictFrom,runFrom,forceNats_eq,ih,FourthWinFast.build_eq]

private theorem append_run (c : ℕ) (more prev after : List ℕ) :
    run c (more ++ prev) after = runFrom c (run c prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w more ih => simp only [List.cons_append,run,runFrom,fronts,ih]

private theorem join (c : ℕ) (prev more before after : List ℕ) (old : Saved)
    (prior : old = pack (run c prev before)) (bounds : fronts c more after = before) :
    advance c old more after = pack (run c (more ++ prev) after) := by
  rw [advance,strictFrom_eq,prior,unpack_pack,append_run,bounds]

private theorem complete (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (s : Saved)
    (last : s = pack (run c ws (needs n c opts))) :
    FourthWindow.strictCount n c ws opts = finish n s opts := by
  rw [last,strictCount_eq]
  simp [finish,unpack_pack,forceWindows_eq,FourthWinFast.pop_eq,count,row,missingCount]

end FourthWindowCheckpoint


namespace FourthExchange
open Finset FourthQuotientCount

private theorem exchange_cost {w : ℕ → ℕ} {v : ℕ} {a b : Finset ℕ}
    (size : a.card = b.card) (low : ∀ p ∈ a, w p ≤ v) (high : ∀ p ∈ b, v ≤ w p) :
    (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) + (∑ p ∈ b, (w p-v)) = ∑ p ∈ b, w p := by
  have left : (∑ p ∈ a, w p) + (∑ p ∈ a, (v-w p)) = a.card*v := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _p ∈ a, v := sum_congr rfl (fun p hp => by have := low p hp; omega)
      _ = _ := by simp
  rw [left,size]
  calc
    b.card*v + (∑ p ∈ b, (w p-v)) = (∑ _p ∈ b, v)+(∑ p ∈ b,(w p-v)) := by simp
    _ = ∑ p ∈ b, (v+(w p-v)) := sum_add_distrib.symm
    _ = _ := sum_congr rfl (fun p hp => by have := high p hp; omega)

private theorem parts {w : ℕ → ℕ} {L H a b : Finset ℕ} (sep : Disjoint L H)
    (left : a ⊆ L) (right : b ⊆ H) :
    ((L\a)∪b).card+a.card=L.card+b.card ∧
    (∑ p ∈ (L\a)∪b, w p) + (∑ p ∈ a, w p) = (∑ p ∈ L, w p) + (∑ p ∈ b, w p) := by
  have dis : Disjoint (L\a) b := sep.mono sdiff_subset right
  have ca := card_sdiff_add_card_eq_card left
  have wt := sum_sdiff (f:=w) left
  rw [card_union_of_disjoint dis, sum_union dis]
  omega

/-- Starting with the whole lower prime set, a set of the same size removes
and adds equal numbers of primes. All costs relative to the pivot are nonnegative. -/
private theorem reach_iff_swaps (w : ℕ → ℕ) (v : ℕ) (L H : Finset ℕ) (sep : Disjoint L H)
    (low : ∀ p ∈ L, w p ≤ v) (high : ∀ p ∈ H, v ≤ w p) (q : ℕ) :
    Reach w (L∪H) L.card q ↔
      ∃ a ⊆ L, ∃ b ⊆ H, a.card=b.card ∧
        q = (∑ p ∈ L,w p) + (∑ p ∈ a,(v-w p)) + (∑ p ∈ b,(w p-v)) := by
  constructor
  · rintro ⟨s,sub,card,total⟩
    let a := L\s
    let b := s\L
    have la : a ⊆ L := sdiff_subset
    have hb : b ⊆ H := by
      intro p hp
      exact (mem_union.mp (sub (mem_sdiff.mp hp).1)).resolve_left (mem_sdiff.mp hp).2
    have rebuild : (L\a)∪b=s := by
      ext p
      by_cases pl : p∈L <;> simp [a,b,pl]
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    rw [rebuild,card] at cs
    rw [rebuild,total] at ts
    have eq_count : a.card=b.card := by omega
    have cost := exchange_cost eq_count (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    exact ⟨a,la,b,hb,eq_count,by omega⟩
  · rintro ⟨a,la,b,hb,size,hq⟩
    obtain ⟨cs,ts⟩ := parts (w:=w) sep la hb
    have cost := exchange_cost size (fun p hp => low p (la hp)) (fun p hp => high p (hb hp))
    refine ⟨(L\a)∪b,?_,by omega,by omega⟩
    exact union_subset_union sdiff_subset hb

end FourthExchange


namespace FourthExchange.Limits
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data

private def low (k : ℕ) := range k
private def high (k : ℕ) := range 132 \ low k
private def pivot (k : ℕ) := weight (k-1)
private def down (k i : ℕ) := pivot k-weight i
private def up (k i : ℕ) := weight i-pivot k
private def initial (k : ℕ) := ∑ i ∈ low k, weight i

/-- The cheapest `c+1` omissions and additions bound the price of any larger exchange. -/
private def cheapLow (k c : ℕ) := low k \ range (k-(c+1))
private def cheapHigh (k c : ℕ) := range (k+(c+1)) \ low k

private def checkBounds (k c cap : ℕ) : Bool :=
  let l := cheapLow k c
  let h := cheapHigh k c
  let lc := down k (k-(c+1))
  let hc := up k (k+c)
  decide (k ≤ 132 ∧ (∀ i ∈ low k, weight i ≤ pivot k) ∧
    (∀ i ∈ high k, pivot k ≤ weight i) ∧ l.card = c+1 ∧ h.card = c+1 ∧
    (∀ i ∈ l, down k i ≤ lc) ∧ (∀ i ∈ low k \ l, lc ≤ down k i) ∧
    (∀ i ∈ h, up k i ≤ hc) ∧ (∀ i ∈ high k \ h, hc ≤ up k i) ∧
    cap < initial k + (∑ i ∈ l, down k i) + (∑ i ∈ h, up k i))

private theorem bounded (k c cap q : ℕ) (checked : checkBounds k c cap=true) (bound : q ≤ cap) :
    Reach weight (range 132) k q ↔
      ∃ a ⊆ low k, ∃ b ⊆ high k, a.card=b.card ∧ b.card ≤ c ∧
        q = initial k + (∑ i ∈ a, down k i) + (∑ i ∈ b, up k i) := by
  unfold checkBounds at checked
  obtain ⟨kr,small,large,cl,ch,ll,lr,hl,hr,limit⟩ := of_decide_eq_true checked
  have whole : low k ∪ high k=range 132 := Finset.union_sdiff_of_subset (range_mono kr)
  have sep : Disjoint (low k) (high k) := by
    exact disjoint_left.mpr fun _ h hm => (mem_sdiff.mp hm).2 h
  have eq := FourthExchange.reach_iff_swaps weight (pivot k) (low k) (high k) sep small large q
  rw [whole,show (low k).card=k by simp [low]] at eq
  constructor
  · intro hit
    obtain ⟨a,al,b,bh,same,tot⟩ := eq.mp hit
    refine ⟨a,al,b,bh,same,?_,tot⟩
    by_contra! tooMany
    have alen : (cheapLow k c).card ≤ a.card := by omega
    have blen : (cheapHigh k c).card ≤ b.card := by omega
    have costA := FourthRep.minimum_sum (cheapLow k c) a (down k) _ ll
      (fun i hi => lr i (mem_sdiff.mpr ⟨al (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) alen
    have costB := FourthRep.minimum_sum (cheapHigh k c) b (up k) _ hl
      (fun i hi => hr i (mem_sdiff.mpr ⟨bh (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)) blen
    change q=initial k+(∑ i ∈ a,down k i)+(∑ i ∈ b,up k i) at tot
    omega
  · rintro ⟨a,al,b,bh,same,_,tot⟩
    exact eq.mpr ⟨a,al,b,bh,same,tot⟩

end FourthExchange.Limits


namespace FourthExchange.Balanced
open Finset FourthQuotientCount

/-- An omitted low prime advances an index which initially equals the cap
minus the number of selected high primes. Equal counts end at the cap. -/
private def Mix (down up : ℕ → ℕ) (P H : Finset ℕ) (c j q : ℕ) : Prop :=
  ∃ a ⊆ P, ∃ b ⊆ H, b.card ≤ c ∧ c+a.card=j+b.card ∧
    (∑ i ∈ a, down i)+(∑ i ∈ b, up i)=q

private theorem initial {down up : ℕ → ℕ} {H : Finset ℕ} {c j q : ℕ} (le : j ≤ c) :
    Mix down up ∅ H c j q ↔ Reach up H (c-j) q := by
  constructor
  · rintro ⟨a,sub,b,bh,_,balance,wt⟩
    have ha : a=∅ := subset_empty.mp sub
    subst a
    simp only [card_empty,add_zero,sum_empty,zero_add] at balance wt
    exact ⟨b,bh,by omega,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,by simp,b,bh,by omega,by simp;omega,by simpa using wt⟩

private theorem zero {down up : ℕ → ℕ} {P H : Finset ℕ} {c q : ℕ} :
    Mix down up P H c 0 q ↔ Reach up H c q := by
  constructor
  · rintro ⟨a,_,b,bh,le,balance,wt⟩
    have ha : a=∅ := card_eq_zero.mp (by omega)
    subst a
    simp only [card_empty,add_zero,zero_add,sum_empty] at balance wt
    exact ⟨b,bh,balance.symm,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,empty_subset _,b,bh,by omega,by simpa using size.symm,by simpa using wt⟩

private theorem step {down up : ℕ → ℕ} {P H : Finset ℕ} {p c j q : ℕ} (fresh : p ∉ P) :
    Mix down up (insert p P) H c (j+1) q ↔
       Mix down up P H c (j+1) q ∨ (down p ≤ q ∧ Mix down up P H c j (q-down p)) := by
  constructor
  · rintro ⟨a,sub,b,bh,cap,size,wt⟩
    by_cases used : p ∈ a
    · have cost := add_sum_erase a down used
      have card := card_erase_of_mem used
      have positive : 0 < a.card := card_pos.mpr ⟨p,used⟩
      right
      refine ⟨by omega,a.erase p,?_,b,bh,cap,by omega,by omega⟩
      intro i hi
      obtain ⟨different,member⟩ := mem_erase.mp hi
      exact (mem_insert.mp (sub member)).resolve_left different
    · left
      refine ⟨a,?_,b,bh,cap,size,wt⟩
      intro i hi
      exact (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi))
  · rintro (⟨a,sub,b,bh,le,card,wt⟩ | ⟨cost,a,sub,b,bh,le,card,wt⟩)
    · exact ⟨a,sub.trans (subset_insert _ _),b,bh,le,card,wt⟩
    · have absent : p ∉ a := fun h => fresh (sub h)
      refine ⟨insert p a,insert_subset_insert p sub,b,bh,le,?_,?_⟩
      · rw [card_insert_of_notMem absent];omega
      · rw [sum_insert absent];omega

private def Exact (down up : ℕ → ℕ) (P H : Finset ℕ) (c d : ℕ) (rows : List ℕ) : Prop :=
  ∀ j q, j ≤ c → q ≤ d → ((lookup rows j).testBit q=true ↔ Mix down up P H c j q)

private def reverseRows (c : ℕ) (rows : List ℕ) := (List.range (c+1)).map (fun j => lookup rows (c-j))

private theorem start {down up : ℕ → ℕ} {H : Finset ℕ} {c d : ℕ} {hi : List ℕ}
    (prev : ExactRows up H c d hi) : Exact down up ∅ H c d (reverseRows c hi) := by
  intro j q jBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (reverseRows c hi) j=lookup hi (c-j) := by
    simp [reverseRows,lookup,List.getElem?_range idx]
  rw [get,prev _ q (by omega) qBound,initial jBound]

private theorem one_step {down up : ℕ → ℕ} {P H : Finset ℕ} {c d p : ℕ} {old : List ℕ}
    (prev : Exact down up P H c d old) (fresh : p ∉ P) :
    Exact down up (insert p P) H c d (advance c d (down p) old) := by
  intro j q cardBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (advance c d (down p) old) j=newCell d (down p) old j := by
    simp [advance,lookup,List.getElem?_range idx]
  rw [get]
  cases j with
  | zero =>
    change ((lookup old 0).testBit q=true ↔ _)
    rw [prev 0 q (Nat.zero_le _) qBound,zero,zero]
  | succ j =>
    rw [step fresh]
    by_cases fits : down p ≤ d
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq]
      rw [prev (j+1) q cardBound qBound]
      by_cases reached : down p ≤ q
      · rw [trim_bit _ _ _ (show q-down p ≤ d-down p by omega),prev j (q-down p) (by omega) (by omega)]
      · simp [reached]
    · have under : ¬ down p ≤ q := by omega
      simp [newCell,fits,under,prev (j+1) q cardBound qBound]

private def runRows (w : ℕ → ℕ) (c d : ℕ) (startRows : List ℕ) : List ℕ → List ℕ
  | [] => startRows
  | p::ps => strictRows (runRows w c d startRows ps) (advance c d (w p))

private theorem high_exact (w : ℕ → ℕ) (c d : ℕ) (ps : List ℕ) (nd : ps.Nodup) :
    ExactRows w ps.toFinset c d (runRows w c d [1] ps) := by
  induction ps with
  | nil => simpa [runRows] using start_exact w c d
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply advance_exact (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

private theorem low_exact (down up : ℕ → ℕ) (H : Finset ℕ) (c d : ℕ) (hi ps : List ℕ)
    (nd : ps.Nodup) (good : ExactRows up H c d hi) :
    Exact down up ps.toFinset H c d (runRows down c d (reverseRows c hi) ps) := by
  induction ps with
  | nil => simpa [runRows] using (start (down:=down) good)
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply one_step (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

private def highList (k : ℕ) := (List.range 132).filter (fun j => decide (k ≤ j))

private theorem high_set (k : ℕ) : (highList k).toFinset=Limits.high k := by
  ext i
  simp [highList,Limits.high,Limits.low]

private def bitmap (k c cap : ℕ) : ℕ :=
  let d := cap-Limits.initial k
  let highs := runRows (Limits.up k) c d [1] (highList k)
  lookup (runRows (Limits.down k) c d (reverseRows c highs) (List.range k)) c

private theorem evaluated (k c cap q : ℕ) (checked : Limits.checkBounds k c cap=true) (bound : q ≤ cap) :
    FourthQuotientCount.Reach FourthQuotientCount.DAG.Audit.Data.weight (range 132) k q ↔
    Limits.initial k ≤ q ∧ (bitmap k c cap).testBit (q-Limits.initial k)=true := by
  let d := cap-Limits.initial k
  let hi := runRows (Limits.up k) c d [1] (highList k)
  have hgood : ExactRows (Limits.up k) (Limits.high k) c d hi := by
    rw [← high_set]
    exact high_exact _ _ _ _ (List.nodup_range.filter _)
  have good := low_exact (Limits.down k) (Limits.up k) (Limits.high k) c d hi (List.range k) List.nodup_range hgood
  have b := good c (q-Limits.initial k) (le_refl _) (Nat.sub_le_sub_right bound _)
  change ((bitmap k c cap).testBit (q-Limits.initial k)=true ↔ _) at b
  simp only [List.toFinset_range] at b
  rw [Limits.bounded k c cap q checked bound,b]
  constructor
  · rintro ⟨a,al,s,sh,same,C,sum⟩
    exact ⟨by omega,a,al,s,sh,C,by omega,by omega⟩
  · rintro ⟨lower,a,al,s,sh,C,same,sum⟩
    exact ⟨a,al,s,sh,by omega,C,by omega⟩

end FourthExchange.Balanced


namespace FourthExchange.BalancedWindows
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint

private def Corr (c d : ℕ) (table : List Window) (dense bounds : List ℕ) :=
  ∀ j q, j ≤ c → q ≤ d → q < limit bounds j →
     (expanded (row table j)).testBit q=(lookup dense j).testBit q

private theorem step (c d w : ℕ) (tab : List Window) (dense after : List ℕ)
    (prior : Corr c d tab dense (before c w after)) :
    Corr c d ((List.range (c+1)).map (next w tab after)) (FourthQuotientCount.advance c d w dense) after := by
  intro j q cj dq need
  have ix : j < c+1 := by omega
  have old := prior j q cj dq (by rw [before_get _ _ _ _ cj];omega)
  simp only [row,FourthQuotientCount.advance,lookup,List.getElem?_map,List.getElem?_range ix,Option.map_some,
    Option.getD_some]
  cases j with
  | zero =>
    rw [next,crop_bit _ _ _ need]
    exact old
  | succ j =>
    rw [next,expand_union,Nat.testBit_lor,crop_bit _ _ _ need,crop_bit _ _ _ need,expand_shift]
    by_cases fits : w ≤ d
    · simp only [newCell,if_pos fits,Nat.testBit_lor,Nat.testBit_shiftLeft,old]
      by_cases reaches : w ≤ q
      · have jr : j ≤ c := by omega
        have clip : q-w ≤ d-w := by omega
        have smaller := prior j (q-w) jr (by omega) (by rw [before_get _ _ _ _ jr];omega)
        rw [FourthQuotientCount.trim_bit _ _ _ clip,smaller]
      · simp [reaches]
    · simp [newCell,fits,Nat.testBit_shiftLeft,show ¬w ≤ q by omega,old]

private theorem propagate (cost : ℕ → ℕ) (c d : ℕ) (start : List Window) (base : List ℕ) (items after : List ℕ)
    (prior : Corr c d start base (fronts c (items.map cost) after)) :
    Corr c d (runFrom c start (items.map cost) after) (Balanced.runRows cost c d base items) after := by
  induction items generalizing after with
  | nil => exact prior
  | cons i rest ih =>
    rw [List.map_cons,runFrom,Balanced.runRows,strictRows_eq]
    exact step c d (cost i) _ _ after (ih _ prior)

private def reverseTable (c : ℕ) (tab : List Window) := (List.range (c+1)).map (fun i => row tab (c-i))
private def reverseLimits (c : ℕ) (bounds : List ℕ) := (List.range (c+1)).map (fun i => limit bounds (c-i))

private theorem reverse (c d : ℕ) (tab : List Window) (dense bounds : List ℕ)
    (checked : Corr c d tab dense (reverseLimits c bounds)) :
    Corr c d (reverseTable c tab) (Balanced.reverseRows c dense) bounds := by
  intro i q lim bound need
  have ix : i < c+1 := by omega
  have j : c-i < c+1 := by omega
  have again : c-(c-i)=i := by omega
  have same : limit (reverseLimits c bounds) (c-i)=limit bounds i := by
    simp [limit,reverseLimits,List.getElem?_range j,again]
  have w := checked (c-i) q (by omega) bound (by rwa [same])
  simpa [reverseTable,Balanced.reverseRows,row,lookup,List.getElem?_range ix] using w

private def lowWeights (k : ℕ) := (List.range k).map (Limits.down k)
private def highWeights (k : ℕ) := (Balanced.highList k).map (Limits.up k)
private def demand (k c cap : ℕ) := needs (cap-Limits.initial k+1) c [(c,0)]
private def highDemand (k c cap : ℕ) := reverseLimits c (fronts c (lowWeights k) (demand k c cap))

private def highTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (highWeights k) (highDemand k c cap)
private def table (k c cap : ℕ) := runFrom c (reverseTable c (highTable k c cap)) (lowWeights k) (demand k c cap)

private theorem correlate (k c cap : ℕ) : Corr c (cap-Limits.initial k) (table k c cap)
    (Balanced.runRows (Limits.down k) c (cap-Limits.initial k)
      (Balanced.reverseRows c (Balanced.runRows (Limits.up k) c (cap-Limits.initial k) [1] (Balanced.highList k)))
      (List.range k)) (demand k c cap) := by
  apply propagate
  apply reverse
  apply propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

private theorem captures (k c cap q : ℕ) (bound : q ≤ cap-Limits.initial k) :
    (expanded (row (table k c cap) c)).testBit q=(Balanced.bitmap k c cap).testBit q := by
  apply correlate k c cap c q (le_refl _) bound
  have ix : c < c+1 := by omega
  simp [demand,needs,limit,List.getElem?_range ix,need]
  omega

end FourthExchange.BalancedWindows

namespace FourthWindow
open Finset
private def missingSum (x n : ℕ) := ∑ q ∈ range n, (if x.testBit q=false then 1 else 0 : ℕ)
end FourthWindow

namespace SevenCount.Tally
open Finset FourthWindow

private def slice (v start len : ℕ) := (v >>> start) &&& ((1 <<< len)-1)

private theorem slice_bit (v start len i : ℕ) (hi : i<len) :
    (slice v start len).testBit i = v.testBit (start+i) := by
  simp [slice,Nat.one_shiftLeft,Nat.testBit_shiftRight,hi]

private theorem add_slice (v start len : ℕ) :
    missingSum v (start+len) = missingSum v start + missingSum (slice v start len) len := by
  unfold missingSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [slice_bit _ _ _ _ (mem_range.mp hj)]

private theorem pop_eq_sum (v len : ℕ) (small : (len+31)/32 < 4294967295) :
    FourthWinFast.pop len v = missingSum v len := by
  calc
    _ = missingCount (⟨0,v⟩ : Window) len := by
      rw [FourthWinFast.pop_eq]
      simp [missingCount]
    _ = missingSum (expanded (⟨0,v⟩ : Window)) len := FourthWindow.missing_eq _ _ small
    _ = _ := by simp [expanded]

private theorem extend {v start len a b : ℕ} (prev : missingSum v start=a)
    (ok : FourthWinFast.pop len (slice v start len)=b) (small : (len+31)/32<4294967295) :
    missingSum v (start+len)=a+b := by
  rw [add_slice,prev,←pop_eq_sum _ _ small,ok]
end SevenCount.Tally


namespace MixedRowPackage

open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint
open FourthQuotientCount.DAG.Audit.Data
open FourthExchange
open SevenCount.Tally (slice add_slice pop_eq_sum)
open scoped Classical

namespace PrimeImageBlocks
private def valid (b len : ℕ) (options : List ℕ) := (List.range len).all (fun x =>
  let p := b+x
  options.any (fun j => decide (j < 132 ∧ atPrime j=p)) || decide (p < 7 ∨ ¬p.Prime))

private theorem covers {b len p : ℕ} (options : List ℕ) (checked : valid b len options=true)
    (lo : b ≤ p) (hi : p < b+len) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, atPrime j=p := by
  have flag := List.all_eq_true.mp checked (p-b) (List.mem_range.mpr (by omega))
  rw [show b+(p-b)=p by omega] at flag
  rw [Bool.or_eq_true] at flag
  rcases flag with yes | impossible
  · obtain ⟨j,_,h⟩ := List.any_eq_true.mp yes
    obtain ⟨small,right⟩ := of_decide_eq_true h
    exact ⟨j,small,right⟩
  · rcases of_decide_eq_true impossible with less | composite
    · omega
    · exact (composite prime).elim

private theorem b0 {p : ℕ} (lo : 0 ≤ p) (hi : p < 32) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=0) (len:=32) [0,1,2,3,4,5,6,7] (by decide +kernel) lo hi large prime

private theorem b32 {p : ℕ} (lo : 32 ≤ p) (hi : p < 64) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=32) (len:=32) [8,9,10,11,12,13,14] (by decide +kernel) lo hi large prime

private theorem b64 {p : ℕ} (lo : 64 ≤ p) (hi : p < 96) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=64) (len:=32) [15,16,17,18,19,20] (by decide +kernel) lo hi large prime

private theorem b96 {p : ℕ} (lo : 96 ≤ p) (hi : p < 128) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=96) (len:=32) [21,22,23,24,25,26,27] (by decide +kernel) lo hi large prime

private theorem b128 {p : ℕ} (lo : 128 ≤ p) (hi : p < 160) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=128) (len:=32) [28,29,30,31,32,33] (by decide +kernel) lo hi large prime

private theorem b160 {p : ℕ} (lo : 160 ≤ p) (hi : p < 192) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=160) (len:=32) [34,35,36,37,38,39] (by decide +kernel) lo hi large prime

private theorem b192 {p : ℕ} (lo : 192 ≤ p) (hi : p < 224) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=192) (len:=32) [40,41,42,43,44] (by decide +kernel) lo hi large prime

private theorem b224 {p : ℕ} (lo : 224 ≤ p) (hi : p < 256) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=224) (len:=32) [45,46,47,48,49,50] (by decide +kernel) lo hi large prime

private theorem b256 {p : ℕ} (lo : 256 ≤ p) (hi : p < 288) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=256) (len:=32) [51,52,53,54,55,56,57] (by decide +kernel) lo hi large prime

private theorem b288 {p : ℕ} (lo : 288 ≤ p) (hi : p < 320) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=288) (len:=32) [58,59,60,61,62] (by decide +kernel) lo hi large prime

private theorem b320 {p : ℕ} (lo : 320 ≤ p) (hi : p < 352) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=320) (len:=32) [63,64,65,66] (by decide +kernel) lo hi large prime

private theorem b352 {p : ℕ} (lo : 352 ≤ p) (hi : p < 384) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=352) (len:=32) [67,68,69,70,71,72] (by decide +kernel) lo hi large prime

private theorem b384 {p : ℕ} (lo : 384 ≤ p) (hi : p < 416) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=384) (len:=32) [73,74,75,76] (by decide +kernel) lo hi large prime

private theorem b416 {p : ℕ} (lo : 416 ≤ p) (hi : p < 448) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=416) (len:=32) [77,78,79,80,81,82] (by decide +kernel) lo hi large prime

private theorem b448 {p : ℕ} (lo : 448 ≤ p) (hi : p < 480) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=448) (len:=32) [83,84,85,86,87,88] (by decide +kernel) lo hi large prime

private theorem b480 {p : ℕ} (lo : 480 ≤ p) (hi : p < 512) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=480) (len:=32) [89,90,91,92,93] (by decide +kernel) lo hi large prime

private theorem b512 {p : ℕ} (lo : 512 ≤ p) (hi : p < 544) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=512) (len:=32) [94,95,96] (by decide +kernel) lo hi large prime

private theorem b544 {p : ℕ} (lo : 544 ≤ p) (hi : p < 576) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=544) (len:=32) [97,98,99,100,101] (by decide +kernel) lo hi large prime

private theorem b576 {p : ℕ} (lo : 576 ≤ p) (hi : p < 608) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=576) (len:=32) [102,103,104,105,106,107] (by decide +kernel) lo hi large prime

private theorem b608 {p : ℕ} (lo : 608 ≤ p) (hi : p < 640) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=608) (len:=32) [108,109,110,111] (by decide +kernel) lo hi large prime

private theorem b640 {p : ℕ} (lo : 640 ≤ p) (hi : p < 672) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=640) (len:=32) [112,113,114,115,116,117] (by decide +kernel) lo hi large prime

private theorem b672 {p : ℕ} (lo : 672 ≤ p) (hi : p < 704) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=672) (len:=32) [118,119,120,121,122] (by decide +kernel) lo hi large prime

private theorem b704 {p : ℕ} (lo : 704 ≤ p) (hi : p < 736) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=704) (len:=32) [123,124,125,126] (by decide +kernel) lo hi large prime

private theorem b736 {p : ℕ} (lo : 736 ≤ p) (hi : p < 764) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=736) (len:=28) [127,128,129,130,131] (by decide +kernel) lo hi large prime

private theorem cover : FourthRep.primes 764 ⊆ (range 132).image atPrime := by
  intro p hp
  obtain ⟨bound,large,prime⟩ := mem_filter.mp hp
  have lim := mem_range.mp bound
  suffices existsHere : ∃ j < 132, atPrime j=p by
    obtain ⟨j,hi,eq⟩ := existsHere
    exact mem_image.mpr ⟨j,mem_range.mpr hi,eq⟩
  by_cases h0 : p < 32
  · exact PrimeImageBlocks.b0 (by omega) h0 large prime
  by_cases h32 : p < 64
  · exact PrimeImageBlocks.b32 (by omega) h32 large prime
  by_cases h64 : p < 96
  · exact PrimeImageBlocks.b64 (by omega) h64 large prime
  by_cases h96 : p < 128
  · exact PrimeImageBlocks.b96 (by omega) h96 large prime
  by_cases h128 : p < 160
  · exact PrimeImageBlocks.b128 (by omega) h128 large prime
  by_cases h160 : p < 192
  · exact PrimeImageBlocks.b160 (by omega) h160 large prime
  by_cases h192 : p < 224
  · exact PrimeImageBlocks.b192 (by omega) h192 large prime
  by_cases h224 : p < 256
  · exact PrimeImageBlocks.b224 (by omega) h224 large prime
  by_cases h256 : p < 288
  · exact PrimeImageBlocks.b256 (by omega) h256 large prime
  by_cases h288 : p < 320
  · exact PrimeImageBlocks.b288 (by omega) h288 large prime
  by_cases h320 : p < 352
  · exact PrimeImageBlocks.b320 (by omega) h320 large prime
  by_cases h352 : p < 384
  · exact PrimeImageBlocks.b352 (by omega) h352 large prime
  by_cases h384 : p < 416
  · exact PrimeImageBlocks.b384 (by omega) h384 large prime
  by_cases h416 : p < 448
  · exact PrimeImageBlocks.b416 (by omega) h416 large prime
  by_cases h448 : p < 480
  · exact PrimeImageBlocks.b448 (by omega) h448 large prime
  by_cases h480 : p < 512
  · exact PrimeImageBlocks.b480 (by omega) h480 large prime
  by_cases h512 : p < 544
  · exact PrimeImageBlocks.b512 (by omega) h512 large prime
  by_cases h544 : p < 576
  · exact PrimeImageBlocks.b544 (by omega) h544 large prime
  by_cases h576 : p < 608
  · exact PrimeImageBlocks.b576 (by omega) h576 large prime
  by_cases h608 : p < 640
  · exact PrimeImageBlocks.b608 (by omega) h608 large prime
  by_cases h640 : p < 672
  · exact PrimeImageBlocks.b640 (by omega) h640 large prime
  by_cases h672 : p < 704
  · exact PrimeImageBlocks.b672 (by omega) h672 large prime
  by_cases h704 : p < 736
  · exact PrimeImageBlocks.b704 (by omega) h704 large prime
  exact PrimeImageBlocks.b736 (by omega) lim large prime

end PrimeImageBlocks

private theorem primeImageGood0 :
    ∀ i ∈ range 12,
      atPrime (0+i) < 764 ∧ 7 ≤ atPrime (0+i) ∧ (atPrime (0+i)).Prime := by
  decide +kernel

private theorem primeImageGood12 :
    ∀ i ∈ range 12,
      atPrime (12+i) < 764 ∧ 7 ≤ atPrime (12+i) ∧ (atPrime (12+i)).Prime := by
  decide +kernel

private theorem primeImageGood24 :
    ∀ i ∈ range 12,
      atPrime (24+i) < 764 ∧ 7 ≤ atPrime (24+i) ∧ (atPrime (24+i)).Prime := by
  decide +kernel

private theorem primeImageGood36 :
    ∀ i ∈ range 12,
      atPrime (36+i) < 764 ∧ 7 ≤ atPrime (36+i) ∧ (atPrime (36+i)).Prime := by
  decide +kernel

private theorem primeImageGood48 :
    ∀ i ∈ range 12,
      atPrime (48+i) < 764 ∧ 7 ≤ atPrime (48+i) ∧ (atPrime (48+i)).Prime := by
  decide +kernel

private theorem primeImageGood60 :
    ∀ i ∈ range 12,
      atPrime (60+i) < 764 ∧ 7 ≤ atPrime (60+i) ∧ (atPrime (60+i)).Prime := by
  decide +kernel

private theorem primeImageGood72 :
    ∀ i ∈ range 12,
      atPrime (72+i) < 764 ∧ 7 ≤ atPrime (72+i) ∧ (atPrime (72+i)).Prime := by
  decide +kernel

private theorem primeImageGood84 :
    ∀ i ∈ range 12,
      atPrime (84+i) < 764 ∧ 7 ≤ atPrime (84+i) ∧ (atPrime (84+i)).Prime := by
  decide +kernel

private theorem primeImageGood96 :
    ∀ i ∈ range 12,
      atPrime (96+i) < 764 ∧ 7 ≤ atPrime (96+i) ∧ (atPrime (96+i)).Prime := by
  decide +kernel

private theorem primeImageGood108 :
    ∀ i ∈ range 12,
      atPrime (108+i) < 764 ∧ 7 ≤ atPrime (108+i) ∧ (atPrime (108+i)).Prime := by
  decide +kernel

private theorem primeImageGood120 :
    ∀ i ∈ range 12,
      atPrime (120+i) < 764 ∧ 7 ≤ atPrime (120+i) ∧ (atPrime (120+i)).Prime := by
  decide +kernel

private theorem primeImageGood (i : ℕ) (hi : i < 132) :
    atPrime i < 764 ∧ 7 ≤ atPrime i ∧ (atPrime i).Prime := by
  by_cases next0 : i < 12
  · have h := primeImageGood0 (i-0) (mem_range.mpr (by omega))
    rwa [show 0+(i-0)=i by omega] at h
  by_cases next12 : i < 24
  · have h := primeImageGood12 (i-12) (mem_range.mpr (by omega))
    rwa [show 12+(i-12)=i by omega] at h
  by_cases next24 : i < 36
  · have h := primeImageGood24 (i-24) (mem_range.mpr (by omega))
    rwa [show 24+(i-24)=i by omega] at h
  by_cases next36 : i < 48
  · have h := primeImageGood36 (i-36) (mem_range.mpr (by omega))
    rwa [show 36+(i-36)=i by omega] at h
  by_cases next48 : i < 60
  · have h := primeImageGood48 (i-48) (mem_range.mpr (by omega))
    rwa [show 48+(i-48)=i by omega] at h
  by_cases next60 : i < 72
  · have h := primeImageGood60 (i-60) (mem_range.mpr (by omega))
    rwa [show 60+(i-60)=i by omega] at h
  by_cases next72 : i < 84
  · have h := primeImageGood72 (i-72) (mem_range.mpr (by omega))
    rwa [show 72+(i-72)=i by omega] at h
  by_cases next84 : i < 96
  · have h := primeImageGood84 (i-84) (mem_range.mpr (by omega))
    rwa [show 84+(i-84)=i by omega] at h
  by_cases next96 : i < 108
  · have h := primeImageGood96 (i-96) (mem_range.mpr (by omega))
    rwa [show 96+(i-96)=i by omega] at h
  by_cases next108 : i < 120
  · have h := primeImageGood108 (i-108) (mem_range.mpr (by omega))
    rwa [show 108+(i-108)=i by omega] at h
  have h := primeImageGood120 (i-120) (mem_range.mpr (by omega))
  rwa [show 120+(i-120)=i by omega] at h

private theorem prime_image :
    (range 132).image atPrime = FourthRep.primes 764 := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨bound, large, prime⟩ := primeImageGood i (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr bound, large, prime⟩
  · intro hp
    exact PrimeImageBlocks.cover hp

private theorem prime_index_injective : Set.InjOn atPrime (↑(range 132) : Set ℕ) := by
  have checked : (List.range 131).all (fun j => decide (atPrime j < atPrime (j+1))) = true := by
    decide +kernel
  have increasing : StrictMono (fun j : Fin 132 => atPrime j.val) :=
    Fin.strictMono_iff_lt_succ.mpr fun j =>
      of_decide_eq_true (List.all_eq_true.mp checked j.val (List.mem_range.mpr j.isLt))
  intro i hi j hj same
  have eq : (⟨i,mem_range.mp hi⟩ : Fin 132) = ⟨j,mem_range.mp hj⟩ := increasing.injective same
  exact congrArg Fin.val eq

set_option maxRecDepth 20000 in
private theorem index_iff (k q : ℕ) :
    FourthRep.Reach k q ↔ Reach weight (range 132) k q := by
  constructor
  · rintro ⟨s,sub,count,total⟩
    let t := (range 132).filter (fun i => atPrime i ∈ s)
    have within : t ⊆ range 132 := filter_subset _ _
    have image : t.image atPrime = s := by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        have inImage : p ∈ (range 132).image atPrime := by rw [prime_image]; exact sub hp
        obtain ⟨idx, idxRange, idxEq⟩ := Finset.mem_image.mp inImage
        have inS : atPrime idx ∈ s := idxEq.symm ▸ hp
        have idxT : idx ∈ t := Finset.mem_filter.mpr
          (show idx ∈ range 132 ∧ atPrime idx ∈ s from ⟨idxRange,inS⟩)
        exact Finset.mem_image.mpr ⟨idx,idxT,idxEq⟩
    have inj : Set.InjOn atPrime ↑t :=
      fun _ hi _ hj eq => prime_index_injective (within hi) (within hj) eq
    rw [← image,card_image_of_injOn inj] at count
    rw [← image,sum_image (by intro i hi j hj eq; exact inj hi hj eq)] at total
    exact ⟨t,within,count,total⟩
  · rintro ⟨s,sub,count,total⟩
    have inj : Set.InjOn atPrime ↑s :=
      fun _ hi _ hj eq => prime_index_injective (sub hi) (sub hj) eq
    refine ⟨s.image atPrime, ?_, ?_, ?_⟩
    · rw [← prime_image]
      exact image_subset_image sub
    · rwa [card_image_of_injOn inj]
    · rw [sum_image (by intro i hi j hj eq; exact inj hi hj eq)]
      exact total

private def items : List ℕ := (List.range 132).reverse

private def smallFast (k cap : ℕ) : ℕ :=
  strictFrom k [⟨0,1⟩] (items.map weight) (needs (cap+1) k [(k,0)])
    (fun out => expanded (row out k))

private theorem small_sound (k cap q : ℕ) (bound : q ≤ cap) :
    (smallFast k cap).testBit q = true ↔ FourthRep.Reach k q := by
  let after := needs (cap+1) k [(k,0)]
  have nd : items.Nodup := List.nodup_reverse.mpr List.nodup_range
  have sup : items.toFinset = range 132 := by ext; simp [items]
  have exp := Balanced.high_exact weight k cap items nd k q (le_refl _) bound
  rw [sup] at exp
  have seed : BalancedWindows.Corr k cap [⟨0,1⟩] [1] (fronts k (items.map weight) after) := by
    intro j q _ _ _
    cases j <;> simp [row,lookup,expanded,empty]
  have needed : q < limit after k := by
    change q < limit (needs (cap+1) k [(k,0)]) k
    rw [need_get _ _ _ _ (le_refl _)]
    simp [need] <;> omega
  have hit := BalancedWindows.propagate weight k cap [⟨0,1⟩] [1] items after seed
    k q (le_refl _) bound needed
  rw [smallFast, strictFrom_eq, hit, exp, index_iff]

private def highFast (k c cap : ℕ) : ℕ :=
  strictFrom c [⟨0,1⟩] (BalancedWindows.highWeights k) (BalancedWindows.highDemand k c cap)
    (fun high => forceWindows (BalancedWindows.reverseTable c high) [] (fun start =>
      strictFrom c start (BalancedWindows.lowWeights k) (BalancedWindows.demand k c cap)
        (fun out => expanded (row out c) <<< Limits.initial k)))

private theorem high_sound (k c cap q : ℕ) (bound : q ≤ cap)
    (checked : Limits.checkBounds k c cap = true) :
    (highFast k c cap).testBit q = true ↔ FourthRep.Reach k q := by
  rw [highFast,strictFrom_eq,forceWindows_eq,strictFrom_eq]
  change ((expanded (row (BalancedWindows.table k c cap) c) <<< Limits.initial k).testBit q = true) ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      BalancedWindows.captures k c cap (q-Limits.initial k) (Nat.sub_le_sub_right bound _)]
  exact ((index_iff k q).trans (Balanced.evaluated k c cap q checked bound)).symm

private def tallyPieces (v start : ℕ) : List ℕ → ℕ
  | [] => 0
  | len::rest => FourthPaged.forceNat (FourthWinFast.pop len (slice v start len)) fun a =>
      FourthPaged.forceNat (tallyPieces v (start+len) rest) fun b => a+b

private theorem tallyPieces_eq (v start : ℕ) (parts : List ℕ)
    (small : ∀ n ∈ parts, (n+31)/32 < 4294967295) :
    missingSum v (start+parts.sum) = missingSum v start + tallyPieces v start parts := by
  induction parts generalizing start with
  | nil => simp [tallyPieces]
  | cons len rest ih =>
      have checkTail : ∀ n ∈ rest, (n+31)/32 < 4294967295 :=
        fun n hn => small n (List.mem_cons_of_mem _ hn)
      have checkHead := small len List.mem_cons_self
      calc
        _ = missingSum v ((start+len)+rest.sum) := by simp [Nat.add_assoc]
        _ = missingSum v (start+len) + tallyPieces v (start+len) rest := ih _ checkTail
        _ = _ := by rw [add_slice, ← pop_eq_sum _ _ checkHead]; simp [tallyPieces,Nat.add_assoc]

end MixedRowPackage



namespace FourthWindowWitness
open FourthWindowCheckpoint

private abbrev Segment := List Nat × List Nat

private inductive Chain (c : Nat) : Saved → List Segment → Saved → Prop
  | nil (s) : Chain c s [] s
  | step {a b z : Saved} {w h : List Nat} {tail : List Segment} :
    advance c a w h = b → Chain c b tail z → Chain c a ((w,h)::tail) z

private abbrev Accepted (n c : Nat) (opts : List (Nat × Nat)) (blocks : List Segment) (ans : Nat) : Prop :=
  ∃ s, Chain c seed blocks s ∧ finish n s opts = ans

private theorem extend {c : Nat} {a x y : Saved} {ss : List Segment} {w h : List Nat}
    (path : Chain c a ss x) (edge : advance c x w h=y) : Chain c a (ss++[(w,h)]) y := by
  induction path with
  | nil s => exact Chain.step edge (Chain.nil _)
  | step first rest ih => exact Chain.step first (ih edge)

end FourthWindowWitness


namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

private abbrev reverseSaved (c : Nat) (s : Saved) : Saved :=
  (List.range (c+1)).map (fun j => s[c-j]?.getD (0,0))

private abbrev finishMixed (small bigSwaps baseline n : Nat) (lo hi : Saved) :=
  let final := union (row (unpack lo) small) (shift (row (unpack hi) bigSwaps) baseline)
  let width := n-final.offset
  min n final.offset + FourthWinFast.pop width final.bits

private abbrev Accepted (small bigSwaps baseline n ans : Nat)
    (addHigh omitLow normal : List Segment) : Prop :=
  ∃ hi down lo, Chain bigSwaps seed addHigh hi ∧
    Chain bigSwaps (reverseSaved bigSwaps hi) omitLow down ∧
    Chain small seed normal lo ∧ finishMixed small bigSwaps baseline n lo down=ans

end FourthExchange.Numeric

namespace FourthWindowWitness
open FourthWindowCheckpoint FourthWindow
private def weights : List Segment → List ℕ
  | [] => []
  | (w,_)::rest => weights rest ++ w

private def compatible (c : ℕ) : List ℕ → List Segment → List ℕ → Bool
  | now, [], final => decide (now=final)
  | now,(w,nxt)::rest,final => decide (fronts c w nxt=now) && compatible c nxt rest final

end FourthWindowWitness

namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

private theorem append_from (c : ℕ) (base : List Window) (more prev after : List ℕ) :
    runFrom c base (more ++ prev) after=runFrom c (runFrom c base prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,runFrom,fronts,ih]

private theorem checked_from {c : ℕ} {a z : Saved} {ss : List Segment} (chain : Chain c a ss z)
    (base : List Window) (prev before final : List ℕ) (prior : a=pack (runFrom c base prev before))
    (ok : compatible c before ss final=true) :
    z=pack (runFrom c base (FourthWindowWitness.weights ss ++ prev) final) := by
  induction chain generalizing prev before with
  | nil s =>
    simp only [compatible,decide_eq_true_eq] at ok
    simpa [FourthWindowWitness.weights,← ok] using prior
  | @step a b z w h tail edge rest ih =>
    have guard := Bool.and_eq_true_iff.mp ok
    have rangeEq : fronts c w h=before := of_decide_eq_true guard.1
    have bv : b=pack (runFrom c base (w++prev) h) := by
      rw [← edge,FourthWindowCheckpoint.advance,strictFrom_eq,prior,unpack_pack,append_from,rangeEq]
    simpa [FourthWindowWitness.weights,List.append_assoc] using ih (w++prev) h bv guard.2

private theorem reverse_pack (c : ℕ) (xs : List Window) : reverseSaved c (pack xs)=pack (BalancedWindows.reverseTable c xs) := by
  unfold reverseSaved pack BalancedWindows.reverseTable
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [List.getElem?_map,Function.comp_apply,row]
  cases xs[c-i]? with
  | none => rfl
  | some w => cases w; rfl

end FourthExchange.Numeric

namespace FourthExchange.PureReverse
open Finset FourthQuotientCount FourthWindow FourthWindowCheckpoint FourthWindowWitness
open FourthExchange.Numeric

private def lowIds (k : ℕ) := (List.range k).reverse
private def highIds (k : ℕ) := (Balanced.highList k).reverse
private def lowWs (k : ℕ) := (lowIds k).map (Limits.down k)
private def highWs (k : ℕ) := (highIds k).map (Limits.up k)
private def lastNeed (k c cap : ℕ) := BalancedWindows.demand k c cap
private def firstNeed (k c cap : ℕ) := BalancedWindows.reverseLimits c (fronts c (highWs k) (lastNeed k c cap))
private def firstTable (k c cap : ℕ) := runFrom c [⟨0,1⟩] (lowWs k) (firstNeed k c cap)
private def finalTable (k c cap : ℕ) := runFrom c (BalancedWindows.reverseTable c (firstTable k c cap)) (highWs k) (lastNeed k c cap)

private def denseRows (k c cap : ℕ) :=
  let d := cap-Limits.initial k
  let lows := Balanced.runRows (Limits.down k) c d [1] (lowIds k)
  Balanced.runRows (Limits.up k) c d (Balanced.reverseRows c lows) (highIds k)

private theorem dense_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
    FourthRep.Reach k q ↔ Limits.initial k≤q ∧ (lookup (denseRows k c cap) c).testBit (q-Limits.initial k)=true := by
  let d := cap-Limits.initial k
  let lows := Balanced.runRows (Limits.down k) c d [1] (lowIds k)
  have ok : ExactRows (Limits.down k) (Limits.low k) c d lows := by
    have good := Balanced.high_exact (Limits.down k) c d (lowIds k) (List.nodup_reverse.mpr List.nodup_range)
    simpa only [lowIds,List.toFinset_reverse,List.toFinset_range,Limits.low,lows] using good
  have good := Balanced.low_exact (Limits.up k) (Limits.down k) (Limits.low k) c d lows (highIds k)
    (List.nodup_reverse.mpr (List.nodup_range.filter _)) ok
  have row := good c (q-Limits.initial k) (le_refl c) (Nat.sub_le_sub_right bound _)
  change ((lookup (denseRows k c cap) c).testBit (q-Limits.initial k)=true ↔ _) at row
  rw [highIds,List.toFinset_reverse,Balanced.high_set] at row
  rw [MixedRowPackage.index_iff,Limits.bounded k c cap q check bound,row]
  constructor
  · rintro ⟨a,al,b,bh,card,small,wt⟩
    exact ⟨by omega,b,bh,a,al,by omega,by omega,by omega⟩
  · rintro ⟨lo,b,bh,a,al,small,card,wt⟩
    exact ⟨a,al,b,bh,by omega,by omega,by omega⟩

private theorem corresponds (k c cap : ℕ) :
    BalancedWindows.Corr c (cap-Limits.initial k) (finalTable k c cap) (denseRows k c cap) (lastNeed k c cap) := by
  apply BalancedWindows.propagate
  apply BalancedWindows.reverse
  apply BalancedWindows.propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

private def upper (k c cap : ℕ) := shift (row (finalTable k c cap) c) (Limits.initial k)

private theorem upper_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
    (expanded (upper k c cap)).testBit q=true ↔ FourthRep.Reach k q := by
  have need : q-Limits.initial k < limit (lastNeed k c cap) c := by
    simp [lastNeed,BalancedWindows.demand,needs,limit,need]
    omega
  have same := corresponds k c cap c (q-Limits.initial k) (le_refl _) (Nat.sub_le_sub_right bound _) need
  rw [upper,expand_shift,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,same,dense_bit k c cap q check bound]

end FourthExchange.PureReverse

namespace FourthExchange.PureReverse
open Finset FourthWindow FourthWindowCheckpoint FourthWindowWitness FourthExchange.Numeric

/-- A suffix of outside primes whose costs exceed the whole requested width
cannot alter a bit in the final row. -/
private theorem heavy_rows (c width j q : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
    (large : ∀ w∈ws, width≤w) (card_ok : j≤c) (in_request : q<width) (need : q<limit after j) :
    (expanded (row (runFrom c old ws after) j)).testBit q=(expanded (row old j)).testBit q := by
  induction ws generalizing j after with
  | nil => rfl
  | cons w ws ih =>
    have wq : ¬w≤q := by have := large w (by simp);omega
    have rest : ∀ v∈ws, width≤v := fun v hv => large v (List.mem_cons_of_mem _ hv)
    have prev : q<limit (before c w after) j := by rw [before_get _ _ _ _ card_ok];omega
    have eq := ih j (before c w after) rest card_ok prev
    have index : j<c+1 := by omega
    change (expanded (row ((List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)) j)).testBit q=_
    simp only [row,List.getElem?_map,List.getElem?_range index,Option.map_some,Option.getD_some]
    cases j with
    | zero => rw [next,crop_bit _ _ _ need];exact eq
    | succ j =>
      rw [next,expand_union,Nat.testBit_lor,crop_bit _ _ _ need,crop_bit _ _ _ need,expand_shift,Nat.testBit_shiftLeft]
      simp only [decide_eq_false wq,Bool.false_and,Bool.or_false]
      exact eq

private theorem heavy_missing (n c j width base : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
    (large : ∀ w∈ws, width≤w) (card_ok : j≤c) (covers : n≤base+width) (need : width≤limit after j)
    (small : (n+31)/32<4294967295) :
    missingCount (shift (row (runFrom c old ws after) j) base) n=missingCount (shift (row old j) base) n := by
  rw [missing_eq _ _ small,missing_eq _ _ small]
  apply sum_congr rfl
  intro q hq
  have under := mem_range.mp hq
  simp only [expand_shift,Nat.testBit_shiftLeft]
  by_cases active : base≤q
  · rw [heavy_rows c width j (q-base) ws old after large card_ok (by omega) (by omega)]
  · simp [active]

private theorem table_with_heavy (k c cap : ℕ) (ls hs : List Segment) (heavy lstart hstart : List ℕ)
    (lowShape : FourthWindowWitness.weights ls=lowWs k)
    (highShape : highWs k=heavy++FourthWindowWitness.weights hs)
    (lowGood : compatible c lstart ls (firstNeed k c cap)=true)
    (highGood : compatible c hstart hs (fronts c heavy (lastNeed k c cap))=true)
    (lo hi : Saved) (ltrace : Chain c seed ls lo) (htrace : Chain c (reverseSaved c lo) hs hi) :
    finalTable k c cap=runFrom c (unpack hi) heavy (lastNeed k c cap) := by
  have l := checked_from ltrace [⟨0,1⟩] [] lstart _ (by rfl) lowGood
  rw [List.append_nil,lowShape] at l
  have h := checked_from htrace (BalancedWindows.reverseTable c (firstTable k c cap))
    [] hstart _ (by rw [l,reverse_pack];rfl) highGood
  rw [List.append_nil] at h
  rw [finalTable,highShape,Numeric.append_from,h,unpack_pack]

end FourthExchange.PureReverse



namespace FourthExchange.GlobalLow
private def slice (v offset start width : Nat) : Nat :=
  if offset ≤ start then (v >>> (start-offset)) &&& ((1 <<< width)-1)
  else if start+width ≤ offset then 0
  else (v &&& ((1 <<< (start+width-offset))-1)) <<< (offset-start)


private theorem bit_slice (v offset start width j : Nat) (hj : j < width) :
    (slice v offset start width).testBit j=(v <<< offset).testBit (start+j) := by
  by_cases left : offset ≤ start
  · have reached : offset ≤ start+j := by omega
    have idx : start-offset+j=start+j-offset := by omega
    simp [slice,left,Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      hj,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,reached,idx]
  · by_cases far : start+width ≤ offset
    · have unreached : ¬offset ≤ start+j := by omega
      simp [slice,left,far,Nat.testBit_shiftLeft,unreached]
    · by_cases reached : offset ≤ start+j
      · have after : offset-start ≤ j := by omega
        have idx : j-(offset-start)=start+j-offset := by omega
        have inside : start+j-offset < start+width-offset := by omega
        simp [slice,left,far,Nat.testBit_shiftLeft,after,reached,idx,Nat.testBit_land,
          Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,inside]
      · have before : ¬offset-start ≤ j := by omega
        simp [slice,left,far,Nat.testBit_shiftLeft,reached,before]


end FourthExchange.GlobalLow


namespace FourthWindow
private theorem expand_dense_step (C w : ℕ) (ws : List ℕ) (k : ℕ) (h : k ≤ C) :
    FourthQuotientCount.lookup (FourthPaged.dense C (w::ws)) k = FourthPaged.denseCell w (FourthPaged.dense C ws) k := by
  have hk : k < C+1 := by omega
  simp [FourthPaged.dense,FourthPaged.denseUp,FourthQuotientCount.lookup,List.getElem?_range hk]

private theorem filter_dense (C n : ℕ) (ws : List ℕ) (k q : ℕ) (hk : k ≤ C) (hq : q < n) :
    (FourthQuotientCount.lookup (FourthPaged.dense C (ws.filter (fun w => decide (w < n)))) k).testBit q =
      (FourthQuotientCount.lookup (FourthPaged.dense C ws) k).testBit q := by
  induction ws generalizing k q with
  | nil => rfl
  | cons w ws ih =>
    rw [expand_dense_step _ _ _ _ hk]
    by_cases good : w < n
    · simp only [List.filter_cons,decide_eq_true good,Bool.true_eq,if_true,expand_dense_step _ _ _ _ hk]
      cases k with
      | zero => exact ih 0 q hk hq
      | succ k =>
        simp only [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft]
        rw [ih (k+1) q hk hq,ih k (q-w) (by omega) (by omega)]
    · simp only [List.filter_cons,decide_eq_false good,Bool.false_eq_true,if_false]
      cases k with
      | zero => exact ih 0 q hk hq
      | succ k =>
        have bound : ¬ w ≤ q := by omega
        simp [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft,bound,ih (k+1) q hk hq]

end FourthWindow

namespace R86Local
open Finset FourthQuotientCount
private theorem tables_shape (f : ℕ → ℕ) (C H n : ℕ) :
    FourthPaged.limited C H ((List.range n).reverse.map f) =
      FourthQuotientCount.tables f C H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, show ([n] : List ℕ).reverse = [n] by rfl]
    simp only [List.singleton_append, List.map_cons, FourthPaged.limited,
      FourthQuotientCount.tables, FourthQuotientCount.strictRows_eq, ih]


end R86Local

private def localWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

namespace R86RankSplit
open FourthQuotientCount

private def mergeRows (x y : List ℕ) : List ℕ :=
  (List.range 6).map (fun k => lookup x k ||| lookup y k)

private def keepRow (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range 6).map (fun j => if j = k then lookup xs k else 0)

private def ref (cap : ℕ) (seed : List ℕ) : List ℕ → List ℕ
  | [] => seed
  | w::ws => FourthQuotientCount.advance 5 cap w (ref cap seed ws)

private theorem ref_append (cap : ℕ) (seed xs ys : List ℕ) :
    ref cap seed (xs++ys) = ref cap (ref cap seed ys) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem ref_limited (cap : ℕ) (ws : List ℕ) :
    ref cap [1] ws = FourthPaged.limited 5 cap ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [ref,FourthPaged.limited,ih]

private theorem advanced (cap w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k≤5) :
    lookup (FourthQuotientCount.advance 5 cap w rows) k =
      FourthQuotientCount.newCell cap w rows k := by
  simp [FourthQuotientCount.advance,lookup,List.getElem?_range (show k<6 by omega)]

private theorem merged (x y : List ℕ) (k : ℕ) (hk : k≤5) :
    lookup (mergeRows x y) k = (lookup x k ||| lookup y k) := by
  simp [mergeRows,lookup,List.getElem?_range (show k<6 by omega)]

private theorem kept (rows : List ℕ) (k j : ℕ) (hj : j≤5) :
    lookup (keepRow rows k) j = if j=k then lookup rows k else 0 := by
  simp [keepRow,lookup,List.getElem?_range (show j<6 by omega)]

private theorem ref_congr (cap : ℕ) (left right ws : List ℕ)
    (same : ∀ k≤5, lookup left k = lookup right k) :
    ∀ k≤5, lookup (ref cap left ws) k = lookup (ref cap right ws) k := by
  induction ws with
  | nil => exact same
  | cons w ws ih =>
    intro k hk
    simp only [ref,advanced _ _ _ _ hk]
    cases k with
    | zero => simpa only [FourthQuotientCount.newCell] using ih 0 (by decide)
    | succ k =>
      simp only [FourthQuotientCount.newCell,ih (k+1) hk,ih k (by omega)]

private theorem ref_merge (cap : ℕ) (left right ws : List ℕ) :
    ∀ k≤5, ∀ q≤cap,
    (lookup (ref cap (mergeRows left right) ws) k).testBit q =
      ((lookup (ref cap left ws) k).testBit q || (lookup (ref cap right ws) k).testBit q) := by
  induction ws with
  | nil =>
    intro k hk q _
    simp only [ref,merged _ _ _ hk,Nat.testBit_lor]
  | cons w ws ih =>
    intro k hk q bound
    simp only [ref,advanced _ _ _ _ hk]
    cases k with
    | zero => simpa only [FourthQuotientCount.newCell] using ih 0 (by decide) q bound
    | succ k =>
      by_cases within : w≤cap
      · simp only [FourthQuotientCount.newCell,if_pos within,Nat.testBit_lor,
          Nat.testBit_shiftLeft,ih (k+1) hk q bound]
        by_cases reach : w≤q
        · simp only [decide_eq_true reach,Bool.true_and,
            FourthQuotientCount.trim_bit _ _ _ (show q-w≤cap-w by omega),
            ih k (by omega) (q-w) (by omega)]
          ac_rfl
        · simp [reach]
      · simp only [FourthQuotientCount.newCell,if_neg within,ih (k+1) hk q bound]

private def projected (rows : List ℕ) : List ℕ :=
  mergeRows (keepRow rows 0) (mergeRows (keepRow rows 1) (mergeRows (keepRow rows 2)
    (mergeRows (keepRow rows 3) (mergeRows (keepRow rows 4) (keepRow rows 5)))))

private theorem projected_eq (rows : List ℕ) (k : ℕ) (hk : k≤5) :
    lookup (projected rows) k = lookup rows k := by
  unfold projected
  simp only [merged _ _ _ hk,kept _ _ _ hk]
  interval_cases k <;> simp

private def branch (cap k : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (keepRow (ref cap [1] lo) k) hi) 5).testBit q

private theorem split (cap : ℕ) (lo hi : List ℕ) (q : ℕ) (bound : q≤cap) :
    (lookup (ref cap [1] (hi++lo)) 5).testBit q =
      (branch cap 0 lo hi q || branch cap 1 lo hi q || branch cap 2 lo hi q ||
        branch cap 3 lo hi q || branch cap 4 lo hi q || branch cap 5 lo hi q) := by
  rw [ref_append]
  have agree := ref_congr cap (projected (ref cap [1] lo)) (ref cap [1] lo) hi
    (projected_eq _) 5 (by decide)
  rw [← agree]
  simp only [projected,ref_merge _ _ _ _ 5 (by decide) q bound,branch] <;> ac_rfl

end R86RankSplit
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x10000002000000001008000000000040080001000000000200000000000040000200100100000000010000000000400004000800000800000000038000200000004000000008000000800004020000080808024000000010000800000080440000040000808404000020000001000000000240220000000000004008004400000400000000000001000040000000200000000000000000000000000000004000000000000000020000000000000080000080000010020000020000000000080000040000400000000080000008000000080000400000000000000040010000240000000200000000000800000002000000000000000010002400000600000000000000005000000000010000100000080000000000000000000000010000000000000000020000000000000018000000000800000000000000000200000000000010000000000000060000000400008020024000000000000200000000200020000000000000000000000000000008000400020002000000010000000000000000000000040000000000000000000000000002000000000000000008000000000000000200000c00400080000002008080002000000008000000000800a000800000000800400008000401000000000000000000040000800000104c00408000000009000000000400200000000000000000000000000000804000200000001000000812000000000000000000000000008000001005040000000000400000000040000000100040000008000000200080000000000010020400000820000400000000000000000000000000400200000000101000000000004000000000000000240000000410008002000000000000000004200000000000000000000000000000800000000000000000000400000008000000000010000020004100000000802000000000000000800010000000000000000200000000000400004200000000000001000000084000000000000010000000000002200000000000000800000000840110000002000200000100000000000018800800000000000000040000800040040002000080084000000200000000010000000100010000800000021000000000000080000000000010008001000000000000000000000000040000000000000000000000300000400000000000000004000000001000000000000002000100004100000000000000c4000000000008000000000800000000000000000800000000000000040000c00000000100000000000030040000001020000000400000000000009000000400000004000000000000000028200000000000000000000000000a0000000020300000000000040c000000001001000000100100000000000000000000002008000000000000040000080000000000020000000000000400000000010000000000000000000008000000100000000401200000200002040000000800000000000100000000000000000000008004000100010000000000220000000000000000000000000001000000000000000100000002000000000c2080000200000000420000000000000000000000800000000000000000010000400001000000000020108000000004000000004200000008000000200000c00080000000000000800020000800000000000020000000000100000000000000400800000400080000040001008002000020280000800000210000000000020000000002001000000002000000000004000000001000001041000000000000000008000000000000000000000000000000000000000000008800010200000001000000000000000010000000000000040000000000040800000000000000000100000000000002001000000000000000000000000000000000000020000000400202800000201009000001000002000000000000000040000022000280008218000000801001400000100040002240000000000020000000000000100200040020000600100040400080800000000000100000440002080000100000000000000400120000080080010080800800600010000000000000000080000000000001000000000000000000011220000001000010800400801000100c000040000004000000000000001000090000001180000000000000200000000000440000000080000000001000000000800802000400002000000000008400000020000000a00000000000000010000080000000400000000000000000040000000000000002000000000000002000000000000000000400000000000000100000001002000000000004400000000002800000000008000000000000000000000100000000000000000040000000000000000000004c000000000000000000020001000004001004000800000000180000000000000000000004010000000000000000000000000000000404002040000200800008004400100000400000400040008000000000000002000000000400000000000001000000000000301080000100002000004010080000020000000000000000020000802000000080000001000000000000000000000002000000801010002000100000040000000801008000000002008000208001400110000040000000010100100200000000400200000000080020000000000000000000000040000800200000000200000000000040008000000000100000000100800000102000002000000000000480000000000000840000000000004000100480000000000000000002200000000800800000080000400020000000000080008000000080000000800000000080080000000008000000000000000000000000010000000000000000040140000000000040100004000001020000000000000000800800000030000401400000000002080000000000000000010000000000000000000000000000000000000000000000000002000000080200000000000000000000080000000000000000000000010040200000000000000000880040100100000000002000020000000008020000000000060080020000004010028080004000002000020401010000000000100000000011002000000800040002020000008020008000000000001000000000000000000000080000000004010001000000080208000000000000000000000000010008000110000100010000200000000040000001000000000200004040801000000000000008001000000001020800000000004000000800000020000004008000000000200100001000000000000000000000000000000000000000000000000002000000001000000200000000000010000900001000000000400004001000020000000040010000000000000400000000000000000200008000000000800000000000100100000000400000000000000000400000c0020000020000808000020000000000200000000000080000000000004000000200004000000400400000000000000000000000800000000000000410000013000100400000408000010000001000000040000000000000000000010000000000000030000002000000000400000000000002000800000000000000000000001000000000000200800000000000080000000002000000000300000100000000000000000000010000100004200000000000000000000000000000000000000002000100000000100000002000000000000000001001000000000000000004000000000820100000000000000000002800100000000080200400000000080000000002000000000101000000000000040100400000000000000000000000800000000040010000008000400020000000000000080001000000010000002000001000000000100000000010108000000000010000000600000000000001000000000000000002000001000000000800000000000000000010000000000000000008040000000400000000012800000000000200000000000141000004000000008000400000000000000000000001010000000000000000000010000000002000000008000020000000000000000000000000000000000000020001000006008000000000000000000040000000000002004000000004400400002000200000000008010000000001040000000002000000000800008200080004001000010000000008020000000000000000000001000008020000000000000000010000000002000000000000000000000000000004200008000000000000000000010c0000000000000000020000000200000000008000000010000000000020080400000000010000000018000000000800000000000000060002000000000000000000010040000000000000004040000000000800004000200108000000000000000000000001000000000000200000000200000000401008090000000000000050100040804000000000000000000800000080200000000000810000000000000000000000000000000010000420000008000000000000020004000000000000000080044000008000100000000020080020000004000004210000000000002000040000000000017000000000000000000080000000000000040208000010000004000000080800800000800000100000000000400002000800080080000040000000000000020000000200000020040000401000002008000004000000000000800000100000000000000000000400002000004001000009020011000000000002000000000000000000300000200000008800000000004100000000000400000100000000084000000300000010040010400000000020080000000000000000000202000040002040000080000000000001000000200000000088020000000000001003000200000000000101004004000000008000010000000000000008000008000001002100000000000000080000080000000000000010000010000000004000000004000000000001400000000000000400400000000000000408008000000200000010200000004080000000000001010801404000000000002000000000001000000000440000000000000100000800000020000002000000000010400000080000000000000000020000000002c00000000000000201000040000010000000800000000000000080a40008000010008000040000000000100000200400000000000000000000000000000000002001000000000080000000404000200000000100040000000002000020004000a0000000110400000000000100000000020000012400000400000000000000000000000000821000000020000000000000200000000000100800000000010100004000000008010000461000800000000000004001008000020000040000000000000000100000020000000000000400000000800080100000002000000010000080000000004800200000000000048000000000000000000001000000000000000200002000003040020000000000000000000000000208080000800000000005000000800000180000002020000000000400000000000000000800000000008000000004000002201008000000001000000000000000000000000000000000402001000008000008010004000001000000000000000000000800000200000000000400800000000086100000000100000400002000000040000000002000000000000000400000020000000080000100080004600400000000002000000000000008000020010000000008000000000000a00000000000000814002000000900400000000000000000400000000000000000801000400000040000004080000008000100000001008001000000000000000000020000010001000100000000000000000100000000000002005040000000004400010800000000200002004001000000c0000008002200001001000000a20000002000100000000010000001000010001000000000000002400420000000001004000000008020000800000020000002100004000000400000000000000000200000000002100000000000000000c00000000000000040090000000000000200000040080008010000040000000001000008000002410000000000000000000000401000200000040000000000010000004000000000000400000000000000000000000000001010000000002000000000400000020000000000040000000000080004000000000008080200004400000000400000000000000000c00000010000004000002c000040020810008000000080000002000014000000000000010000000200002000400000000000101000000000000200800000004200000000000002000401000200000000000200000020000000000008000000000000000100000000100000102000000402040200000080000000002100000000000000000000000000020000000000000000000000000000000000800000000000200001000000000018200020010002008000000010000000000a00000020000042000000800000080000001000000000800001000000000000000000019000040000008006000000000020800000000004000000010000000000000000000000000000000000000001000100000000010100000010000000004024000000000000001000080000000000000000000000000004000008000000000200000000000000000000420000400000800000100000000000000000010900000000808000010000000000000400000000000001000000000000240080000000000020000200000000008000000200000000000000000000000000000440000000a00000000000000000010208000000000000000000200000440200000000000000000040000000000000100008400000000000000020000000000000280100020000010000400080000080000a1000002000000800000800000000000000000008021001000000000001000000000000000000000000000008000000000000800000000000002080020000001400000000000000400000001050000000000400001200000000004002000000100000000000000000000000008200000000000000000004200000040000000000008100000100000008100000000048000400000000000080000000000008000040000000000000000000000000000042000000000000000102200028000042000000000000000000880000000404000000000000000010000000004100000000010000000000000000000004000028000024002000008000000000900008001000000000020400000000004086000180028000000000005000400100000080000000000010800000008000000000000000000048000000000000000000802000008400000000200031000020000004200008204010000000000000000000000000800000000000800000000000000000000000000100000000000000200000042000040000000000000000000004018000000000002041000000000000000000000000000000000000100000000000000000004100000200000000000000000000000000000000400041000000000000200010000000000000000000000000000480000000000000000000004001005010001100000000000400000000000008000000000000000010000000000000000000000000000000000000400100400000000020800000000000000000000000002000000000084000000008002002000000000100000000400000000000800000010040000400000000100000003000020040000000100000200200040000000000200000000000000a00000040010100000040000000048000004000000000000000000000000000100410000000020000000000000088000002204010000000000000080100000000000000000202100000000a0000000800000002000400000004000000008000000000000040000041000208000000100000000000030000000008000001001000000010000000000000000000000000004000000000000000000000100004400000180000000000000000000000020000000080004000000001000000000080000000000020200000000010040001000400100000000000100000000000000000000001000000008000000100000060000000008004000000000000200000000000008000040000800000000000100200020000000000000000400002040004200800001000000000000000009000000000000000400002000008000400080000004000002000010080000000000000000210008000002000800000000000140000401008000080800004000000000001000000000000008000000000000000100000000000000000000800004006000020000004000000400000010080000000002140200000000800040001000000080000000000000000000880000000080100000004000a0000000100004800400000400000048000000010000000040020000000000000000088000000001000000000000000000000000000000040000001000080000002000000000000000010000000040000000002000022000000020000000000000008080040000000200000000000000002000000002000000000400020000000000000000000000000000000000400000000000000000400000002012000000000000800040c0060000020000000080080080000000200810000080000000000000000000000000000000800000000000000400000000010000000000000000000000000000000400000000140100000000000000000000000000000040000000000000000000000000000000000000000000000108000000008004200000000000800000028000000000000000200200000000040000404000000080000000080000200000000000000001000000000000000000008000280000100000000000100000000000010000000000001000000400000000000000002800000800003001000000000000000000000800000400400000000000000000000001000100000000004000000000080810000000000000000000400000000000000000000000000000000044000000000000500008000800020000000000000000000000000010200004000002000000002020000000000000000000000000090100000000200000000000000000000000000000002000000000000000000000001000000000000140000100000000000000400000000000000400010000801040000000000000000000000000000100000000000000000002000000000000010000010000000000000000008000000000100000000000010000000000000008000008000000000000020000400004000000000000000100000002010000000000004000000000000600210000000000000000000000000000008002004002000000000000018000000020009000000011000000800001000000000000000000100000032000000a820080004000000400020000001000004000000000000000000200000110080000000000040000000800008200000201000000008000000080000020000040800000002140400800000210081040401000000700040000000018000000000210020040000000000080000000000010010000000000000001000020000000020020000022000180000000000018000000280000000100000004000000002120000000000040000010000000000000410800000020000c04200100000000088002800000080200000002000080000000002000300000000000000800041000000100000004080800000200800082000808000000000000000000000000004000000000000000000000002000000001000000000400000000800020000000000000000060000000200000000000000000010240002001000000400000000000000000000110000000000080c000000000180802005002008000000000000000000000000000000000480000000000001201000000800000000008000000000000000040000000000000000000000000020000000000000020000008000000000000020100000000000000000000020000100010800000004000004000000010000000000012000004000000000200000000000000000004000000020042000000000000000000008411004000000800000200001000000000000100000004000000001004000100000000000000080000040001080000000000000000000000000000080400000000000204000000020040200020000002000000000000200000000000802000280000000000000000400000000200000010000000000040000400000000000001000000080200200000110000800000801c0050000000009000000000040000008002008000000000008400000000029400004080000000000020000000202020000000000004010000000000800000000000002000000000000000400000000000020040004000000000000000000000000410000000000000000002000200000002000000000020010008400040000000400000000040000000002000000000000000000008000000000000000000040000800000002000001002000000000000085000010000008010000000000002000000000000a200008000100080100004004000040000000040000100000000041020000000000000000000000000000048400000000048000000000000800000000040002000000000000400004010000000000018000000000002010000008000412000801000000000080000000040020040000000001000020008000084000000004000000400400000000000001024000000820800000000002000000000000410000000040008200480200004000000080000000000000002200000008000000200000000000000000000000000000000400000001002000000000004200001000000850000080000004000008001008000000100010000000000000000000000000000400000024000000000000010000000000000000000000010000000020000000000000000000000080000000000000004000000000400000000000000804000000000000000000000000000008000000008000000000100000000800000004000002000000000040011000000010098000080000000000040000800000020008010008000001000000000080000000000000000000004000400000000001000800800000000000000200000000000000000000000000c022000200000000000000080000022000000400080000000014000000100040000000000000000080002000000008008000000000002000100000000408800400200201004400001004010000100000000000000001000000000000004050000000000020800000c40020002000000200000400000800001004000000000009002000000000008000000200000080000000400000000002009000000000080220000000000000000000000000000400200400000000080008000010000002400000000000400008008000000000000120000002000000200000000000000401000080000000000000000000000000000000000000000000100000000800000000100002000000000004500000000001000000000800008000030000000004002000000020021000040000000010000004000000001000000082000000000000000000000000000000000000000200200000800000000000000000012000000000000410010000040000020004000200000240000000000000000002002008000000000000000080000008040022010800000800000000000041000000000000004000000100004800000040000010000000000002000010000088000000000000000000440000000000008a00008040100001100000000020010040020000000000000000000000200200100800400c000000180040120000000042004000004000400000000080080020800000000040030000000040140084000008020010004001000400000080000000040100000000000000004000000000000000000000000000000022000040000100000800000000100040000000000000000000400000000010000200000000400000000000001000200000000240102200000000000000000002100000000000000000120000000140000000000000000004000000000000000000000480000000000000220100000420000080000000000010000000000080000000000000000100000000080100000008000000000000000200000000000000000000000000000000000080000000000000000040000000000000000000000004000100000000000000000000000000080000000040020000000000000000000800000000000400000000000000041001400200000000208000004040000080000002000080000000400000000008000002000004000001000000040000004000000100000001004020000000000000000000080000000000000003000000000000000c00000040040202000000c0000040019020000000001000000408001400000000000000800000000000000000100002000010000080000000048020000004000000000000080000000000000000000000040000000200000100000040020020002000000010000800000080000000000120000000200010080000400002000300010000000000100400200000004000000000400080000000000000082004000020000200000000000040000000000000000040000000000000800000000000000000000000100004000000000004c000000000000100000000000000000000080000000000000000010004001010000040004000000100002000000000000020000000004400000000000000000000000020000000000000000000008000000000000040000000020000000000000000000000401000000000001000000004000000000000000000440000000000000040c40000000040002000000000400c0800000200002081000100000200000000009000000000000004000008400000000020000440010000081000000000000000000000000000000000000000000000000000508000880000800000003000000404000400020000000400000000000000000000010282000010000080000000084180204000000000000000100100000000100000000000000400000000040080010020000100000014000020000000000020000800000000802000000000020000000000000000000500000040000c000000000000010040012200800042000000200008200000400000000000000000000401000000000002020010000d100000000000004000000800000c00002100000000000008010000000001000020000000100000000000000000040000000000000000000000400000284000000001000000008000000200400040000004000000000010900000000000400000000004000001000000010080000010002000000000000000000000000100080000000000000100000009000408000000000000000000020000000000000000080040000120000000000420000000002000000800000210000041800004000000100000000000000000000000000000000080600800002000002000000100100008000c0080000100000000000008010000000000000050080000000008020004000001000000100000082400000000000000010000000000020000000000000040100000000000001000000000000000000000001002001200820000030000000000000080030000040010000000020002000000204010002001000010040000000002008000040020000000000000000002000000002000008000110000001000000000000004000000000000880400000080000000000000020000000000000000000000000000000800200000000000000800002000000100000400000000401000000800000000408010000000000000000000000000400000000000080280000000000000000800010008000000000000000100000000040000040000008000010000000000000018400400000100000000000000100000004000000100400000000010000800000040000000000100000040000000000086000000002000082000000000000000000080000000000001000000000000000008045080000000000000008040000000000000000004000005800000000400100000000000000041000000100000008002000080000000000200000000020000000000000084000000000000000000400000000000000000000000000001000180000000000000000000000000000000000028000000000000004004000040000000000008000000200001000000a000800001000000000000000800100400000000000200000000000000200000000010800000000000002000000000002000000010000000000100000000000000400002000000080000004120010000004002000200004008001000800000000000000000002008004000000008000000200000000000812000000000004000a00001000000000000004000000000000800000400810800040220000000008024000000000000000000000000000200000000404000001000801000080000400200000000002080000000800810000000080000800400000040002001000100000400200000000008400002000002001000000000000200002000000008000000000000000000000001000000000008000000000040800008000000600080000000000000000000000820000200010000000000000001000000020000000000010040200042000000000000000010000000000000010000000000000000110000020000400000000080000000000010000000000000100000000000000000000000000000000400100020000000200000100004000000000000004000000000000000000400000000040000020400000008000004000000090200000000000000000000004000400000000000080400008800000200000000000000000000000002000100008000008000000000401000000000800000080000000060000000001000000000000001000000000000018000000008880000000000000000a001020000108020100000000004081000000000000200000000000040080001010002000000100000004000800000104000402040000000000400000000000002100000001010200480000004000000040104000000000000000000000240000000000000000000009200000000000000004000000000000000100000000000000400000004000280000000110040000000002000500001000000000000000000000002000000000100000000080000000000080000000000000000020000008000000000000080000040000000000040100000000000021000100000400000010000220000000000020200000000c004000000008002000000000420001000000004000000000004080010400000000000000003008002200000000000000a008000000001000000000000000000004000000000000000008000000008000100000004000000000020080000000000000000000000000400000288000000020000040000000014008a00000200000140000000000000020000000000000000000000000800000080000000040000000080000000000000080000000000400020000088000000000010000400020000100080100000000000800400000400400000800000040020000000000000000000000080000000001000000000000000000000200000000000100100000002060000000000400100000000000820000000000000000001200000000000100008000900400000900000200000800040300000082040000000000000000000000000001000000040022000000100001000000002c0000000004008000008400000000010000000200000000010800000080000002400021000080000000000000000000008000000000000080000200000000000000000008000010001200000080000000000000000000004000000000000102000060001021000000000000000000800000000000000000000000020021020000002000000089000000000010000000080000000000000008001000000000000000000000000000000000000000020000000000004000000000000000000000000800000000008000000200000000000000008000c000000000001020000000000200000000080000030000000000000000000000000000000000000000000000010000020842000000008000000000800000000000c0000010008040000100000000000000800080000000000000000000400200000000000000000004002000000000080000000000000003000002100000000004000002000000000000400100040000000020400000000000000000002001000010000000000000000004008000000280000000008000a00000000000100204000000000040002000000040000008000000004501020000600001400880000000080008000002010900000000040000000010000000200004040000000000008000010000000000008000200481000000000000000000000000002000004100000000000080000000000000000000000000000000000041000000020000004000050000000810000100084800000020000880000000000200000000000020800000000000000000000000008000000404000000000000010000000001000000400000000800000000040080000200000000000000000008001000000000000000108000100400000000000000040011000000000000001000000000000004000040000000110040000200002000000000000000000000000000000000000000000c0000001000000000000008000000010000000000200000018010000000008000000000200000000000000080020000400000008008000200080000020100000002004800000000000040001000802000000000020400000010001100000000000000000000828040800000000000002002020000000400000000040000000000000010000008000000040000001020008000000104000000000402810001800000008000100000041200080000080000000040000000000000000000000015020040000040800100000000002000000000000000000000100000000040020000000000020080020000004010000000040400000000008000000000000000240008000010020000000000000000000040004000000020000000000000000000100000000402000100000000008200010000000000001000000008000000000000000000020000040000000400040000000001000080008000000000000024001000001000000044000000000000000000000000408000000000000000000000000000000080040000200080004000000000000000000000001000044000080000000000040000000000000000000000000000008000000001000000000000000000000000000000000000000200000100000000000000000000008000000080000000000000000000000100100011000000001800000000000080240000000000000000020000000400000000080400800000000010002020000004000400000010000001000800048000200201008020000000000000000020000000000000000001000000000000000000000800400000000400000000008800000000000000011010400010000000000000000000010000000000000000000008000010000000100000000200000000100000040000000200008800000000000000000040000800000000002000010000010000000020000000000008004110000000000000000000000000000000000000088000080000100000080000002000008208020200000040200000001000000000008000000800000000000000008000000000020000000000000000000200000000000002000000000001000002000100000000000000404000004000000000000000000000001000008000c002000000000008000200410000000000000000000000000000108000000000024800004000000080000110000100000002000000000200000000000000000000000000000002000002001000800008000000000000000c0010000000000020000000004000000000800000000000008000000000000010000000120000000000000000000000108000000004000000000000010c000000000020000010000000000000000040000000000000401000040000000002000080020000004002000000000002040000000000000000000000021020000800000004000000400000c00008002000010200000000010000030000000200000008c00001000000040000000010000020010000000000000001400000000000800808000000080002000002000001400000020000010000001000000000003004004000041008000008040010000200000000000040000000000000200000000000000010000000000008400000000000000000000000000201008000010000000004000000000080000008000000000440004000000000000010010020000000008400000000000000000000101000004020000000000000000000080080100000004000020000000404000000000000000000808000004000000000001000000040000000002020002000000008000010000009000000020040000000000000000000080000000000000000000000000000000000000080001200000080000000000000000c00000000820000000000000080001000000000020000000000000000000000000040508000000000000000000000000000000000000000000000000081004100000000000100000040000240000040010001000000000020c000000000a1800000000000000000000020200000000000a000000900000080004100400010000200484200000001085000000200004000000200800800000004000000000000000000000000800000000048202800002000800500000000020000000000000000000000000100008000000220001400800000020001000000000000208020000000002006000000000000000000000000800002100000400000010000000000006040000000000008800000000005000000002400000000000000000002000803000000000000000000000002000008000000040000000000000000000000000000000000000010000400000000000000000001800000000000200000080000000000000000000080000204880020000000090000000000004000000000000000000000820000000000080000000000200000000100000000000000000000000400002002004001000000000000200002000100008000000000000000008000000020000000000000800108000040000000008000800000000000000000000000000049000000000000000800000000215000000010008001000000010000080008000000000000000000000000500000112008000002000000000000008000010100000000000000000000000000400000080000000000002000080004000000100000000000004800000000100002402001004001001000000000804010004000000800020000000000000000000102000000000000800a00000010000000100011000002000000040000000000008840020000400000020000001008000000000208000000000008400000000000000002000010000002000000040000000000008000401100000a000000000000860000000000000000000000000000000c00000000000200904000001000000000202000000080100440200100000140000000100002000000010000808000020000011004010040800001100000000000000000000000000000200010000800000002040000000000208020010000000100c00000000000100000080000000000200000000000008000000000000000000000000000008002002000000000000200000000000000080000000000800404000004000000000000000000000001000000200000000000800000000008000000000000000000000000000204001000000000000404000000000001200150000000200400000200000001040000000100000000000000000000000000001000000030180008000100000408000000800080000000000000000020000000000008008004000008000000000080000000000000000400800004000000000040000000000011000000080000200100000800a40000000000400800001000002100008102400008000820040000020084800900002040000c22000000000000000100000000000000000000080000080000000000010001000000000040000000000000100010020020000000000001000000200000400000000000000000000000000000000400000200000000000020000008020200000000100000000002000000000000000000001000040100000200000000000100000000000040000000000400001000000200024000000000000002000100040000000810000000040000000000000000040082000008000000000000000000010000000000000008002080000040000000100000000000040000000002000000018000000430000000100000000000080000800000010008020001800002000000100010000000000000000000000000002000000000000000000006000040000000000000480040000004410000000000000002000000001000000000010204020084800802800000000000800000000100000000010000000008000000220400220002000001806080000000200010000000002000000000000000000000000000000004000000040000000088000000000000000000000004100000000000000000000000000000000000000000004004080080001000000000800000000000002008000000048000800000004004200000040000020000080000400000008000020000000400080000000001000000000000222000200008000000000000000000000000000002006000408000080000000000090000000000408000000004000000100001002000000000012000008000001000000000000400000000004102000000002000000001000100000000c84000000000082800200000000600000001000000000000004000000008080800000004008000000020000001000001008000000001000000000000000000000c40000080000800000000004000030001081800000000000002000000000000400000000000000000000000080000008040000000000000000000000000004000000500800000000040000000000000000101000400400100000000000000000020000000000000000020020000400000200000000400008100000000000010400000000000010008008000000048000200000008000000000000000010100000000100000200000040000000000006800000000000000004000000000040010010001000060000000000004080000008040010000000000000020010600080180080000200020010008000000200000000400002000008010014000000000400000000020000040000004000008002001000000200000004010000000000800100000000002000002000000000200080040000000080000000000000000000000000000000000000000000004000010000801000000010008000900004800000000000010000000000000000440004001000200110800204008000000000008004000000089006000000000000900000000480002000000801000400020080200000000000000008200001000100000000000240024000400000008000000000000000200100080000000000200000000002000000000010208000200020081100000000000000400000000000080020000000040400802001080a00000000000000000001000000000000000000000021000000000000080000040004010040000010000000400010100000000000040000400000800000048100000000080000040000200000008000800000000000400000100000000000004040000000010000100000000080020020000000000000000000200000000000000000000020008001002000000000000028040000000008000800000000000000200000040100000220000010000000000000008000000020820140400100410001000040c00040000000080100000000100000040000004000000000000000000900000000001000000800000000002400000000180000000004000000000000104000300000004000000000000002200000020080000000005000080000000800100004004000400010000400000000000008100000000000000000000080000000000a000308004800208000000000001000000000000008000000000000000000000000000000100000100080010000400004000004008408000000000001200000000400100002008000000000200011880440000000080000100000040200000000080000000002000002000800000400000002004000000000420000000000000100001000000002000004000100000400a04240040004000000000002000800000000100000200001040401000082000000000020008000000000021280002000100000108820000000000020080800000050010000000010000000800400040002006000008000000024080000000000000000102000000000000000000000200000800000000000010000004000008000010000000000100000200800000420000000000c0100000000208024000010000400000000000010000021000000000040000002000100100040000000421000020000080000000200000000080000000000010000000000004804004010000000080020010008000048001400000000000001000800008000010000000400040001000002000000000040000000040000410000000008001000018000020a0100000000400200c000000000400090000000100000000000200001000000080002000004000000008000010301000000002000000000004000400000000000000000000000000001004000000000004100000500000200000000000400800040000000100008800000280000000000000400200010000000000002000800440000001000080004000100000000000000002000400002008004002000000000000000000200000011020000000000401201000002000000900000000000108000000040a0000010000000820080000002000080200002400810040000000020080000000000008000300000001080000000800004000000000000800003000000000000000000000000000000000000008000000802000000188000000000000008000410000000902000000010000000000011088010000000000100000000008000000000010000400000000000000000000020000004000100800001000400000000000000400000000000200000030000000020000040000080000008080000000006400000020040000040000000000000000000020080000000000010008001000022000000044000000000000000000000020400000000000000000000000000000000002000080400000000200000000000000000000000000004000012000000000001000000410000000002000001000000000000000000400000000000040000000020400000000000000800000000000000000020008200000000000000000200220000000008c0000000000110000224002c00080010808001000000000000a0000020000000000000840000000000040000240002000004000000000000000000000000000100080000000000000000040000000000000900000000004000100002000000000000000000108000000000000001000800020000004000220000080000000000008000000000000000000000448010000000019000040000080200008020000000000000000000000000000001000008010000000000020000000000004004000000000400000000002000010008000000000050820000000100004000004220011000000002004000000040000000000002000080008000002000000001000000000008000000001000000000104000000000800001001000020000804002406800000800000210000200000002002008004000000100000000000000000040100000820000000000000010000002008000000802008000000000221800080000000080000004000030000000000000000000040000020000000000000000010000008000000002000000008000000020001020000000080000030000010000002001000008000000008040000000000001000000000800000004000000000000200000000000000002080000000450000000000000100002000000000040000002400100000000000100000000000000000000000000008000040000000200010000800000800001000000110000000000000040000000020000030000000000001000000100000000000000800000800000000000000000000040000000000008200001200000080000000490000000000001000000000000280000000000812000000280080000400020200000002004040000000000000000002408000000000006020000009514004000011020004000400000080000000000000000010000100000200000000c0008080000000000010000080000124000000800000000000080000000004000002000020110000800000002000c000000001000800080040000000000000020000000004000400000000010000002000102010000100000090000000000000000000000000404040000020000000100001000000000000000000000000220800000000000080200000000010100004008000000000000070000800000010000000010000000000040000800001000000000000000001000000008000040800000020080000000004000020030000000000000004000a0000000000000800008080000000000100000000000000210000000000001100000600000040800400000400020000040000000002100000004008080000000000000200002000000040000020020000000000080000000000010000000000000000020000000000000090000000000000040000028000008000400020080020080000200000000000000800000000000200000000020400000040000000000000100000001800020000000000000000000008000200010000020000000000004000000000000000000000000000000000000010000010000020000002001000000004008000000480180120000000000000000000000108004000500000000000000000000000000020000000000000000000000400001000000000000000000000080080000000040000002000000000000200000800200000000002000000000000008400000000000040000100400000000000000040080080090001004000200001041040000800084000000108400200243000000040000002000000080200000000020000100000084000100000000010000010002402000000000000000000000000000000400040008200000100000004000000000800000020000000002000209400000000000000020000000410000000000000020410000000000000c000000100010020040000000004000000400000002000c0000080000802000000000110000000000000000000000001000000a400000000000022000000000004010000000400000000000000002000000000000001000048100040000082000000000000000000200000000000020000000000000000a0000004000000000000010000004008022000000000000800100000000000000000000000000010200000020200009180000000000000100400000000000000000000000000001200000480080800010000001200000000010440000000000220000000d00000000000002400010000000c800000000000000000000000220040000000000000000000800810040000000000000000000000400000000000000008010000000005000000000000010000020000000000000000000000000002000040000000000000000000441000000000080004000000000000000010000000000000002000000000200100000010200000008000000000000000000020000a0000000000000000040000000800000000000000000020000000000104000000000000000000000000000000800000001000002400020000000000012080000010004811000080200000000002000000000000000500000000800000100040000000080100000004000000000000000000200000000000000800000000000100000000000000080004001000000000000000000000000000000000000000010000000000001000000000220100000000000000000008240200000004000000080000040000010000000000001001000000000000000000000000000100000020000000000000080000008800010000000002000000002000400000000000000008000008004000000000004000000000000000000089004000000014000000000000000000100020000200000000000000002008420000040000000400000000000040000000000000000000200000000000000000000000100000000000020000000000000080000008000810000001000000000000000000000000000000000011000100044203000000000000000000000400002000000002200004000c000000080000020100000000086000000000000000000010000000000802040000048200008000000200000001008000800000000000000000402000008000000000000841000000000000004080000001001000000002000080008008000000000000000000010000400000000000000400000008000000024000000000400110000800000002000000000020000000000000008102000000100000000000002000000000000800054800000000000010000000080000000000000000400000002004800002000000000000000600000000000000000010000000010801048000040000004000000000001900002004000002000000802002000000000040000010008000000000000000000000020000000004000080004000200004000000000100000000000000000040800000000000000008000000000200000000000000001000000000040c001000000000210040400000012000000000000000000000000000000000000000000000000200000100000000c000000000201000000000001000080004000000000008000000000000000000060000000000000000000000001008000000000000000000000000000000000000000000000000000000000000001000000000000040000000000000000000000001000000000000800000040840000000000004080000000000000200000000000000000000000000000000000020040100000000000000000100000000000400000000000000000002000208000000000000000000000000000001000000100000000000020000000000108050000000000800000000200000000000000000800000000000000000000000000000200000080000000000010c00000000000000000000000000000000000000400000000000880000200000000000000000002000000000000000000000200004000000010000000006000040000000400000000004000000000000000000000000000400000000080000000100000000400000000000000000010000000200000044200040000000080008100000000201020000000000001400000082000000000080000020000020000100000000002000001000000000000000000000000040000040100000200080000400000000000000000000000000000000200002000000408000000000000000000200000000020030000000000000200000184000000000000440010000000000008020000080008100000000000000000000000000000000000000000010000000000000000000000100000010000000000010020020000000008000008000000160220000000004000000000000000000000000000000000000400000040000000010000040000400800000000000000000000000020000000000000000000008000142000200000000000800000000000080000000000000008008000000000000000000100400000000000020000020900000000000004000030000000090002000001006000004000100000000014200000000000000000020040000000000010000002000000040040008000c00200001000000000020000000010000000000000000020010400000000080000000002010002000000000800008000008000008000001200000000409208002000000000800000000000000010000000010000000000000200000000200020800000000800980000000000008008000200000000800000120000000010010000000020000000000000200000000000004000800000002000800800490008000000008004000000080000000000800000002001020000000002004000000000000800000000000800000000008800000024000008080000010000000000004000000400000000000800000000020000000040000080000800010100000000001000000000000080000008002108000000000000200000000000000400000000000000000010200000000000000000000000000001000000002000000004000000002000000000000000000000000410000800000000800000000000000020000000020000000000010800000000000000000400000040000000004000008000000100040000000000000000040000204000000100000000000000000020080000000000000200020000000040000000000008000204020000020000010200000000100040000200000000408000014000183004000000008008080400020001000000000004000000000002400008200006018000000000001002200000000800000000800000000000000600000008000020000000028000000400004000000000000080004000008000000000000000000810000c000000008000008000000410840000000001000000000000200000891000000000000000000000000000000000000000000090002000020800800000001000012440000000000400000020000000002001000000000000004020000000000800020400400000000000002000000000000004000000000008000008000200300000000000000001800000200000006000000000100008000000000001000000000004008020000000410004000000000000000000800000000000110000000000000440000010000000000000000000000000200000000000000001000002000000180000000800000000000080108000000040200800000000001000010200000014000000400000800800200020000000c020000000000000008000000000000000100000000000001000022000000000000000000000000800800080000002000000000000000000001000000200000000000020000200000000000000040005000000000001000008000400000000000020000000400000000008000000010000000000400000000000000000000008000000000000080008004000000040000100000000000000000010400000000100000000200000000040000000000000000000001000002000000000000000020800000000002040400000200000000000000000000010000020004000000009000000000240000000002000000202004000000000000000000100000010000008000000000040000000001100000000480004000000201000800200000800024000020000200400000080803002100010400400000000440000000000010000002000000000400100004000002000000000002000021400020000000000000020010200000000000000800002000a001000000000000080000044000000000002408000000000000000000000010000000008002000000000000000000000400000000800000002000100000000004000000000008010000002000002004200001000100000000000000280080000200000000000000000080600000000001000000000000002000000000000800002000000000000000200000000000000000000000000100005100010008000000040220000000000000000008000000000800080001000000000a40000020000040000800090000000000010000400000000800011008020102000208000080400010040010000002000000000000000121000000000002000000040000000000000000100000020000000008008000000000020000000080000080000000008000001000000000280000404000410000000000004000001200000002100240000000000000004002200000000000008010000020001048000001000000000000000400000000000001000000000001000000024000102000040198000000000012004000000000000400040000000000000100000040000000004200000000100000a000001000000000000000000000000000000080000001000000040000000000000000000001004800000010400400000080000000000000000000000000000000000040000000004040100008000000000040000000000002008000000004000000400000000000010010000000800000000000800c00000000000000000100000002000000000080000000200000080002000000408000002000000000000008000000000000000000800001001000800000000000000000000080000000000000004000000021108000a000100400040060000002000006000000000000000000800000204000008000000200000000000004020018000000000000000000000000000004000000100004010080000000002000c010000000000000080000000000400000000000000000000c090000000004000000000000000000008000000000000000000000004004840002000010004004000402000010000080000000008000000010000000002000040000000000020000000000000000000000000012000008000000000080000010000828004006021000000004082000000040000000000000000000081000002000400000030000060800004000000002100200000142000000000000010000000028000000000000120000000000004000080400000000010008100000000000000000000800004000000100000040000001000000000000800600002000002000000000000000000000000018000c000400000000020000000200004800000000000000000010400001000000000000000080000000010000030000c00002000000000000000000006000000000000001000000104000400000000008000000001000001000000040000000040000020080000001000000200000000040040000000000006000000008000000000800000800000080000202000200040020400000000004400000000008004020000000002000000000040000000000040000000000000002200200100400010410080000000000008400010001800000800000000800002040210000000800002800200004200120000000010000008000402000000000800000000000010000002000000004000000808840000200000000000000000800000000048000800000000100000200000000000004000300000000400044000000000400000001800001001000000400200000480002000000000204018000000040000000400004040000000000010000000000000000000000840400000000000000400000000800000000000000000004000080000000000000000001000000000004000000000000000000000000040000080000008100300400c200300008000000080000000000000000080800008000000002000204400000000000010000000000002000001000000000000000000000000800000000000000000010000020100000800000000000012000000040000400008000000024800000040000000000000400000080002000000800000000004000000000000000000080202000000040010014000000000408000000000000000000000040040000000002200100000000000020000000000001008000080000001000000000010000800040000000000000000000000001000100010040000020400000220010000000000000000004000002000300004000010001000002108000080000000000014000000000002000000000000000000000001000000000400004000000000800900001000080000000003000000000000040000000000000000210008000000000000000200000000002000100008000000000001000000000000080840000000000000800801001000040010000020002800000000000002020000000000c000c00008000000100004028000002400044000000000400000002200000000000000000000002000000004080008000000000401000014000000000000000000000000000000020000000000004000200000800000000c00008000000100000900041000100020000000000000000001000004000000000800000000040000200000000000000000001880002000000000000000000000000000000000000041040041020000000004000000004000000000000000000000200000000000008000008400000802000020040000000000000000000100002000200040420000000000480000000805001000000000080600000010080000009008800000000004200000000020000000004000200008000810001c0004404010010000020000000a000000400000000100000210088008800000000000002000000000000408200000000000080001100000004200000400000050000080008002400000010004208800000000010000000000201400801004040000000000000100000100000000008000404000000000080010800000004040002200008000000d000000000000000000020000200000000201000000000000002000000400000000000000000090000040000000041080000080008000000010000000000000000000000000021000800400004080000000000090000000000000040000004000000000000000008080000000000001000000000000020000000000000000002000000000080000000008002800400000000000000000000000000000000810000000000100000000100000020000022000000000000008000000100000000000080010400000002210000000400040000000080022000000100000000000400800000000000000000000000000000000000300020000000080000000000000000002000000080000040000000180100000000048000400000000000080000000202004000000220000000080000080000000000010000000000040c000002400018000000000000000000600400400000080000000000004200000200000010010000810002080008100040000000000000000000000000002000400000000000000400200000000000000108041000000000042000000000000000001000000000000000000000000080000000000000000000000402000000000000200600000000000000000000000800000000000000000004000040000000000080000000000100040880000001080000000040040100200000000080000008000000000020800004000000000040004800000000000100000010040000000400000000400000000140221004000000040000000000000000080000000000000000000000080000000000000a00000000084042000001100000000080000000000200020000010000000000000000300000000012000000004000000000010020000040000000000000000000001000008000000001008020000010080004010010000000000000080000000000080000000000020800000000000000200002000000000000000000000000084000000002000000110000000008000000000000000000000000100002000000020028008000000020001000000000100000008000000000104004010000000000080200000000000000000008100000000040000002022000000000008008040002001001020800000000000040004000000000021000000080000000000800000010140000000800060082040000028080008000000000401600000000000000004000000000000080000000000004010000000000000a0000000000001200000000208000802000000000100200020100120000000000000000040400000000000000002000000000008000000000020000080000000422000080006000080440000000010010004000202000000080000000000000002100000000000000000000020000001000a000000004080002000000000000080000000000000000000080000100000000000000000000a00000000080200000020000000100004001000000000000100004000000010000802000000000000000000000080004000000000888000100000000200000100100040000000000801000000000000400000100000000000020000040000001000080000400000008020021000000040020200000110002040200000041080001000008000000010000002001800040000000000008020824000000000800440000000022000000400000400000c00140000000000000000000000000004000000000004000000020000000044000000000000000000010001202000008048020000000010004000000000040080000100028400100000000000000000800000000000000210000200000000002000220000000000000840008000000100000000108000000000000020000000000004014000000000000000000000000000000000000008000000000001000000000000000000040004000100000000040100800110240040008000000000000000000000000000008000000020000002000100004000000000400000004000080000000004001000000000010000000200002000000000000000000001004000000000000000288000000000000800001000400000200000000400000000000004801400000020000040100012100000000000000000000000000000400000000400000000100000000000001000000400102000000000000000000000002000000000010000000000000000008800202200000000000600000300000000000000000000000000000400000000002400000002a12000000000000800000080000100000000a00400000000000800008000060120880000000000000000004000010040200000000000000c00000000000500000000000400000000400100000001000000001000000000000000400000000000000801000008200000000080000000000001000000000000801000400004400000200100001000080000408602010200080000000000080008004000000200000000000840000000000000000000000000000800000000000040101080000002020000000000000081000000000000002000000000080000400000000410082000000000000000000000000020000000000000000600000000000040800000000002100000200080000000000080000100008000000000080080000200000410001040000000000000000000980080088000000000000000002000008000000000000020010800040004000000000005000000002000000000000004000020000008002080000008020000000000004040000000400000010020000000040010000000000820000008000000000000000000020001000000000010200043000002000000200000000001000040000010000000000000442040000000008000080000000400000002000000000008088000000200001000000400000800000000000000040000001040000024000000080000900000000800002000000000000008000000000000000000040000000010000000000000004000000000000000000004000000000000000000000000080010000200000000040040000000000000000800000000000000000004000000000000008042000020088000002001000000000000030001000000000000000000010000000000040020000201100000000000000008000802880000000008000000000400124100000010004000800000002000104000000000004000000202000010400002000000041000000000008000000800000000040002000000000000004000000400100000000000000000400000000000011020800000102a0002000000001010000000000000400040000080040000100000008000011000800000000004200000000000800008000000000000000000000000000000000010000000000000000000000000000020000024000000002000000000000020000000000000000400000000000000000010200400008081008000000800000000000000000000002000080000000000000000100209804000000000000080004000000002000000008000000000002100000004200000000802000000000000000000800008000000000000220000100000000000020000000100090000804000001001000020008000000000001002000004000000000000000000200000002000020000000000000000800000000000000000010002000100000800800000480000200000080600000001008001000000100000200000000000020010000040002402201000000000000080000002000000001000000400800040020000800140800080000000482810000000080401400000400000020000024000000600000000000000000040100000000040000000000840000000000110000000000000004000400800004800000022000000000000000000000000081000008100100000000040000000000800000410000c00000000000000000020080000001004000200800480000048000030000000000000000000000000000000000000000100040000000000000100440000000820000000000008002000000000000002040008040000100000000000000000100000000000000000000000000000040000000000000000000000000000000010000000020004080200000000000000000000000000080002020008000000000000010000000020040000020002000000400000000000000000100000080040000000000000000080000008000000040000000000010000000001000000020000000000000000001000000102000004008008000000000000120000006000014000000000000200000000000000008080000000000040000000000000000004080000000000000000000080000000020000004000020000000000040020000000000020000008000000000800000000000060000000000000000000000000004080000000000020000001000000000000000000000001000000000000800000000000402100000000040000000000020000080000000000000000800000000000000000040000000020000001000000000000000020000000000000800000000000000000000000000000000000100400000000040000008000020000044000008000000000001000000040000108000060000080008000000020004000000000000010004000000000000000801000000004000008000200010000000800002000000000210000000040002024000000020400000141000100000020002000000000000102000000000000000002000000080000400000000a010020000040400040000000000008008040004000000000000004110000c000000000000000000000000600008820000000000000001020000000040000080000008000010000000000000000000000400000820000800000002000000400000400000000000000000000000810000800000080001000000000000004000100000000000200400040000000000000010000200000004000000000000000080400000000040010000000c800800000020000000180440210000000000010000004000000800000002000000002000000000000100000000001000080400000000000000200400004000000001000000000000000000102005040000000480000800a010002000000088000000000001802000000000000000000000400000000083000200000100404000002001000800004000004c2000000040080000000000000000a000040808000810000000000000000000000200000000010002800000002000900001400000000000101000000000000200041022000400000000000000000000000022000008004000800400000000000000000200010000040020002080000000020020000000000000000000000000004000000000488000000000010000000000000000000000008a0000000000040100000000008040000008001080004000046001208008000000000000000000000000000000000000000080000000000000000000000000806000000000000020000800020000004040000000000a0000000000000000000000010000080000000000110000004000004000000000000020002000000000200020000000000000000002000002409000008010000001001000000000004000000000000800000000100000000800002000004000000000000000008000001040000800001020000000000004002008080000000000000200100000000000000001200000200000000400000000040100000080000000210000000000020004000000000000000000000000000008040000000000000000004008000100000000000000400000000000040020002000000001480200010000010000000000000020024000020000000002080000000e0008010000000200000400000040400001000000000000804000c000002010100000000000020400000002000000004000008000800000001000000000100000008021000004000000800000000402000200010000000010001000000080002000200000000080000000000000000000000000000000800000000000022008000000042402100000000100000040200020000000008000000100000100000000101000000120001400002000400200000040000000000000008001000000000001000000000800000000000010000000000000200000000002000000400040100008000002000000000000001200200a00000000080000000000000000800400801000000000000004000020010208804040001200000000100000000200024000000000000000000000000200102410000000000100080002000000010008040000001060400002100001010040000480000000000080000000000000000100000010609000001000000006000000000000c0000000010000000000000000010400000000000050000000000008600000000400001000000000000000000020000000000000100040002000000000100000000000000000000430000000000000000000000004000002800000000000000280000000000000000001100000000000000000400008000000000000040000001000000100040000001020000000000000200000000000200000080000000000000000000000000000400000000000000000000100400000200000000400000000080000000044001000000800000400140200000000002000000000000011000000800000000100000004000020000400000000080000800001010000001001000000000000000100000801200000000010000830000000001100000002000000000100008000010000000000002000000200000010020080000000000000081000000000000200040000000041108000088000400600000802000080000000020000000002000000000000000000000000400000000000000000000000000000000000000008000001400000000600000000000040810000000000100001000002800000000080044108088008002000000000002000000000100040000000000000000000000000082081000000000000004040040082000900000004200000040000040008000000000000001040000000008100008000800000005000100005100400008000000000100020000200000000001000000002004110000000008020000000009000011001000400002840400010000009001001000000000300000000000000010200000002000000000001000000884000000000100000000000002400000000001800000000000084024000000000800000000c8008000010000000000001200000000000000001040000010000000020040001000002080000000000010000000000442000000008400408004000020040000008004000200100000000000000000090020000000104004000400800200000000000000000001402000000000000008040080000000010000000000080020080200000001010200000000004000058408040a00000100000400000930008000000000000004001000000000000000000000000000000400000002000080000400000010000040200000000040100000000000000020000000000000000000400000000808020000000000010000004440008000020000000020000000000008024010002000000010240000400002808000400000000000002000000020000001000000008000004010000000804802001000000000000020400000004080002000000000100040400204800000000000400000402010000000000000100000000282002000100000208000400480040000008080000000000020010000010004000000120000000000000000000000000088000002000000000000000010009000000000000000000020080002000000004000000000000000100080002010000000000001000400000002200000008000000000000000010002000000000000000002080000010000020000000004000000004000000000000400000000400008000020000000000000240000000000000000000000800000000444080040000000000200001000100000000000002001000000820100040008000000000000000200002140000000000000004000008400000000080001002200000000201000000000800000000002040024000000008000010000001000002100000480000001100000000000000000500000000000000000100000000004000000000800200000080002000000000004400000000004000001000100002000100000400a000000010800000000000001004000000000000002000000082002000000000000400000280100011000000000000000001400010000000000820000000010040100000000000000400200000082280200000000000800080000004100000000001000000000100004000000000401002000200080100000120010000000000000008000000000040000000000000000000000800000000000000000002200028020000000008004000800000008020000000080000000008000080004000000100000018600000070082200200040000000000e0000002000000000000000000002080008000000000008000000080000000040000020200000000000000000010000000010008000000000000000000000000000100000002000009000200000100000000000000000000000000000000000b050010000000200040040020000000008040010000000000401000000000000020000100000000202000400000000020080000001000004000400400000000000000000000000000000004000000100000600000000000900000000000000000000000000000004100008000000000000000002000800000002000000000000000000000000000021000100000000000000000000000000000004000800800000000200084000020000000008000100040000000188208000020000000000008104200000800000000000000000100000000000010400000001c2000000000000000000800100000000100000000200100000000000040000000000200100000000000020000000000000000000000000040000000000001000000000800000000000000000000000000080040000000400000020000080200002000000000000000000000000000000000200800004040000000404000000010040000080000000000000000000010001000020004000000000080000000080010000000004000000400000800000800020000000400000000000200000000000040008000001000000000000000000000000020000000010011000000000000000000000000000000000000044008000800000000800000000000000200010100000000002000100000000001000000001002002000000100000020080001000000000000001020008000000400000000802000021000200040000011000000000000000000400008200000020000000800000002000180020000000000008000000000800000000020100000000000081080000000000004000000000000840000060000000002000000000000000000000000000000000000008004000012000000000000440000000000008000020000000000000004000000000000018000080000002200000000000000800001000300000008000010000004040000000000050300000000006002000004000000001000001000000000000000000420000000000008800800000000000002000100000000004000000000000000000120000400000000c0000100010000000020020000000000000000001000000000000000000000000480004000008000c0000000000080000000000000001000000180100020001200000800000000880000000040108000000000000040000000200c80000000040000000000001000000000800000000000000000000080000000000000000000400000800000000000002000100010000400000000000000004000000000000000080000000000000000009800010000000020010001000044000008100400001000000040020000000000000000001040000000000000000000800000020000800000010000000000000000008000000000000000000000000000004000000020000000008000000000000000000010000040000000000001000000400000080000000000000000000000004000000000004000010000000040000000200000000000001000000200000400000000000000000000000800000002000000200000000020004000000402000000000000080000000004001000008000400008000004000000000080000000000801000000000000000002000000000002200010000004000000014002000000000000000000010000100008100200008000000011001020000000004004000000040020010000054008000000001040002020200000000005800000000000040000000002200a000000000000000504008008000000040000000000000000000000001000080008000004000004001000800008010002080000002000000000020000000000000000000400000000000000244000000001004000001000200200000000000000002000008000000000000040000000000000000080000000000000802100000004200000000020011000000000002000000000000000000000000000000002000000000080000800000000000000004000000000200000200002000180000000000000000000800800000000000000000000000000006040000012000000000080000000400200000000401000000400000300000000010000040000010080000000400080000000000020200000104000000800000000000100000000010000000000008000010000011000800040000008070008000000800000000200000200000000000003000002000100020000140000000000010000000000408000000000000000000000000000000080000080000100a01000020001240000000000100000000002000000000000000000044000a0000000000000200000000000040000000000000000000000000a00000000000000800000000000100000000000000000004000000080000000000000000000000000000000000000000000000000000000000000000000400040010000000000010000002200000008000000000000000000000000009000220000000100008000000000000000000000000000400000000010000008000000000010200000820000200000000000000000000000000000000010000000000040001000000010010000010000000000000000000000200410000000000000800000012100a000202001100000006000004100000000000000000000000000050000000000000040000820000008000000000000000040100000040030000000000000080000400000010180081408008010000200000000000000400008001000000000000000000000000000000400000000000000000000000000040002008000000200140100000000000000000000000000000000000000100000000000000000000000000000000000000040000000000004002000001000000000000010000000000200000000000000004000080000000000000000100101000000000000000000000000000000000000000044100000200000400000010000000000000000002000000000140000000000000000000000008002004000000000400000010000002000000004000000000000003000010000200000000000000000200000000100000000000000100000000000004000000000002002000000000000000000010000000202008000000000020480000080004008000010002000000000000100000000000000010000000001000000010000000001080000000000004000400000000800000000000a00000421000006000000000100c000400000000000000000010000000000800000002000000000000000000000000020000000000400000000060000000080000820004000000000002000029014000000000000000003000000000000000000000000000000800000204000000001004000000800000000000010000000000000000402000101800801000000000000200000000008002000100000000240000000000002400000008012001000000000000300400000000000000004400000000000000000010000000000000000000800800002000000000200000000000000880004000000380800000040000000000104000000000810000000000002040000080000000000000000000000000000400220000000000000000024000000080000180200000000010101000000000000002400000040000200000008040002000000000000000000000800000000000000400001000048000000000000000040000000000200008808000001000000000040000028000808000000000000000301000000002080800000000000000000000000014200020000200010050c00000002000002000000000000400000000100000000000000000000400800000000000000000000000010010000000000000800000001000000004000000000008404000000800200400000000002200000000000002000000000000000200000080000000000000800400100000802000000400000200000080000000040000000090000100004000020020000000001200000001000081200000020000000000000000000000400100000000100000002000000000000400001000000040000000000100008000000000000020000000020000800000000000000400000010000008000000200000000000110000000000000008800100000020000000004000100000000000000000000000100000000000000001000800000000000000000000080000000000000080400000000800600000c0000004000000100000080000820000000000004000000000000100000040000200000000000004088000820c01000000100000020000000000000080002000008000000000000000400000000000011000000000000200400000014000000000000000080000000000020000000000000000000000020000000800000000000000008200000000000000000004000000400500000200000000000009000000000000000000000000000000000000080000108000000200000000000240000000000000000000000600000000004080008008001000000000000000000000880002000000000000001000000004000000004100000000000000040000000000000200000000000400000000004000000100000000002000000002000000040000040000000000000000000400000000000000000201000000000008008110000000000000000000000004480000080800000000000820008000000008000000008000000000a000000000100001000000000200020000000400000000000001008b00000000000000000800000008008022001000002000400000000000000000000000040001300800000000000000000000000000002000400000400000000000090000000000000000100000000000080000000000000000000400000010100000000000020000000002000010040000000000200800000000004000002200010000800004000000000440040000000000040002000000000000048004080000000800000000000120000000200000080000400000010004000004000000000000000000040480000480804001000000800000000000000000000010000040000020000000000000281012000400010000000041000000000080200000000200600000000000001001000104000000001000000000000000020000000000080044000000b00000000000000080000002000000000000000000040002000000000200000010000000000000000000000000000000000000000008000000000000048000080020040020020000000004000100000000001000000000000000008000220001000000000001000010200010000000000400000000800014000000000100010000000000002000040000000000000000000000010100100000000080000000000000088000104100000000000000000100000000000000000000004000000000000008820000200000000000000000000000000000000004000001000000000080000000000000000000000000000000000400302000000000000000000000000000000c00210000000000044000000420000000400000000000000000000000000000100000000020000000080008090000000000010000020800000000020000004000000000800040000000080000100080000000020000000800000000400020a000000000000000000000000001010000000000006000000000000010000000000202000000000000000000000002200002020000000000000000000000180000000000000000100000000020000000040000000000000400000800000000000000000201000200000000014008008400000000080001000000100000100000000000000000004000000000000000040000000000200200001000100000000000000000010000010000020100000000000000000000000000000000000000000000000000000004000000000100000200000000000000010200000000000100804000202000000000100000008000000000000000000000000000000040400000c0000000000000000002001000000000000000000800000001000020400000100000400008800204000000020001004000002000000008000000000080000000300000004000000000004000000000040000000000020000010000000c0000001200044000000008800080000000104000000100000000000000008000000040020810000000000000000020004000000000000008000000200100008000008000000100000020010800000004000240002000000008000000000080800004000000010000000000101100000020000002001000000000000000010000000000000000000800000020001000022000601000004000002002000000008000004000000100000000000108000000000000000000000000004000000401001000000104000000a0800000000020000000000000000002001000004000200000000000800000000000000040000000000000000000400010000000104000000000008000040000000000000000000000000000000000000080000000000400200080000800040000000804400020000000000008000000040400000800000000000000080000000000000000010400000000000000000000000000000000000040000000000300108010000000020000001000000020000000000040100000100000000000020002000a0000000000000100100800000000000040000000008000000008000010000001000000040000408800008000001002000000000200402020000000001000400400000000800000000100000080100000020000000000022000001000000000000000000000020000000022000000040200000000000000000000000010000000000810000000020050040000002000008000000208000000000000000000001000030000000005000000000000040040000000000000000000000000000000000000040020000010000100400001402800000002110080000000000000000020000000004000000000000000000012000000000080000000000000000000080000010000000000000000008000000000008020000000000204c00004000002000000000000000000080000000000400040100000000000000000000004000000000400040080004000000000020000002000000080c0400000001000080050000000020400000808000200000004000400040000000000000100000000008020000000000008000000000001000000000000000000000004004040001402010000200000020080000000000100000004800001008100000100000004000100000100408000000000000000010040080000000010000040000000200800004000000080202020000080000002000000000000000100100000100000000000002001000000000000005000000220000804000000000000c000000001000000002000008004420000008130000000000000400000000000480000400004200000402200000080010100a0000002000018000000010000000000001101082008000000000000000000200000010000000000004800000008000200000000000000000000000008000208000100000c00000000010000000000002000001000000408000000000010080000000002000200008002000040000000000000010000040002000000800400400000880000000000008001000000000000000000000080000000020000000000000000000010000020000040000000000004840000000000000100000002000020000000004100400021800000000000040008020012000000001000000000240044a000088004008000002024010000000200002000000080000000000800000004000010000002002000000400000000000000000000080200000000100000001000840000000000000080000000000000000002200900004000008000000020000000000000000000000000000500000002000102000004000000020008010440022000002000000210200000000000000000000000008010000000000000000000440400100000000000010000000000000000100000000000004000000020000000000000080800c00080010880008014000000000000800000000000004000000000000110000000210000000400000000000000040000000000000000000002088000000000000220000800000044000000000000000000000000000000000000001001000000000000000800000000000040010000400000000001200000080004000000000000000000000000080000000048000000020108000000000000420000200200080000001040000000001000100000100000020000000000000082000000001000000002000100000000000000000000000090000100000000000000400004000000000000000a010000800000000084008000000000280002020000040000008000010000001002000000200102000008000000000800008000000200000000100002000000000001810100000000000080020010000000000000000000000000000020800040000000000002000a02400000000000000000000008000000000000001000000000001400000000000005104000000000800000000000088000000000000000000000800000000000000000000000000000000008000000004000200000008000000010000000000001000000000000000000000000000002088000800000000000002000000000100000000000800801001000010010000000000000000000400400000000000000200000000008820000000040002000000000200400001000000000000100000000401000c001020000000880000000200008000000000000000000001000004000000004040000100004090000002000000000000000000000800000200000002200000400a004000400000080000002200000004000000010000000000000000000000000000000040020000000400000000280002000100010000000100001000000000020010000200000080044000000011008a0000000000000000000280000000000000800800000000100040102400000000000001000002000000020090000400000000000080000000000200200000400000040002000000000001000000000000000000004000000018000404000000001000000000008004000000000000801000000008800000000200040000000000004000000000000000000000000000000001000000001000000000000000000000008000000040000800010000000000000000102001000000001010000000000989200000000800008000000000000000400000000000800000202000083100010000005600000000100040000800000000000000010100000000040000400000010008480000000000840010001000010020000000020000020000000000000011100001000200000000002000000000000000000000402000000000040080000080108400200000000400040000000080000000000040002000000000040000200000000000000800000000800100200040000000000000000020000000000000000000800000200000040100000000000000400000000080088000100000000002000020004400010000080000000000010000000000000080000000000802200200000010060040000000000008000100000000020000082004400000000000001000080000000200020000004010000000001c00400040400a000001000400200800400000000000000001010004004040000000000100000008000000000000000000800040a0080800000800000201800002000070000000040000411080002000040000180002000d00000000120020000000000001002400000000000000000000000000020000000000000000000004000000210000000000000804800000000110000008224002040000000000008002000000000000000000000000000000000002000000800000000000100001010000000000001000000100400000001000000000000000000030200000000060000000000010000200000000000000800000010000100000000000000004000024000000000000210000000000000000001200000000000000000000000000000000a000000000000004000008000000000000000008020000000000000400000000020000020000000080040020200090000000000040000000000000000000000000020001000000000000040000010040004000000000000c00000000000000201000000000002000000000000000000000000000010000000000010000000000000081800000000000004010000000000800000000000000008000000000008000000010000000000400000008000000000000000000001000000408000000000000000000040002010000c000008002010000009000800000000020000000020004000080c00000002000080000000000000400000000000800000000004000400000100001000000000000004000000000000800001000000000010000080000000000020000000400080040000000000000042000000000000000040000000000000000000001000000004000000009080000000000014000002000000c00000000000014000000000802000004000000000000000000000000000000000000000100003080004000100200200000000000040000000000000000000000000000000020000000000000001000000000000000000040002000000000000000008800100000001081084000000020000020000002000000000020000004081000000000000040000000000400000000020000008000004000000010004010500100004000010041000002400008800000000100000000008000000040830040100000104000200000040000000000001000008400080008000000008000400000000000000000800000000000800000000000006000000004000410000000000002000000000000000000000000000000800000020000800000000000000000400000400000000000000200000400000020000001000200200000200000008020000000000020000000080000040000000000020000000000000000204001000400000080000000000000008100000000000000000200080400000000000040008000000000000000100000040000000000000000000000000000042100000000000030000000000000008000001000000008000000000000000000004200002000201200000000010040200002010800000020000000000000000002000000cc00000000030020000800200104080000000000000000001000000000000000000100002000000008000010000000020000008400000000000000040000080000008000000200000000000040008000000000008000000000000000000000000000000000000000208020000010000104200100000000010000000000102080000000200000000000000004000408000000000000000002200000400000000001000000000002008000000200080000044020000000000000000000202000010000000280000000010000000000600000400000000880000000001000000000002100104000000400008000000080800000002000000000200040000000004000008000400002040020000000000210000000000000000104002000800000000000010000000000000000000000000000000400100000000000000000100000000000000000401000000000000000210088000000000800200008000100840000000000400400000001000010000000200000880020000000000000000400000a000000400000400200000000000000000000000000000000000080004200000000000010000000000002010800000001000000000940008080000802000000000040400000000000000000040000000000020000000400081088002082000210000100000000800100408110000020004000000000000000000000000000000008000000200000000800000000000000000000000080006000080000000000000000000000000000000004010400000000010000800000000000000080000000000000804002000000000000000018400000012000020000000000004200010400000000000003000000000000200000000000000000000000002000000000000000001100000000000204000000000000800000004400100000000000000002000000000000000000000000000120000000000002000008000020800000000000000400a0000000000000000000000000000000000000000000400000000000000020090000030000000000000000000010000000000002000000110000004000000000000000400000000010000000410000300000000008000001000000020000100010004000000801000000000000000000000000000000000000080000000000000000080000000000000000010001000000000000000000000000100000080000000000010000000800001000000000000020010000000000000000000000000000000002100000300000004000000000000204000800840000000001000000020010080000000000000004002000000000000000020000000000002010000000000004040000000000108080008004200004000000000800000000020000000000010000000400000000000000000000000800000800000000000400000840000400610000000420000000800100000000000001000800040004000001000000000000800000000000000180000000008000002000000000008010000004000000000000008000c200000000000000000000000000000000800000000000000010000000001000000000100080800000000001000100000100000200000000000000000000000000000003800000000000000000280000000000000000000000104000000000400200040000000000800000000000000000000000000000000008000000000000000800040000000000020080000010a00000000020000000000000000000290000000000000000000000000001002000082000000a0c10200000000000c00000008001001002001005000101000000021000000000200000000000000000020200000000000800000800000042000020000200400080000100080004100000800000100408404004000088000000000000000000000000000200020000000100004200400800000010800200140002100040000000000010000000084000040000020000008100000000080000020000000000000080000050000018001000100004000000420000010000000004002003000000606000000000000000400000000000030000000000000000001020010000004004000000000000800000000080000000000000000010008000011000008000240000000000000008002000002040000000000000000200800000000100000001000000000401200000000000088000100000000000000060000000010a00000008000002001002002000400080800001000000200000000000040100180000100400800000000004002000000000000400000000400000000000000200a00000400440001800200000000100080080200100008008004000000822009000005000000000001000000040000204200000100000000000020100002000000000000080000000100002000041000004000000000000000000080000000000000000000200000000000080804000000000110400010000000000020000000000000800100000204000010004001000000000080000000008000000010000004000400108000040000000000000024000000810000802000000000000000000000000002080000000200000000000000000000000000000000000000200000000200008200000000000080002000000810000400000000000000000000800001001000008800000100000010040000100000108000000400000000800000000000000000080002000002000200000080000040001000000000000000010000001000800040080000000000050001020000000100000000000020040040200000000000000000200000000000080008000020000000000000012000002001000040000004000000000000000401000000000000000000200000000000000000000000000000000200001000000000000000004000400100000002100008000000010410000000200000000000080000000020020000000000200200080000880000010010000020800040000000000810100000020000060000000000008000041002004004000100004000000000800820400080000400000000000000000040000000000008000104000000000000000000000000000088002800100800000000000000082000000210010208000000000241004000000c000000100000000001020000080000000000300000000000000000000000000000200120008004000000000000000040000000000000000000000000000300000000004000404008804000080000000400000000004000000000000140800000400000004000402018000010010081000002002000400810080000000040000000000080000000000000000000080008008000000048000000000048100000000000020000200020001000040000100000000000000010040000000000000000000000c00802800000000000002002000400000c00000008000000300000000000002008100080000000001000000000000004020000000080800000000004200000020400240000004000031000200010000004000000040010400004008800000000000200000400000000000020080000000200000002000000000000100008000000010000000000000000800000000901404400000000000022001000000004001000000000000101080004002100000000200001000000000040000000000440000000080044000100008200100000000048020000000080800000000000000000000000004006000001200008004010000000040010040004000702000000c00020000005002400000000000000000000000000000000390000000443000000004801000000001022200100000000402000000040008000088000100000000000020000000000000000000001c00000000000004000204000004802008408000000000000000000000004000000000200000000002000000000000000002000000020000000000020000100000400000000010000000400000800000000100000010200000000000082280000000000000800000000000901000000200401000900000002000000000000000200000000000008000080000020000000022000000000002000000000000020020000020000040000004100010100000200000020000000000002000000000000000000000406000000004000008401000000001000000000008040000000000000000000800080000000000208000000000008000000008000800008000000000000040000000000000100000000004020000004000030008000010002088000112000000000000100001000800000001000002000000000000400000000018000000000000000000000000000800085000000002100211000000480000800140080000000000000000002000000000000002000000000000000008000000000000000001000000200000800100040000000000000000009000000400000000000000000000000404000000000000000000000002000000000000000020000040000000200004000000001000010000002000000000000001010008000000000002000008200004000000000000000820200000000020000010000000080008000000000000000000800000000100000200100080c40000008000080020000000120800000000000000000000000000000000000000000000020000040000000008000000000000000000000010000480000800000020000000000000000100200200000002400100000000002009000000a000000000000440000000018000240011800000000000040200200000008000140002200000000000000800020100000100008000000000000000000000000000800020000000020140000010800008000000000000000000000000000001000008000010000000002044008000000000000000800004200000140000004000000000000010000001004002200000000080008120000000000000400000080000080000000000000000000000800004000001010000010080000000006000000000010120000000001100000000000070000000000000000040008040000000000080000000012000000000108080400000010020000020000004000000000000000000001000080000000000000000000000000000000400000000000000110000000000000000000000000020000000000000010000000000080000480000000000002080000008000000000000000000000010010000000000000000020000000800800000010000080000100004080008400000980000020000004000204000000000000000400000020000004000000800000000000002000000800800008000020000000000000000000480000000000080000100004200000408000810400000000101040000008000008000000000000001000002000000000080009004001000801040000080000000200000000800000006000202002004000000c000008000000020000120080004004000001002001000000200000004068000000000800000000801001001400000001000000008000010200000000000000004002a004000000002002000000000008000009044041002400200080000000020008000000000000000000000002000000000000000200000100000800800000000000000400000000000000004000000000000000000020001000200010000000008000080000080000400200100000800004000000000000001000400000800000004000300100004100000200001000000000000200800000000000006000000400800440400000000000022000001000004000200000000000000008004000200000000400080900800000000000000000400020820000004000100000400010100080000002000000080000000000000102000000000000004000400080000000400020601040000000040000100000004800021080000000000100000000001000000000100000000300000220440000000040011008000000000200000004000080000000180108100800000200000400000040c0008080000001000800000008000008000800000000000080000040000000040080040020000102400000000020002000040400000000000000008000000000400000000290000000008004000000000000000001000004220000004002011000080004a02000000000800003000000004000000000000200000000000002040000000000001000000000000000008000000060180000000000010400800000000080000001104000002004008012012005000000000000080000000000000000000000000000022000200000000008000040000001000000000500000000000000000800000100000000400000401000000000080000000000000000000004400000000000000001000000000000000014040000002000000000100000001000001000040000000010400000000000000000000000000000800040000000000000020000800000000000000000000001100000000000000040000200000000000000000000080000000000000080000001000008200000000000044000000000000000000000000000208000400000000000800000000000000000440000000004100000000980000400040000404002100000080000020020000000000000000000800000000000000000000000000040000000000020500000020000200000000000004000000000000002000000000000000200000000000840804004000000100002000040000000000048000000002000100000a0040002000400000a000000000000000000020000401000800080400400000010000001004000044010208010090000000102000000000000040100000100080000001000000000040040000000004000100000000000020000010000000000000000000000000080004002000000000000000000000000000000000000000008010000000000000040000000000000020000000101004000000000000000000100000000040200000000000000000000002000104008000000000000000000004000000001020000080000000000000000020000001000280000000000004000008000000000900000000000000000000000002000000020800400200000000000200000000000000000000000000000000000000000000000040000000010000000000040000020140000000000000002000000200020010000004000084000000000014000000100008000040000000000000000000000000050000000000800020000000000200020000000000000080000100000010000000000000000000000001000000000000000000000002000000000000008080110000000000000000000400000000028008000000000000080000000000000000000002000000000400a01000008000000000000000000000800000800000000000002000001000000000000804000400000000000000100000008000000000000000000000080008000000000000000000000000000000000000000010000010000000000000000000000000008000000000001008000400000000000001800400000000004000000020000000000000000018a0000000000000000000000001942000000000000000000001000800000000000008000000000001020000102800000000000000000000004000100200004000200000000000000000000000020000040000000000000002000080004180000000000000400000000000080c0000000000000000001000c4000000000000800010000004000000000000000024100008000010000000000018000000040000000002000800000000401000800000000000000000000020002c0100000802108000004000000000000000000000000000000000300000000000000001000000000200000042000000000000008000000000000000000200200108000000008000000000000300000000081000010000000020000000000040000000000000000000000000002000000000000000010000000000000040000000004048100080000001000080000000004000000000000800100000000000001020000004000000000000008000000200000000080060020000000040000000000000200000000000000000000000000020000000000000000000000000000000000000000202000000000000000080000008000000000000000000000000000080000004100000001001001000000000000040000000800000000000000200000000000000001800000002000002000000000000600000800000000000200000010000000000000000000000000000010000000244000000000002200000000000800000000000000004800000000000000000000220008010000040000000000000004000002000000000000000000000000000000000000000000000000000004202000000800000080000000020000000080000010008000100002000004400000000010040000000008000000001000000000300000000000020012040000000002000000200500000020800000000008002000000000001500000000000804100000000040a000800000100000000001800000000040000000002000000000000080000000000000100000000000200000000200400000000800000000000000000020000040000002100000000000000000000800100000000000010000000800000200000404008000000000000020000000000000020000000000000008000400000000000000000000240400000100001400000000000000000000400000000002000000004200400000000000200200000008000000000400000100000000020000004800001000000000000002000000000002000000000000000001000000000200000000000000000400080000000000000000000a00000000000000820000010000000000004000000000200100000800040000010000000000000000000000040000080000000100080000004000000000000000080000100000020000000000000000000000400040000000000040020100000000000000200002000000000010080000000004000000000010010010000000040000000000008000000000000008024000000000000000000000000000000000000100000000000000008000400000000000100000a000000000000200010000000000000000044400000000400000000080000000000010002000000c000000040000000880000000000800000000001000000000c00000000000000000000000008000800040000000000400000008000408400000000001000000000000200000000000000000400000008000000000000000000000000000000000000000000001800000000020082000000000000000000001000400000008000020000000800000000000000000000000000040000000000000020000100000002000000000000000000000000000000000000002000000000080000020000000200000002000044000000000c0200000000000000000000004800008000000000000000000000000020000004000000080000000000010008000000000000000000000008020008000000000008000010004100040000000000088000000000800000000000080000000020000000020000000000800000000008000000000800000000000000000000000000000000000081000000000000000000000000000000080000000001082000000000001890000000000002100100010000400020080002000000000000008000000000000200008008000008800000004000024000000000804000010008008000000000000010000002000200060000040000080000000000000200008000000000000000100480000000000008200100000040000000000000000001000000000008400080000000000000000000020000000000000088000000000050484000000000000000008021401000000040000002000000000000000000000000001000000000000100000000000a00000000000000000000000000000200000000000000000000001000000004004000000000000204100000000000000400000000000201000000000000000000000000000000000000006000000000000000000000000000000000000000008000400000100000410100002000000000000000000000200000000040000000000000000004000000000000001000040000100001000000000400000800000000000100000000000800000030000000000000080000000000010000400040080220000000000000000000000000400000000000000880000040000000000000000000008003010004000000000000000000000000000000000000000000002000000000000010000000000000000000000a00000800000000000000001000080000000000000040820000000000080000000000000001004000000000000000020400000040000000000000000000000000000060080008400000000000000000000000000000000000000004000000200100000000008002000000000000008000000000000040082000000000000008000000000001020000800001000040004008000000000000000000000000000020010000000000000004000000000000000000002000080000000000000800000000000081200000004000000000000000000000040000000000100010000000000000080000000000000008000010080000000010000000008000000000000020000000000004010000000000000000000000800040000000002001000000000400102000400000000a00000000080000000000000800000000000006000000000000018000000000000004000000000000000000020000000006000000000000400100021800004000000002000000100000800000000000000000040010000004002000000000000000100010200000080000000000000000200000000000000000000000000080000000400000200000002000040000208004000001000002000400100000000000000400000000000000800000040020000000000000000000000002102000300000000000000c000000000081010001000001002400400000000840000100000001004001000002000000400020000000000000000002000000000000000000000002000000000000000400000000000000000000000000000000000003000000008000004000400000000200000008000000000024400001800000000010400000000000200000000000000000100000100200000000000000840000010000100000000000003000000010000080000000000000200000000000040000000000000002400000000000000000000000000000000010000000000040000200000000000400000000000001000000000000000000080000008000010400000000080000000000010100000000000000000000003000000000000000000000000000000000000000010000000000000000000040002008000000000000001000000000000000000000001a4100000010000000000020000000000100000000000001000001004002000000200400000000000000000000000000000000080100000000001000408000000004000008000000800000000002000000000000000000000000008000404000000000001080004002008000000008000002000000500000000000080000100000580000000000000800010044000000008020200000000000020000200200400020012000820000000000100000000000000000000010000000000000040001000000008000004000000000000800000000000000010000000001000000000000000200000000000000000208000000000140000000000000000200000000200000000000000000000002000000000000000000000000000000000200000000200000002000000080200008000000000000000000000000000000000000000000088000000000000400000000000000100040400050020011000000000200000082000000000050000020000000401000010000000208004000400000040400000000000100000800000020100081000000000000004000001004008000200000000000000000000000000020001020000000000480040000000080420000020080040000000000004200100110000822000020000440004000090000000000010008002000000000008000000000000020000002000004000000008042000000001000000204000000000000000200000220100000000400000004000004000000000000000000020008000800008000000000000000c0000400100000102400001000000000000010000000020000000000042000000000000100010000000020000000002000000004800008000000000000000801000000000000000000200101000000000000088002002400000000000000002000004002000000000000000200000000000000020000000000000000000010108001480001400000000000010002000000000000100400000000200000000000000000002000005000004100048020000000000000040101000000000000400000880020080000000008000000000000100002000000000000000000000000000000000000000010020000200000008000000000000000080000000400000020000040000010000000000000040020000001008001000020000802000000000004002000000000000000080001000000000000000000000000000000000000002000000000000000000000000000004010001000040000000000000000000000000000000000800000000000000008000000040000000000100400020000000c000001000002000000000018000002200202008004001000040000001020000200000000020000000000000000101000000008000400004000000080000000000000000000000001000000000040000022000004000000020000000000000000000001000000000000400000800000000000000000000000200000000200100000000004000200040400000000800001002000100008200000000000000000200000004400000100010000000000000080000000000000001300808000000000000004000001000080000000000000000000000000000a00800008000000000000000000000000000000000000000080004000000000000000000008810000000000000000000000000000000000002000000000002100000002000000000020000000000000008000000000000000000000c0800000000000000000000000000000002000000004000000000400000000000000000000000002000000000100000020000000000000200000000000000000000000000000200050028000040000400000000000000050000010000080000000000010001400040000090000000000000000200000000000000000400640000000000100000000000000000000000000820000000008000010000000008000000000001000080000000000000000000001014000080200000010200100000002000000000000000050000100010080000202008200200020000100002100000000400000000000000408000000000800020001800088004000000000000002000010000000000000800000001000000000000000000000001020080040000000000404000040100000400000000000000040000010000000000000080008000000080020200000000008000008000004000400000000000000024000000000400010000000040002000020000000000000002001000000000600010000800200000080800800000020000000000000000040000020000000000000000200000100000000008000000008000000000000004200040000000400000000000000000000200000004000004000000030001008000002000100000000000000800000800000000000000000000000000008100000040000000004000000000000000000000002008000000000080000000004000000400000000000004000400000000001000400000000200001000401000000000002000000000200000000004000800100000020380040042000000000000000010000000000040000040000000080002102000180008200c020200000000800000000009000000000000e0004001000000400000401000800000001004010000000204800002000000000801080010800002800200000090c0804000000000000000001002000000000000020000011010030000004002808000000800008280000000080000040000000000880000004000802000000010000400052000000000000000000410000000000000400000000000409c0000000000002001002000000400010000000000100000040000000020040000100000080000000004010001120800008024000200b0000000000000400000400080000000000000001000000420000004000003000200800000200000000084000040000004000000000049000100020000000000000000000000410000000400002001020000000008000000802001000000000000020040000000880000001800200000000002020000008000400000000004003000000000000000010000020040000008000000000000000000004000000000001000000001000000000200200000000010000000000000002210000000200008000000000000000000800000000000000400201000004000000100088004800000400000000000080000000000200000200000000800000000000100000000002000000000000000000000000000000000000000000001004002010000000400000000008040000008000000000000200000000001000001000000001002000000000000004002200000000100000014000004c00000000080880408004000002000002000000400300080400000000000000090000008008000004000000000000000000000400260880000000000000000008020000000000008000000000080400000000000000000001000c000400000000000000010000000000000000000800002000100008004030041020020000000004004002000100000002000004000000400200800000003020000000000000000000000000010000000000000010000000100000040000400000100000400010000000000000000000000000000000000200000000000000000000000000000000400000080000000000000000000000200000000000000020000200000000800000000001000001000000000200000000004000000000000010008000800000000000000000a08000000000288000004080000000000000000000000000000000100800000000000080008010000100000004001000002001002000000000000000000002000000000000000008020200000000000401000000000002000000000400080000000002000004180010009400800000000000000000020200000000200000004002000200000000000100000000020040000400000000040804400000000042900002002100000400400000020080008000000080400300410810001400800020090200140010000002000004000028002000010200000000002000808000000000100000000000000000010001000000000000004000000004008800000010010000000000002000000000000800120000020000000a0060000000000000000000000000000002000000000108000000000000000000004000000000400011000000001020400001000004000000100000c0000001000000000080300000000020008100008000000000000000000000000000000000000000000000190c00000000000040100150008008000020000000004000001000400000001000008000000000000100000000800c002100000000000000000000000000000000000000002000000000004000000008000010080400000002000000000000200080600000002001000000000000000000100020000000000000000000000400000000000800000008008002010000000004600000000000000000000000000000008000000000000000080000000100000008000000202001000100000000200800000020000120000000004000000120000000000004040108000000000000000000090400000000000040000000004008000020000000000000280000000000010000000000000000000828000000000004400002000000000010000000000080100000000000000000000000000000000000040000008000000100000000080002040000000000004000002000108100008000000100200020000000000000000000000000000002000000000000000000000000000000800000000001140082000000000000000010000000001000000000000000000010000000020000000000000200000000002000080008000000000000000000000000000100000000000000000080200000000000000b00000000000000000000000080000000000000002000000010000000000110000080200000000000000000008050000400000000000040000000000000000040000000100002000000100001000000200000000000000000000200000000000000001000000004000004000000000000c0100000000000000000040000000000000000800000800008000000800000000000010001020000020000000402020010000000004000040000000010000000000082040000000000001000400420008000410000000000000080000000100000000000000080000004000004000000000000014000000180002000000000000000000008000400080008100000000000000000000000000000840000000010000000000000000000000000000000400000100000000000000008001000000080000200000000040000000000000080000000000000200000000088040002000000000000000000080000000000000100000000000000008000000060000000010000000000000810000000100000000000000800000000000010000108400002001000020000000000004044800000000000000000000000000020009002000008001004800000000040c0002000000000000000000000000120008000000000040000000000000104000000000020400004000000000008000000000080a00000000000000000000000000000002000000000000008048000000001080000401000000000000100000000000000080040001000020800000000000080200000000000008100000080000100001000000000000000000000000400000000000000000020000200000000840800002400800000000000000000000000004004010000000000000440200204000008000240800000000000000000000000000420000220280000000000000800000800000900800000000000000000010000800200000000800000000000000800000800000000000000000808000000000081048000000000000000000020002000000001000000000000200000000400000000000000000002804100000000008c000000200001020000000000804000000000000800008000088000012200000000000000000000000200000001800000000000000000001000000000000000200000000000000000000000000000400100000000000000000080000400000000100000000008000600000000000000000000000000000000001000000000000000000000000000000004000000400400000020000000000000000000800000000000000000080000010000000000204804000000000000000000000000000000400040000000040120100000000000020002000000800000200000000800000100000020080000000000080300000002010040000100000040000080000001000000000040000000000000000008000000080000000380000200100000000040020100080000000000500000000000080008100000008000000400000100100080000100000000000000020000000000014080000000000018000000000000000000000000000000220000004000040000000200408200000000000020000000040000001040080000000800002200000000000000000010000200000000000000000000000000000001000000000000000000800000010000000000000000000002000000010080000000000000000000000000000000000100000000000000400044800010000000080001000042008000000020000000000000004040000000000000020400000000000810000000100000200000000000000000004001001000000000000000020040000000010000000000000400000402000000000010008000000000001000000000000000400820000000001000000000000004000000000000004010000000000000020000000800000000000010000000000000000000000000011000000040000000000000000000012008000820000000000200300000000000300000000800000400000000208100000000000000000000000000000000000020000000201000000080000800000000000100040000000004000000000000401000800000000000202008008000000400000000002000004000000008000000040001000000000000800000000200200000000000000000000020000022002000002000080000004000010000800010002000080020000000040000000000000000000000000000000000000004002000004040000000002008040000020020000000000800000000000000200000400000001000008000000000000001002000000000002000000200200008000000000010100402000800000088000000000040000000000000000200008000000000000001000000000080000400400000000000000100000000000000044002000000000000200000000000040100000000020000000002000000000000001200000000000000000000000000000002000000000000000000000100008000000080000040018000002000200000000000030008000008000402000000000000000000000000000000000000000000000000000000008000000000000000000000800000000000000000200000002000100000000140804080004000400000000000000000000000000000000000800800000000400000000141102040000000080000020000000000040000400004000000401000000000000600000000000000000000000000000000400040000000080200000000000000000000000000000000000000000020040000000000010000000430000000080000000002000000000000000000000400080080000000000000200000000400000000000080000000000000000000001000000004100000000000004002010000040401008000000400000000000000000000000000008100200000004000000000000000001000000080000040000000000180000000010000000000800000000000004000000100000002002300000000001000400000000000000000002002000000010000000400000000000000000000000100000000000000002000000004c0020000000000000000000000000000040010080000400100000800800000400000000000080000000000000100c0040000004000000000400000001000000000000200000000000000000000080000000040000000000001000080000000000000800100000008000000000000000842000000000000400000000080080020120000000000000000000000008000000010010010014000000000000008400000000000000000080000000000008000008008011000000020020000000004004000000000000000084001000000000000000000000044000000000010000000400000000000000200000000000000002080000000000000020000000000000008000000000002002000000000080000000000040100000000000000008004000000000000000000000000000800040001000000000008000200000001000040040000000000000000000000000000000000000000000000002200000010000401000000000100002000080000000001000000000001000000040000400001000000000100800024000010000802000000000008000000000100200000000008000020000000000100000000000800480000080040000000000001800000000000002200000000000000800000000000000000800000000080000006000000000000180000500000000000000000020000000000000400000002000000000080040000004002200000000100040000000000000000000040001000000000000000000000000140000000000400000000000001200800000000000020000000008000000100000000000000040000000000011008000004000004000000000010000000140000000020010000000000080000000000010000080000000000000000000000000000000000000000000000000000000000004000000200200000000100000080000000100000000000000000000000000000000020000040000000000600000020002000000000800800200000000021000100000000000000000000000200100080000008010000000000000000010000000000000400000000000000012800000001000831000000000000080040000000100000000800000000000040100000080000000000000000000400000000410010000008040004802000000108001000080080000000028002000000000000004040100080020010100000001002040000008600001100000008000024000000020000800000100008000000000001000000000001004000000000000011000088000402040000000000008002200100808000800000100040000000000000000000000040000000008108030000000000400000000000080800440000000290008100000000000000000100400000100000000000000000000000000a01000000000000000002004001008000020000000000000250000000000000010a08000000000000000000000040800040004000020000000011000980000000000010000000000040011000400821400000000200000000200000000000000000200200000200000000000000001000000800000000004000040000000000008010000000000200000400000000000000002000000000001000000000000040040000100400000800010e0000000000008000101080000000004001200000000000040000000240000000000000000000100002000000010080000000000002010000000000000200200000000000000000000000000000000000004800100000000128000000000000000000100042100000000000000000000000000000000000001000200000000000000100004000000000000000028000000100000000000000000004800600200000080000004000000000000400000000000000000000002000200000000004000204000080000000000000004008000200000001000000000000000000000000000000008000000040000000000000040011008100400000400000001000840000000000020240000000003080002000000010000140000480000008004001000000000000201000808000000040002000000000000408801000000000006000000000900000000000000000000000000080010000100000000000000010000000000000280400200000001000000000002000000000000000000000102000004008000010000002000000000000008001240020000000000004000102000a000000040000000004000400000000000000000000800002000030000000000000040400010000208800000040000800000004000100002000000000220000000000000000000000000000010008202ac018000000000820000000000108000000000820010000000001000010000000004000000000000000000000000e0000000100080100080000000004000200000020000061000000002000000000000000000000400000000400000000800002001000000000810000010000000000000000080000000c0000000004020000000080002000000000002000800002040000000000800000000000180000200000a000800000000000000040020040000804200000000000410000100000082000000000c000090020042002000000100010000000000400c000000000040020000000000004010000000000000000000820010008020000004000004400004040000880000000000888044002400000000000001200000008000200001004000002000000000008000004000040000000000000004400000000000010000011220012000000000000020000000000000080040200000010004002000000080000000000000800000000000000000002000000000002005800000000008006000020001000800000800000000000000040000000000000004000002000000000000000000000000c01000000000000600000000000000000000000000000000000000021000000080008000800000800000000000000008000000010000100000000200000000000000000000200000420010000000002000008000080000000120000000010200000000000080200400000000040000000000001000004000000000040000000000000000200000018000000800000004000100000000000080001000000000000000140001000102000008000010040000000000000000002210120000000004000000000000000000000000000000208000100800050010002000000000040020000000008002000008000000000000000042300200000000005008000002082000000000000000000000002040000000000000000000000000040008400020200000001000001000820040000000000080000000080011054000021000000000000000000000022000000000010000000040000120010040100000090200020400010001000000002000000020000000040000000001000000000000220010000010000802000800800100000000200000000040000010800000000200400000000200000000008008020500000000000000402000000080080200008000240000800000100000100000000000002000100000010000000040200000000000000001000021000000000100200000000000082000000204c00000000005200804004000000080000000010001004000000000200002000002806984000004008008402000000001180000040000000000000000000000400000000000001000000000004200008020004002000010088000000020010200000010000000404000000000400080000001000040000000000000008000000100000000000000000200000000000004c0800000102090000002004200000000000f000000000000220000000000000000000000c0100000000000000000000000000040000001200a0800040004000010000002000000040008000000008200000000001000000000001000000000000008000000001010004000002020100000000010010000024000000004000000000020800080021002002000000000000480040000000002000000000420001200000100000000400000400000020010000000000090400000000001100008004200000400800003200180800000000100045400000000008104400100000020000000009100000100000004000000000004a0800800001082000002000002400000000000002020000000800000000010004000000000000488000020102000c000000000001000000000800080100000000002200001001000040001000000010000000000000000000010000000000000000000880000100000002000000001000c010000000400000000000000040001100040000000000008800000001000000008400000000000010000000000001000a000000888000002000000000000000200000000000004000000000200000000000008040000200000000000008000040000010040000040000000000204000000000004000000010008001000000002020000100000000080020002c0001000000000000800000000000004000010000008000000000000040000000108000100000001880030000001000000000000000000400001000000080400000000010640000000000841000100000002200000000802400000000002080000000000400000000800080000000000100200010001000041010000000000100010010000000600000040001000000008000880000020000002010000000008400000400000020000000110004000000000400010000000080000000000040000000000000000008800000000000220000000000a44000004000000100000000040000000000000000000000100000000c4000000000000800000000002000000000000000040010009000402000100020020260002004002040000000000002000008000008000000008010011002000200000000000800000000000000080000000000000000002000000000000800010000000000000000000800000000000080004000000000000000000000000000000000000004002000200800040000002000000200000001000040000000004000000000000000400002001000001000040000000204400200000000002000000600000202000000000000000000000000000010200000000004000000002000100000000002000d000000000000800000000000000000000000400000000000000100010000000000002000010100008000040000000000000004009000004000000000000000000000000000000004000020000200000000008000020000200000000000000000000000000000000100000020000000000000000004000000000021000000000000002000000000000000000000015000010000000000000006000400010000200100200000000000000000000a00000000000042080000200000000000000800000000000100000000000000000000000000008010200100000000000080400800000000000000000002000090000000000040000000040000000c000000000000000800040000000000000000000200000000800000000080000000000800080060000000000000000000080080002520000000000021000000000001a00002000002000200050000000000400002800000000000000000000200040000000000000001000000000000000000000000008000000000002000000000000000410000000000400000000000000000410000010000004000000000000000000201000000000800000000000000080200000100000400000000000000010001002000000080014000000000000010820000004000200000004000801800080800000000000000010000001000000000000000002200000000000000400000000000003000000000000200000000004002800000000000000000401200000040000000001004000040000000000040100010008000000000004000400000000000040002000500000000000000000000000000800000100000000044000000000100000000020000000000500000020000000801000000000000002000200000080000000080000000000000000080000000000004042000000080000002100000000000000010000000000000000000000020000000080000080000040200011000022000000000000004000800180000100000008410400200000080040201000000000000020000040000000000000004100040102020190000000c0004280100009000000000800024000000000000800200002099000000000000000000000000000001000002000008000018000000000000000000000000000000000000080000800000000000001204100100000008008000000000200010000000000000008000000000000000020000000000000000000108010000000000000000800000000400000004008100000000000000000000c000000000000000000000300000000000000000000040000000000100000000808008020004010008000000000000000000000200000000000000000000000810008000000080042000000000008800000000400000000002000004000000000000000000009000000008000001000000000008100000008000000000000002000000800000201000002001800000000444000000004000004000010000000022000300000000080800401000000802088104000000400000000000000000000000000000000000000000400000000000801000000000000200000000000100000000000020200000000000000000001000000000000000000000000100000000000011000800000000100000001000000200000000000000000000080000000002000020000001000000000000400020040000800000020000200010000000100010200000000000000010010020001000040000000000000000000001000000004000000800800000000001000000200000000000000200000000000000040000000000000000400000000000000000200000080000000000000000000000082100000208000010000000004004000100000000000000000000000044410200800800100400000000020200200080004020000000080f0000000100088040000000000000000000100080000000000000004000000008000014000001000022010000000000002200000040800000004040004000400000000010010000100002011000400200000000000000000001000000006000000000000000800020000020020000000000000000000000000001000000020400005060002000000b000000000001000000900000000000000000000000000020000000400000000000000000000000802000000000000010100000080000000000000000000802044800000000120000000000000000000000000004080000000000000040004000000040002000000000000000002000040010000009004000010200000000004000000000000000040c0000120028000000000000020000100000200000000000800000030005020000118000000200000240000008400008010008000000001010001810000000040002008000008010401002000000800000000000000000800000040000002000000000000400000000000000090000000000009080000000000800000800000000004000200000000000400804000004000020020000010000000000102000000000000000004000804000200000000000000000400200000000080000000000000000000200000000000000000000000000001000100000a000002000000220100850800100000100002000000000101000200020048400000000000000000000100480000000100000000400800000000000002000000000000400180000200200000020001c0000000000010000002000000000100400000000000000000060000000080001000500001000008000000200000020000020000000010020000020000000200000a00000c0480400010100010000000000000800002000010002000000000004400000200000000000000800001000100900000000000002000000100000000800000000800000800000000000000400001000000240000000000000000000000000000000000020000001000018000000000000000000000020000000000000040000000001000000000000000000000000000000040000004000000000800000400800080000000002000000800000400200000000009000000000000000000800022000000000200000001000000000000010000000000010000000000000000000000810410000440001001000200000000000000000000081000008000400001800200000080000020000001042000000200000000020000000000000002100000000000200400000000000080100020020000000400004001000080000000000100005000000080400000041020080000004000000200000000000000001000000000000100000040080000000000000840000000004001100000000020000040840000000008000800000040000000000000800100000000800000000002401000040000000000000000000220010200040000008000000000000800000000000000000000000000010040080000000040000000080408000000000000000000000009010000000000082000010000000000000100000000000404000000004000100088000010098000000402080000000000000000000020000800400800000000000000001000000000000000004080800002000000000000000040040000024100000000200000000001000000004000000800000000000000080200000000000002000000010000000020000001080000204000200000000010000000000000000000000020000000000000000040008000000010000000000000100000000001000000000000000010000000000010044002000000000010001000008000000000000000000000000040000000010000000000000000000000001000004000040000000100000020400000000004000000000010000000000000000000028008000000040000000400100000200100000000000001001002000010000000400000000000000000000000002006001040000000a0000000000002600000000000040000000000000000000000021000020000000000008000000000000000000000000008800400000000000004000000000000000000000008002000008080000000000000000000000200800082000000000000001c0001000004000004000000011000004004006000010000000000000080000000800000200020000000040001000000000040000000000004000000008400400000002001010010080000200000800880004000000000000800000000002000000002000000040000100000000000010000400c00002000100001400080040000006000008000000c0000000000002120010000002000000200000000000000000000000000000002000000000400000000000000000000000000000000001800000000400000000040210000000000000800000400400100040000080000000000000000040000100000010000000020000000008000000040000801000000100000000000020000000000200000000000800100000000000000008002000000000800400000000040000000000000080000000000000600020100000040000084001840000000c0000000000008004000420080000008000000020c000200010020000040010000020004000000000000000000000000000000000000000000000004800000300000980000000000000000001001000200000090000000008400000002004003000000000200220000000000000000001000001000000000000000000040024010802108000000000000400000801000080000002000000000000402000000000000008040020000201000000004000001000000008080020000028000000000000008020000a000100100000000000000000000002000000000000000000080000004000000000000010000000040102000000000000050000040000001000000041000004000000020000000000000000000000000008000200000000000000000000004000004000200000001000200004000000041004000000000040001040200000000080004000000000000400000000000000000000040000008000000400000000100200000200080080000000000004000008000000000400000000000001000000004000100000000000000022004000000000000000040000000900000000000000000200000000000000c00000000010100004000000000000000000000000000000000000000028001000810000000004420400100000004000000000000008000004000000000000000000024000000000010000000000000000000000000000000100000020000000000000000000000000000010000000000000000000000000002000000000000100000002000000000000008000000010200000000000000000000000000040001000000000000004400000000000c00000000000000200008100000040010000000000000000000000080004008008000002800040000800000080000000040000084020000001000000000080800000001000050000120040100004000000000000000400010000000000000010000400001000100100040000000090032000008000000000000000000400081000000000000002020000040001000000000188004002010020000800000080001100081040000000040904800000000000800008002020000080020080000000004000000008000400000201000000008000000000000200000002082180010300000400040000000000000000000000000000400010000210004400001000000000000000200020020000000000000244000000000000c0204000000010000000000000004100000000000022001000000000018000000000001000000000000000000000000004800000200000000010000040000000000000400000100000100000008040000001000000020000000000000000000000000040000080008000000000240000044004040000000000011008000100000400000400000009000000000000000000000000000c800440000040080000100000000000020000000002000000000001200014000210000000000000000280d0c0000080100001000300020000080000080000000000100240000000000000000000004000010080010000008800100100000080000004000002200000000a020400080000080180000200200310000040000140400000800010800000000200000000000024000000000000000000000000000000000000200010080008000000018000000000002040000000000008000002000000000400000000000000020000000001000100400000400000001000000000000084040000002000a000000000000000400000000000000000000008000000000000000001400000000000005000000000000800004100000041000000000000000010000000000000000000000000000000002000080000004000000000000000000000000008100004200000000000400000000000000008020002000000010000010000000040020000000000000500000000000000000000000000000400000000000000000000000000000020000000008004000008000000000000100080204000000000000001001000000000000000008000000080004000000000000004000000000000000028200000000000000000000000004000000000000000000000000000000000400000000000480000000020800002000000000000000000000000000000080000000001200800001080000001000210008040000000000010000040000800400000100000000008030000000000000000004000000000000000000004000000000000000000000200000010008400000040000000800000000000000040000000010000000000004400000100000400000400000200000001000000000000200000000000000084000000000004400000000040000000000008020a00000000000000000080000800000002000000000000400002000800900200000000000008090001000004000000000000000100020000000008000000000008000000000000000000000000000000080000000000000201000000401040000000000000000000000000000000000000000000040800001000000002000000000000400000000040000000000020000000000000200000000000060000000000002000010001000400000800010800000000001000000082800000000000020010000000000000000000000000000000000000000000010021001000c04000000000000000000000008040002000000000000000000000000000008004000400000000000000000000000002000000000000000008000800012100000000000000000200004010000000800000000002002000000000000000000000800000000000100004400010010000000020000000000000000800100000020000000080082008004000200000800000040000000000040000000002000000201009000000000800004000400010000800000000002000000200000000000000000808000000008081000000080100000000010800000000001000000000000200802000002000000040000080000000100000100000004002000000040082002000000002000000000000000000001200000050200000400040000804000000020000000001000200000000000400000142004000000000400800000000000000000000100280000048000000000010100000020110000000000002001000008000040800800080000100000000021020000000001004000000000000900490000000002000000800000000000000400000000000004000000080008008220004280020001000140004002000010000000000000100140000000020200400000401000409000800000004040300080000009020c00200100008080000008001a100200000200008000000008001000000000400100000000000208040080008020105004000000000400000000000080002000100000000880004001000080000000004002000000000000000002000012000000001004000000000800400000000000020000000000000000008800000000000120000002400204084200005100800000400200100000000020010000800000400000800800000000100000040001000000000000000000010000080040000000420008020000001000000000000a0000040080000000000000000000041000220000000004000004004000801010000000000000000210000008000010020000000040040000000000008000000004020001000000000000000100008000002000004000002000000c000022000289010004080000020000110000104000000000200004000000000000010021000000002002005000000000000020000201400020000000000208000000000001000a820000000240090400000000002000000000000000012000107008080800014000400000001000000000000002011400040420000080000800000008200040060480060004000020004000200000200000000a1042080800012000110080000888020000000110010000100000c0000000100000000020000004000000801400010002000000002100028042001008000080000200904410000020000000001000080000000025000100000200800010000020000400000000000000000000400000001840000000000002402010000041400000000008000000000800000200000000004400010000000000100000300000000000000000084000000000000000200100000000204800000000a401000000400000000000008000000000000000040000002040000008000000000000000080100000000000000002000000000000000000000080000000000100010020000000000000000000014220000010800000000000020004400000000100040000002800000010000000008000000100640020000010000004000040000001400001080002005020040000000a800000000000000000000000000000000a000000000001402800000000004208000000001801000800000000001890010100080000008000c010000020000000400000000000000000200008000800000000000002000000000000c000008400080000000080041000020004004000000080000400100080000000000012000400000000000002002100000000020000008000040000c00200008100000084000020000000000084400010000001000000040a0140000000800080000000400010004000000000000008200000000000000000000000000000000000200008000400000200008000000000010000000000000400000041000000000000020000000082400002000010000000008000000000000000000000e0001000002000008000000000000000000000000020020008000000000200800000000010002000080010000400410000002000014000400000000010000000000003010000000000000820000314000000040020002000000000201000000a000000000c202000200000000001000180000002000000210080090001000040400001000048000000004000000000000810000040000000084000000000000000000100000000000000000000000000080008400240000000000000101000000008022100000000000401180400000000000080002004000000030800000000800000000000000c40000000000002110200000000521000000000000008000008000000004004000040000000000240000000080002000000000000031000000000204000020008020100800080000000000410000000000020000000000000000000b00000180400000000000000810000000000000000200000040000000000100084000000000000000000000000000000000480000220020000810000188000000000050000000000200000000040060600000490000400000000440041000100008000200000000000020000000000000080400000082414100400000000000000000e0000000020008000001000000000000000000000000000008000000000000000000200000000400000030000080001002000000004000800000020010800100000016004000c01000000000080008000000000000000000004000000200003000000000000048000000000021000001401000000010000000000000000004000000000000000100081000000200000000800000804000000000100000000000000000000040000000000000100000080000020400008000800000000000002000000000000400000482000000000010000040000000040400000000000000000000000200000000000000000100800000000008200000400000c008001000000041000200000020000000000000000000000011000040000000000000020008800000000002000400004000000882001000002000000400000200000000000080004000000000100000804002000000000000028000200000100000a080000002008000000000001000000000100000000000000000000000002000000000000000000000000000000000001240000004000400080004000000000000000010000100000000000000180000000020000000000000000000000020000010000000000000000000200000080801000000000040000000410004000000101040800000000008040000100000000000000400000000042200000000000001000000000020000010000000000010001420000000000000800000001c0000000008000200200000000840000020400000000000028000002400000004800040100100000040030000000000000000000010000000000000040042000000088002400080000200080100000040000000000020000000000000220000020000000081000000204000000000000080000000004000000000000040000000000080000010000012000004000090000019000000000041000000000000008000000050008000000000400020000000000144000000000000000008000000000004004000000000004020000000000100000000000002884000000000000010000000100002010020000040000040000000000008030002000000000200000000000000010020001000000040000000040008001801020240000204000001020020800000400000014000000000000000000002000000000000000000000000000000800000000000010000000004000000000201000000200000000080000100002000000000800000000000100000080000000000008000000000000004000040001400000000000001000000001000201082040000000002000010000000040400000000000000000000800000000000002001000001800480000001000000000120000000000000200000200000000881010000040012000000080100400000000020000004000100400000002001400200000000080400002004000000800000000000004000000200008200000000100040000000000000100400000820000001000000000000200010000020000001000000008000000000000000000000400200000000000040008000000000001000000000000000000000000000200040000400000000000080000000020000000000000002041000100000000000880000000000000000000000000000000000080020400020014000080000400000010000400000010000000100000000082000000000000200000000000000000000000001200000000000000101000010000000004000000000000800040800000000001000000000000400020000800000000000000000000020080000100800280000020000010000000040108001000000000000020a000002008000000200000000082004000000000a00000000080000500008000008028400000000100080100800000000400000040000001201000000001200800080000000100040080000000200002200000000200840000000000002000000000000400000000000400020100800000000820000000010000080000000080000000200000000000000002040000180000000000000400000090000000000000000000400000020000048000000028000000000000000100000120010200000200000010020000800000040000100000008000810000000000200000000000000000440000000a000000000000000040420400400000400000000014000000000000000000000000000000000000000000000000010000800000000001000000000080040000000002020000202000000000000100080040000000000000000000000080800000000008004020000000004000010000000000000000000002000101000000400100000000000200000000020000800000004100000000000c000000000000020000000000004000100000000000000000000000000000000002000000000000000200000000000000000000000004100011000000012000000018000000000000000000000000000030000000000000000000000000000000000000000000000a00000040020000100010210000000000000000001001024080000000000002000400000000008800000000000000000000000040000000400000002004000000000000008000000000000000000002000000000200000000000000800000001040100010400000000000000000000000400001000000010080000000000100000000000c10000880000000000000000000000000008000000000000000080000006800420080000000004001008004000000400000000002000080000000001400000000040080000000020000000000001002000000100400000000800000000080000800000000000000040000000040000000000004000000000000000000000000004000001000020000000000000002400000000000000120000000000000008200000200000000000041000000000000001000000000000108080000000000000008800000000000000000020000000000000004000480000001000000000000100000000000000000000000000001000000000002000800004014000002401000080000400000080000000000000040000000000020000000040080000000020018800000100000000004000000000000008000000000000001000000000040000000800000400008000004002006100000004200110800000000042002000000000000400400000100000000120000001000000000000100400000000010000020a10000000200000810000280000100040000000000008000000000810000000000000051004000080
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1285554175 4 lowWeights highWeights (1285029888+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1285554175 5 lowWeights highWeights (1285029888+i))

section Proof


private def parentMask : ℕ := 0x10000002000000001008000000000040080001000000000200000000000040000200100100000000010000000000400004000800000800000000038000200000004000000008000000800004020000080808024000000010000800000080440000040000808404000020000001000000000240220000000000004008004400000400000000000001000040000000200000000000000000000000000000004000000000000000020000000000000080000080000010020000020000000000080000040000400000000080000008000000080000400000000000000040010000240000000200000000000800000002000000000000000010002400000600000000000000005000000000010000100000080000000000000000000000010000000000000000020000000000000018000000000800000000000000000200000000000010000000000000060000000400008020024000000000000200000000200020000000000000000000000000000008000400020002000000010000000000000000000000040000000000000000000000000002000000000000000008000000000000000200000c00400080000002008080002000000008000000000800a000800000000800400008000401000000000000000000040000800000104c00408000000009000000000400200000000000000000000000000000804000200000001000000812000000000000000000000000008000001005040000000000400000000040000000100040000008000000200080000000000010020400000820000400000000000000000000000000400200000000101000000000004000000000000000240000000410008002000000000000000004200000000000000000000000000000800000000000000000000400000008000000000010000020004100000000802000000000000000800010000000000000000200000000000400004200000000000001000000084000000000000010000000000002200000000000000800000000840110000002000200000100000000000018800800000000000000040000800040040002000080084000000200000000010000000100010000800000021000000000000080000000000010008001000000000000000000000000040000000000000000000000300000400000000000000004000000001000000000000002000100004100000000000000c4000000000008000000000800000000000000000800000000000000040000c00000000100000000000030040000001020000000400000000000009000000400000004000000000000000028200000000000000000000000000a0000000020300000000000040c000000001001000000100100000000000000000000002008000000000000040000080000000000020000000000000400000000010000000000000000000008000000100000000401200000200002040000000800000000000100000000000000000000008004000100010000000000220000000000000000000000000001000000000000000100000002000000000c2080000200000000420000000000000000000000800000000000000000010000400001000000000020108000000004000000004200000008000000200000c00080000000000000800020000800000000000020000000000100000000000000400800000400080000040001008002000020280000800000210000000000020000000002001000000002000000000004000000001000001041000000000000000008000000000000000000000000000000000000000000008800010200000001000000000000000010000000000000040000000000040800000000000000000100000000000002001000000000000000000000000000000000000020000000400202800000201009000001000002000000000000000040000022000280008218000000801001400000100040002240000000000020000000000000100200040020000600100040400080800000000000100000440002080000100000000000000400120000080080010080800800600010000000000000000080000000000001000000000000000000011220000001000010800400801000100c000040000004000000000000001000090000001180000000000000200000000000440000000080000000001000000000800802000400002000000000008400000020000000a00000000000000010000080000000400000000000000000040000000000000002000000000000002000000000000000000400000000000000100000001002000000000004400000000002800000000008000000000000000000000100000000000000000040000000000000000000004c000000000000000000020001000004001004000800000000180000000000000000000004010000000000000000000000000000000404002040000200800008004400100000400000400040008000000000000002000000000400000000000001000000000000301080000100002000004010080000020000000000000000020000802000000080000001000000000000000000000002000000801010002000100000040000000801008000000002008000208001400110000040000000010100100200000000400200000000080020000000000000000000000040000800200000000200000000000040008000000000100000000100800000102000002000000000000480000000000000840000000000004000100480000000000000000002200000000800800000080000400020000000000080008000000080000000800000000080080000000008000000000000000000000000010000000000000000040140000000000040100004000001020000000000000000800800000030000401400000000002080000000000000000010000000000000000000000000000000000000000000000000002000000080200000000000000000000080000000000000000000000010040200000000000000000880040100100000000002000020000000008020000000000060080020000004010028080004000002000020401010000000000100000000011002000000800040002020000008020008000000000001000000000000000000000080000000004010001000000080208000000000000000000000000010008000110000100010000200000000040000001000000000200004040801000000000000008001000000001020800000000004000000800000020000004008000000000200100001000000000000000000000000000000000000000000000000002000000001000000200000000000010000900001000000000400004001000020000000040010000000000000400000000000000000200008000000000800000000000100100000000400000000000000000400000c0020000020000808000020000000000200000000000080000000000004000000200004000000400400000000000000000000000800000000000000410000013000100400000408000010000001000000040000000000000000000010000000000000030000002000000000400000000000002000800000000000000000000001000000000000200800000000000080000000002000000000300000100000000000000000000010000100004200000000000000000000000000000000000000002000100000000100000002000000000000000001001000000000000000004000000000820100000000000000000002800100000000080200400000000080000000002000000000101000000000000040100400000000000000000000000800000000040010000008000400020000000000000080001000000010000002000001000000000100000000010108000000000010000000600000000000001000000000000000002000001000000000800000000000000000010000000000000000008040000000400000000012800000000000200000000000141000004000000008000400000000000000000000001010000000000000000000010000000002000000008000020000000000000000000000000000000000000020001000006008000000000000000000040000000000002004000000004400400002000200000000008010000000001040000000002000000000800008200080004001000010000000008020000000000000000000001000008020000000000000000010000000002000000000000000000000000000004200008000000000000000000010c0000000000000000020000000200000000008000000010000000000020080400000000010000000018000000000800000000000000060002000000000000000000010040000000000000004040000000000800004000200108000000000000000000000001000000000000200000000200000000401008090000000000000050100040804000000000000000000800000080200000000000810000000000000000000000000000000010000420000008000000000000020004000000000000000080044000008000100000000020080020000004000004210000000000002000040000000000017000000000000000000080000000000000040208000010000004000000080800800000800000100000000000400002000800080080000040000000000000020000000200000020040000401000002008000004000000000000800000100000000000000000000400002000004001000009020011000000000002000000000000000000300000200000008800000000004100000000000400000100000000084000000300000010040010400000000020080000000000000000000202000040002040000080000000000001000000200000000088020000000000001003000200000000000101004004000000008000010000000000000008000008000001002100000000000000080000080000000000000010000010000000004000000004000000000001400000000000000400400000000000000408008000000200000010200000004080000000000001010801404000000000002000000000001000000000440000000000000100000800000020000002000000000010400000080000000000000000020000000002c00000000000000201000040000010000000800000000000000080a40008000010008000040000000000100000200400000000000000000000000000000000002001000000000080000000404000200000000100040000000002000020004000a0000000110400000000000100000000020000012400000400000000000000000000000000821000000020000000000000200000000000100800000000010100004000000008010000461000800000000000004001008000020000040000000000000000100000020000000000000400000000800080100000002000000010000080000000004800200000000000048000000000000000000001000000000000000200002000003040020000000000000000000000000208080000800000000005000000800000180000002020000000000400000000000000000800000000008000000004000002201008000000001000000000000000000000000000000000402001000008000008010004000001000000000000000000000800000200000000000400800000000086100000000100000400002000000040000000002000000000000000400000020000000080000100080004600400000000002000000000000008000020010000000008000000000000a00000000000000814002000000900400000000000000000400000000000000000801000400000040000004080000008000100000001008001000000000000000000020000010001000100000000000000000100000000000002005040000000004400010800000000200002004001000000c0000008002200001001000000a20000002000100000000010000001000010001000000000000002400420000000001004000000008020000800000020000002100004000000400000000000000000200000000002100000000000000000c00000000000000040090000000000000200000040080008010000040000000001000008000002410000000000000000000000401000200000040000000000010000004000000000000400000000000000000000000000001010000000002000000000400000020000000000040000000000080004000000000008080200004400000000400000000000000000c00000010000004000002c000040020810008000000080000002000014000000000000010000000200002000400000000000101000000000000200800000004200000000000002000401000200000000000200000020000000000008000000000000000100000000100000102000000402040200000080000000002100000000000000000000000000020000000000000000000000000000000000800000000000200001000000000018200020010002008000000010000000000a00000020000042000000800000080000001000000000800001000000000000000000019000040000008006000000000020800000000004000000010000000000000000000000000000000000000001000100000000010100000010000000004024000000000000001000080000000000000000000000000004000008000000000200000000000000000000420000400000800000100000000000000000010900000000808000010000000000000400000000000001000000000000240080000000000020000200000000008000000200000000000000000000000000000440000000a00000000000000000010208000000000000000000200000440200000000000000000040000000000000100008400000000000000020000000000000280100020000010000400080000080000a1000002000000800000800000000000000000008021001000000000001000000000000000000000000000008000000000000800000000000002080020000001400000000000000400000001050000000000400001200000000004002000000100000000000000000000000008200000000000000000004200000040000000000008100000100000008100000000048000400000000000080000000000008000040000000000000000000000000000042000000000000000102200028000042000000000000000000880000000404000000000000000010000000004100000000010000000000000000000004000028000024002000008000000000900008001000000000020400000000004086000180028000000000005000400100000080000000000010800000008000000000000000000048000000000000000000802000008400000000200031000020000004200008204010000000000000000000000000800000000000800000000000000000000000000100000000000000200000042000040000000000000000000004018000000000002041000000000000000000000000000000000000100000000000000000004100000200000000000000000000000000000000400041000000000000200010000000000000000000000000000480000000000000000000004001005010001100000000000400000000000008000000000000000010000000000000000000000000000000000000400100400000000020800000000000000000000000002000000000084000000008002002000000000100000000400000000000800000010040000400000000100000003000020040000000100000200200040000000000200000000000000a00000040010100000040000000048000004000000000000000000000000000100410000000020000000000000088000002204010000000000000080100000000000000000202100000000a0000000800000002000400000004000000008000000000000040000041000208000000100000000000030000000008000001001000000010000000000000000000000000004000000000000000000000100004400000180000000000000000000000020000000080004000000001000000000080000000000020200000000010040001000400100000000000100000000000000000000001000000008000000100000060000000008004000000000000200000000000008000040000800000000000100200020000000000000000400002040004200800001000000000000000009000000000000000400002000008000400080000004000002000010080000000000000000210008000002000800000000000140000401008000080800004000000000001000000000000008000000000000000100000000000000000000800004006000020000004000000400000010080000000002140200000000800040001000000080000000000000000000880000000080100000004000a0000000100004800400000400000048000000010000000040020000000000000000088000000001000000000000000000000000000000040000001000080000002000000000000000010000000040000000002000022000000020000000000000008080040000000200000000000000002000000002000000000400020000000000000000000000000000000000400000000000000000400000002012000000000000800040c0060000020000000080080080000000200810000080000000000000000000000000000000800000000000000400000000010000000000000000000000000000000400000000140100000000000000000000000000000040000000000000000000000000000000000000000000000108000000008004200000000000800000028000000000000000200200000000040000404000000080000000080000200000000000000001000000000000000000008000280000100000000000100000000000010000000000001000000400000000000000002800000800003001000000000000000000000800000400400000000000000000000001000100000000004000000000080810000000000000000000400000000000000000000000000000000044000000000000500008000800020000000000000000000000000010200004000002000000002020000000000000000000000000090100000000200000000000000000000000000000002000000000000000000000001000000000000140000100000000000000400000000000000400010000801040000000000000000000000000000100000000000000000002000000000000010000010000000000000000008000000000100000000000010000000000000008000008000000000000020000400004000000000000000100000002010000000000004000000000000600210000000000000000000000000000008002004002000000000000018000000020009000000011000000800001000000000000000000100000032000000a820080004000000400020000001000004000000000000000000200000110080000000000040000000800008200000201000000008000000080000020000040800000002140400800000210081040401000000700040000000018000000000210020040000000000080000000000010010000000000000001000020000000020020000022000180000000000018000000280000000100000004000000002120000000000040000010000000000000410800000020000c04200100000000088002800000080200000002000080000000002000300000000000000800041000000100000004080800000200800082000808000000000000000000000000004000000000000000000000002000000001000000000400000000800020000000000000000060000000200000000000000000010240002001000000400000000000000000000110000000000080c000000000180802005002008000000000000000000000000000000000480000000000001201000000800000000008000000000000000040000000000000000000000000020000000000000020000008000000000000020100000000000000000000020000100010800000004000004000000010000000000012000004000000000200000000000000000004000000020042000000000000000000008411004000000800000200001000000000000100000004000000001004000100000000000000080000040001080000000000000000000000000000080400000000000204000000020040200020000002000000000000200000000000802000280000000000000000400000000200000010000000000040000400000000000001000000080200200000110000800000801c0050000000009000000000040000008002008000000000008400000000029400004080000000000020000000202020000000000004010000000000800000000000002000000000000000400000000000020040004000000000000000000000000410000000000000000002000200000002000000000020010008400040000000400000000040000000002000000000000000000008000000000000000000040000800000002000001002000000000000085000010000008010000000000002000000000000a200008000100080100004004000040000000040000100000000041020000000000000000000000000000048400000000048000000000000800000000040002000000000000400004010000000000018000000000002010000008000412000801000000000080000000040020040000000001000020008000084000000004000000400400000000000001024000000820800000000002000000000000410000000040008200480200004000000080000000000000002200000008000000200000000000000000000000000000000400000001002000000000004200001000000850000080000004000008001008000000100010000000000000000000000000000400000024000000000000010000000000000000000000010000000020000000000000000000000080000000000000004000000000400000000000000804000000000000000000000000000008000000008000000000100000000800000004000002000000000040011000000010098000080000000000040000800000020008010008000001000000000080000000000000000000004000400000000001000800800000000000000200000000000000000000000000c022000200000000000000080000022000000400080000000014000000100040000000000000000080002000000008008000000000002000100000000408800400200201004400001004010000100000000000000001000000000000004050000000000020800000c40020002000000200000400000800001004000000000009002000000000008000000200000080000000400000000002009000000000080220000000000000000000000000000400200400000000080008000010000002400000000000400008008000000000000120000002000000200000000000000401000080000000000000000000000000000000000000000000100000000800000000100002000000000004500000000001000000000800008000030000000004002000000020021000040000000010000004000000001000000082000000000000000000000000000000000000000200200000800000000000000000012000000000000410010000040000020004000200000240000000000000000002002008000000000000000080000008040022010800000800000000000041000000000000004000000100004800000040000010000000000002000010000088000000000000000000440000000000008a00008040100001100000000020010040020000000000000000000000200200100800400c000000180040120000000042004000004000400000000080080020800000000040030000000040140084000008020010004001000400000080000000040100000000000000004000000000000000000000000000000022000040000100000800000000100040000000000000000000400000000010000200000000400000000000001000200000000240102200000000000000000002100000000000000000120000000140000000000000000004000000000000000000000480000000000000220100000420000080000000000010000000000080000000000000000100000000080100000008000000000000000200000000000000000000000000000000000080000000000000000040000000000000000000000004000100000000000000000000000000080000000040020000000000000000000800000000000400000000000000041001400200000000208000004040000080000002000080000000400000000008000002000004000001000000040000004000000100000001004020000000000000000000080000000000000003000000000000000c00000040040202000000c0000040019020000000001000000408001400000000000000800000000000000000100002000010000080000000048020000004000000000000080000000000000000000000040000000200000100000040020020002000000010000800000080000000000120000000200010080000400002000300010000000000100400200000004000000000400080000000000000082004000020000200000000000040000000000000000040000000000000800000000000000000000000100004000000000004c000000000000100000000000000000000080000000000000000010004001010000040004000000100002000000000000020000000004400000000000000000000000020000000000000000000008000000000000040000000020000000000000000000000401000000000001000000004000000000000000000440000000000000040c40000000040002000000000400c0800000200002081000100000200000000009000000000000004000008400000000020000440010000081000000000000000000000000000000000000000000000000000508000880000800000003000000404000400020000000400000000000000000000010282000010000080000000084180204000000000000000100100000000100000000000000400000000040080010020000100000014000020000000000020000800000000802000000000020000000000000000000500000040000c000000000000010040012200800042000000200008200000400000000000000000000401000000000002020010000d100000000000004000000800000c00002100000000000008010000000001000020000000100000000000000000040000000000000000000000400000284000000001000000008000000200400040000004000000000010900000000000400000000004000001000000010080000010002000000000000000000000000100080000000000000100000009000408000000000000000000020000000000000000080040000120000000000420000000002000000800000210000041800004000000100000000000000000000000000000000080600800002000002000000100100008000c0080000100000000000008010000000000000050080000000008020004000001000000100000082400000000000000010000000000020000000000000040100000000000001000000000000000000000001002001200820000030000000000000080030000040010000000020002000000204010002001000010040000000002008000040020000000000000000002000000002000008000110000001000000000000004000000000000880400000080000000000000020000000000000000000000000000000800200000000000000800002000000100000400000000401000000800000000408010000000000000000000000000400000000000080280000000000000000800010008000000000000000100000000040000040000008000010000000000000018400400000100000000000000100000004000000100400000000010000800000040000000000100000040000000000086000000002000082000000000000000000080000000000001000000000000000008045080000000000000008040000000000000000004000005800000000400100000000000000041000000100000008002000080000000000200000000020000000000000084000000000000000000400000000000000000000000000001000180000000000000000000000000000000000028000000000000004004000040000000000008000000200001000000a000800001000000000000000800100400000000000200000000000000200000000010800000000000002000000000002000000010000000000100000000000000400002000000080000004120010000004002000200004008001000800000000000000000002008004000000008000000200000000000812000000000004000a00001000000000000004000000000000800000400810800040220000000008024000000000000000000000000000200000000404000001000801000080000400200000000002080000000800810000000080000800400000040002001000100000400200000000008400002000002001000000000000200002000000008000000000000000000000001000000000008000000000040800008000000600080000000000000000000000820000200010000000000000001000000020000000000010040200042000000000000000010000000000000010000000000000000110000020000400000000080000000000010000000000000100000000000000000000000000000000400100020000000200000100004000000000000004000000000000000000400000000040000020400000008000004000000090200000000000000000000004000400000000000080400008800000200000000000000000000000002000100008000008000000000401000000000800000080000000060000000001000000000000001000000000000018000000008880000000000000000a001020000108020100000000004081000000000000200000000000040080001010002000000100000004000800000104000402040000000000400000000000002100000001010200480000004000000040104000000000000000000000240000000000000000000009200000000000000004000000000000000100000000000000400000004000280000000110040000000002000500001000000000000000000000002000000000100000000080000000000080000000000000000020000008000000000000080000040000000000040100000000000021000100000400000010000220000000000020200000000c004000000008002000000000420001000000004000000000004080010400000000000000003008002200000000000000a008000000001000000000000000000004000000000000000008000000008000100000004000000000020080000000000000000000000000400000288000000020000040000000014008a00000200000140000000000000020000000000000000000000000800000080000000040000000080000000000000080000000000400020000088000000000010000400020000100080100000000000800400000400400000800000040020000000000000000000000080000000001000000000000000000000200000000000100100000002060000000000400100000000000820000000000000000001200000000000100008000900400000900000200000800040300000082040000000000000000000000000001000000040022000000100001000000002c0000000004008000008400000000010000000200000000010800000080000002400021000080000000000000000000008000000000000080000200000000000000000008000010001200000080000000000000000000004000000000000102000060001021000000000000000000800000000000000000000000020021020000002000000089000000000010000000080000000000000008001000000000000000000000000000000000000000020000000000004000000000000000000000000800000000008000000200000000000000008000c000000000001020000000000200000000080000030000000000000000000000000000000000000000000000010000020842000000008000000000800000000000c0000010008040000100000000000000800080000000000000000000400200000000000000000004002000000000080000000000000003000002100000000004000002000000000000400100040000000020400000000000000000002001000010000000000000000004008000000280000000008000a00000000000100204000000000040002000000040000008000000004501020000600001400880000000080008000002010900000000040000000010000000200004040000000000008000010000000000008000200481000000000000000000000000002000004100000000000080000000000000000000000000000000000041000000020000004000050000000810000100084800000020000880000000000200000000000020800000000000000000000000008000000404000000000000010000000001000000400000000800000000040080000200000000000000000008001000000000000000108000100400000000000000040011000000000000001000000000000004000040000000110040000200002000000000000000000000000000000000000000000c0000001000000000000008000000010000000000200000018010000000008000000000200000000000000080020000400000008008000200080000020100000002004800000000000040001000802000000000020400000010001100000000000000000000828040800000000000002002020000000400000000040000000000000010000008000000040000001020008000000104000000000402810001800000008000100000041200080000080000000040000000000000000000000015020040000040800100000000002000000000000000000000100000000040020000000000020080020000004010000000040400000000008000000000000000240008000010020000000000000000000040004000000020000000000000000000100000000402000100000000008200010000000000001000000008000000000000000000020000040000000400040000000001000080008000000000000024001000001000000044000000000000000000000000408000000000000000000000000000000080040000200080004000000000000000000000001000044000080000000000040000000000000000000000000000008000000001000000000000000000000000000000000000000200000100000000000000000000008000000080000000000000000000000100100011000000001800000000000080240000000000000000020000000400000000080400800000000010002020000004000400000010000001000800048000200201008020000000000000000020000000000000000001000000000000000000000800400000000400000000008800000000000000011010400010000000000000000000010000000000000000000008000010000000100000000200000000100000040000000200008800000000000000000040000800000000002000010000010000000020000000000008004110000000000000000000000000000000000000088000080000100000080000002000008208020200000040200000001000000000008000000800000000000000008000000000020000000000000000000200000000000002000000000001000002000100000000000000404000004000000000000000000000001000008000c002000000000008000200410000000000000000000000000000108000000000024800004000000080000110000100000002000000000200000000000000000000000000000002000002001000800008000000000000000c0010000000000020000000004000000000800000000000008000000000000010000000120000000000000000000000108000000004000000000000010c000000000020000010000000000000000040000000000000401000040000000002000080020000004002000000000002040000000000000000000000021020000800000004000000400000c00008002000010200000000010000030000000200000008c00001000000040000000010000020010000000000000001400000000000800808000000080002000002000001400000020000010000001000000000003004004000041008000008040010000200000000000040000000000000200000000000000010000000000008400000000000000000000000000201008000010000000004000000000080000008000000000440004000000000000010010020000000008400000000000000000000101000004020000000000000000000080080100000004000020000000404000000000000000000808000004000000000001000000040000000002020002000000008000010000009000000020040000000000000000000080000000000000000000000000000000000000080001200000080000000000000000c00000000820000000000000080001000000000020000000000000000000000000040508000000000000000000000000000000000000000000000000081004100000000000100000040000240000040010001000000000020c000000000a1800000000000000000000020200000000000a000000900000080004100400010000200484200000001085000000200004000000200800800000004000000000000000000000000800000000048202800002000800500000000020000000000000000000000000100008000000220001400800000020001000000000000208020000000002006000000000000000000000000800002100000400000010000000000006040000000000008800000000005000000002400000000000000000002000803000000000000000000000002000008000000040000000000000000000000000000000000000010000400000000000000000001800000000000200000080000000000000000000080000204880020000000090000000000004000000000000000000000820000000000080000000000200000000100000000000000000000000400002002004001000000000000200002000100008000000000000000008000000020000000000000800108000040000000008000800000000000000000000000000049000000000000000800000000215000000010008001000000010000080008000000000000000000000000500000112008000002000000000000008000010100000000000000000000000000400000080000000000002000080004000000100000000000004800000000100002402001004001001000000000804010004000000800020000000000000000000102000000000000800a00000010000000100011000002000000040000000000008840020000400000020000001008000000000208000000000008400000000000000002000010000002000000040000000000008000401100000a000000000000860000000000000000000000000000000c00000000000200904000001000000000202000000080100440200100000140000000100002000000010000808000020000011004010040800001100000000000000000000000000000200010000800000002040000000000208020010000000100c00000000000100000080000000000200000000000008000000000000000000000000000008002002000000000000200000000000000080000000000800404000004000000000000000000000001000000200000000000800000000008000000000000000000000000000204001000000000000404000000000001200150000000200400000200000001040000000100000000000000000000000000001000000030180008000100000408000000800080000000000000000020000000000008008004000008000000000080000000000000000400800004000000000040000000000011000000080000200100000800a40000000000400800001000002100008102400008000820040000020084800900002040000c22000000000000000100000000000000000000080000080000000000010001000000000040000000000000100010020020000000000001000000200000400000000000000000000000000000000400000200000000000020000008020200000000100000000002000000000000000000001000040100000200000000000100000000000040000000000400001000000200024000000000000002000100040000000810000000040000000000000000040082000008000000000000000000010000000000000008002080000040000000100000000000040000000002000000018000000430000000100000000000080000800000010008020001800002000000100010000000000000000000000000002000000000000000000006000040000000000000480040000004410000000000000002000000001000000000010204020084800802800000000000800000000100000000010000000008000000220400220002000001806080000000200010000000002000000000000000000000000000000004000000040000000088000000000000000000000004100000000000000000000000000000000000000000004004080080001000000000800000000000002008000000048000800000004004200000040000020000080000400000008000020000000400080000000001000000000000222000200008000000000000000000000000000002006000408000080000000000090000000000408000000004000000100001002000000000012000008000001000000000000400000000004102000000002000000001000100000000c84000000000082800200000000600000001000000000000004000000008080800000004008000000020000001000001008000000001000000000000000000000c40000080000800000000004000030001081800000000000002000000000000400000000000000000000000080000008040000000000000000000000000004000000500800000000040000000000000000101000400400100000000000000000020000000000000000020020000400000200000000400008100000000000010400000000000010008008000000048000200000008000000000000000010100000000100000200000040000000000006800000000000000004000000000040010010001000060000000000004080000008040010000000000000020010600080180080000200020010008000000200000000400002000008010014000000000400000000020000040000004000008002001000000200000004010000000000800100000000002000002000000000200080040000000080000000000000000000000000000000000000000000004000010000801000000010008000900004800000000000010000000000000000440004001000200110800204008000000000008004000000089006000000000000900000000480002000000801000400020080200000000000000008200001000100000000000240024000400000008000000000000000200100080000000000200000000002000000000010208000200020081100000000000000400000000000080020000000040400802001080a00000000000000000001000000000000000000000021000000000000080000040004010040000010000000400010100000000000040000400000800000048100000000080000040000200000008000800000000000400000100000000000004040000000010000100000000080020020000000000000000000200000000000000000000020008001002000000000000028040000000008000800000000000000200000040100000220000010000000000000008000000020820140400100410001000040c00040000000080100000000100000040000004000000000000000000900000000001000000800000000002400000000180000000004000000000000104000300000004000000000000002200000020080000000005000080000000800100004004000400010000400000000000008100000000000000000000080000000000a000308004800208000000000001000000000000008000000000000000000000000000000100000100080010000400004000004008408000000000001200000000400100002008000000000200011880440000000080000100000040200000000080000000002000002000800000400000002004000000000420000000000000100001000000002000004000100000400a04240040004000000000002000800000000100000200001040401000082000000000020008000000000021280002000100000108820000000000020080800000050010000000010000000800400040002006000008000000024080000000000000000102000000000000000000000200000800000000000010000004000008000010000000000100000200800000420000000000c0100000000208024000010000400000000000010000021000000000040000002000100100040000000421000020000080000000200000000080000000000010000000000004804004010000000080020010008000048001400000000000001000800008000010000000400040001000002000000000040000000040000410000000008001000018000020a0100000000400200c000000000400090000000100000000000200001000000080002000004000000008000010301000000002000000000004000400000000000000000000000000001004000000000004100000500000200000000000400800040000000100008800000280000000000000400200010000000000002000800440000001000080004000100000000000000002000400002008004002000000000000000000200000011020000000000401201000002000000900000000000108000000040a0000010000000820080000002000080200002400810040000000020080000000000008000300000001080000000800004000000000000800003000000000000000000000000000000000000008000000802000000188000000000000008000410000000902000000010000000000011088010000000000100000000008000000000010000400000000000000000000020000004000100800001000400000000000000400000000000200000030000000020000040000080000008080000000006400000020040000040000000000000000000020080000000000010008001000022000000044000000000000000000000020400000000000000000000000000000000002000080400000000200000000000000000000000000004000012000000000001000000410000000002000001000000000000000000400000000000040000000020400000000000000800000000000000000020008200000000000000000200220000000008c0000000000110000224002c00080010808001000000000000a0000020000000000000840000000000040000240002000004000000000000000000000000000100080000000000000000040000000000000900000000004000100002000000000000000000108000000000000001000800020000004000220000080000000000008000000000000000000000448010000000019000040000080200008020000000000000000000000000000001000008010000000000020000000000004004000000000400000000002000010008000000000050820000000100004000004220011000000002004000000040000000000002000080008000002000000001000000000008000000001000000000104000000000800001001000020000804002406800000800000210000200000002002008004000000100000000000000000040100000820000000000000010000002008000000802008000000000221800080000000080000004000030000000000000000000040000020000000000000000010000008000000002000000008000000020001020000000080000030000010000002001000008000000008040000000000001000000000800000004000000000000200000000000000002080000000450000000000000100002000000000040000002400100000000000100000000000000000000000000008000040000000200010000800000800001000000110000000000000040000000020000030000000000001000000100000000000000800000800000000000000000000040000000000008200001200000080000000490000000000001000000000000280000000000812000000280080000400020200000002004040000000000000000002408000000000006020000009514004000011020004000400000080000000000000000010000100000200000000c0008080000000000010000080000124000000800000000000080000000004000002000020110000800000002000c000000001000800080040000000000000020000000004000400000000010000002000102010000100000090000000000000000000000000404040000020000000100001000000000000000000000000220800000000000080200000000010100004008000000000000070000800000010000000010000000000040000800001000000000000000001000000008000040800000020080000000004000020030000000000000004000a0000000000000800008080000000000100000000000000210000000000001100000600000040800400000400020000040000000002100000004008080000000000000200002000000040000020020000000000080000000000010000000000000000020000000000000090000000000000040000028000008000400020080020080000200000000000000800000000000200000000020400000040000000000000100000001800020000000000000000000008000200010000020000000000004000000000000000000000000000000000000010000010000020000002001000000004008000000480180120000000000000000000000108004000500000000000000000000000000020000000000000000000000400001000000000000000000000080080000000040000002000000000000200000800200000000002000000000000008400000000000040000100400000000000000040080080090001004000200001041040000800084000000108400200243000000040000002000000080200000000020000100000084000100000000010000010002402000000000000000000000000000000400040008200000100000004000000000800000020000000002000209400000000000000020000000410000000000000020410000000000000c000000100010020040000000004000000400000002000c0000080000802000000000110000000000000000000000001000000a400000000000022000000000004010000000400000000000000002000000000000001000048100040000082000000000000000000200000000000020000000000000000a0000004000000000000010000004008022000000000000800100000000000000000000000000010200000020200009180000000000000100400000000000000000000000000001200000480080800010000001200000000010440000000000220000000d00000000000002400010000000c800000000000000000000000220040000000000000000000800810040000000000000000000000400000000000000008010000000005000000000000010000020000000000000000000000000002000040000000000000000000441000000000080004000000000000000010000000000000002000000000200100000010200000008000000000000000000020000a0000000000000000040000000800000000000000000020000000000104000000000000000000000000000000800000001000002400020000000000012080000010004811000080200000000002000000000000000500000000800000100040000000080100000004000000000000000000200000000000000800000000000100000000000000080004001000000000000000000000000000000000000000010000000000001000000000220100000000000000000008240200000004000000080000040000010000000000001001000000000000000000000000000100000020000000000000080000008800010000000002000000002000400000000000000008000008004000000000004000000000000000000089004000000014000000000000000000100020000200000000000000002008420000040000000400000000000040000000000000000000200000000000000000000000100000000000020000000000000080000008000810000001000000000000000000000000000000000011000100044203000000000000000000000400002000000002200004000c000000080000020100000000086000000000000000000010000000000802040000048200008000000200000001008000800000000000000000402000008000000000000841000000000000004080000001001000000002000080008008000000000000000000010000400000000000000400000008000000024000000000400110000800000002000000000020000000000000008102000000100000000000002000000000000800054800000000000010000000080000000000000000400000002004800002000000000000000600000000000000000010000000010801048000040000004000000000001900002004000002000000802002000000000040000010008000000000000000000000020000000004000080004000200004000000000100000000000000000040800000000000000008000000000200000000000000001000000000040c001000000000210040400000012000000000000000000000000000000000000000000000000200000100000000c000000000201000000000001000080004000000000008000000000000000000060000000000000000000000001008000000000000000000000000000000000000000000000000000000000000001000000000000040000000000000000000000001000000000000800000040840000000000004080000000000000200000000000000000000000000000000000020040100000000000000000100000000000400000000000000000002000208000000000000000000000000000001000000100000000000020000000000108050000000000800000000200000000000000000800000000000000000000000000000200000080000000000010c00000000000000000000000000000000000000400000000000880000200000000000000000002000000000000000000000200004000000010000000006000040000000400000000004000000000000000000000000000400000000080000000100000000400000000000000000010000000200000044200040000000080008100000000201020000000000001400000082000000000080000020000020000100000000002000001000000000000000000000000040000040100000200080000400000000000000000000000000000000200002000000408000000000000000000200000000020030000000000000200000184000000000000440010000000000008020000080008100000000000000000000000000000000000000000010000000000000000000000100000010000000000010020020000000008000008000000160220000000004000000000000000000000000000000000000400000040000000010000040000400800000000000000000000000020000000000000000000008000142000200000000000800000000000080000000000000008008000000000000000000100400000000000020000020900000000000004000030000000090002000001006000004000100000000014200000000000000000020040000000000010000002000000040040008000c00200001000000000020000000010000000000000000020010400000000080000000002010002000000000800008000008000008000001200000000409208002000000000800000000000000010000000010000000000000200000000200020800000000800980000000000008008000200000000800000120000000010010000000020000000000000200000000000004000800000002000800800490008000000008004000000080000000000800000002001020000000002004000000000000800000000000800000000008800000024000008080000010000000000004000000400000000000800000000020000000040000080000800010100000000001000000000000080000008002108000000000000200000000000000400000000000000000010200000000000000000000000000001000000002000000004000000002000000000000000000000000410000800000000800000000000000020000000020000000000010800000000000000000400000040000000004000008000000100040000000000000000040000204000000100000000000000000020080000000000000200020000000040000000000008000204020000020000010200000000100040000200000000408000014000183004000000008008080400020001000000000004000000000002400008200006018000000000001002200000000800000000800000000000000600000008000020000000028000000400004000000000000080004000008000000000000000000810000c000000008000008000000410840000000001000000000000200000891000000000000000000000000000000000000000000090002000020800800000001000012440000000000400000020000000002001000000000000004020000000000800020400400000000000002000000000000004000000000008000008000200300000000000000001800000200000006000000000100008000000000001000000000004008020000000410004000000000000000000800000000000110000000000000440000010000000000000000000000000200000000000000001000002000000180000000800000000000080108000000040200800000000001000010200000014000000400000800800200020000000c020000000000000008000000000000000100000000000001000022000000000000000000000000800800080000002000000000000000000001000000200000000000020000200000000000000040005000000000001000008000400000000000020000000400000000008000000010000000000400000000000000000000008000000000000080008004000000040000100000000000000000010400000000100000000200000000040000000000000000000001000002000000000000000020800000000002040400000200000000000000000000010000020004000000009000000000240000000002000000202004000000000000000000100000010000008000000000040000000001100000000480004000000201000800200000800024000020000200400000080803002100010400400000000440000000000010000002000000000400100004000002000000000002000021400020000000000000020010200000000000000800002000a001000000000000080000044000000000002408000000000000000000000010000000008002000000000000000000000400000000800000002000100000000004000000000008010000002000002004200001000100000000000000280080000200000000000000000080600000000001000000000000002000000000000800002000000000000000200000000000000000000000000100005100010008000000040220000000000000000008000000000800080001000000000a40000020000040000800090000000000010000400000000800011008020102000208000080400010040010000002000000000000000121000000000002000000040000000000000000100000020000000008008000000000020000000080000080000000008000001000000000280000404000410000000000004000001200000002100240000000000000004002200000000000008010000020001048000001000000000000000400000000000001000000000001000000024000102000040198000000000012004000000000000400040000000000000100000040000000004200000000100000a000001000000000000000000000000000000080000001000000040000000000000000000001004800000010400400000080000000000000000000000000000000000040000000004040100008000000000040000000000002008000000004000000400000000000010010000000800000000000800c00000000000000000100000002000000000080000000200000080002000000408000002000000000000008000000000000000000800001001000800000000000000000000080000000000000004000000021108000a000100400040060000002000006000000000000000000800000204000008000000200000000000004020018000000000000000000000000000004000000100004010080000000002000c010000000000000080000000000400000000000000000000c090000000004000000000000000000008000000000000000000000004004840002000010004004000402000010000080000000008000000010000000002000040000000000020000000000000000000000000012000008000000000080000010000828004006021000000004082000000040000000000000000000081000002000400000030000060800004000000002100200000142000000000000010000000028000000000000120000000000004000080400000000010008100000000000000000000800004000000100000040000001000000000000800600002000002000000000000000000000000018000c000400000000020000000200004800000000000000000010400001000000000000000080000000010000030000c00002000000000000000000006000000000000001000000104000400000000008000000001000001000000040000000040000020080000001000000200000000040040000000000006000000008000000000800000800000080000202000200040020400000000004400000000008004020000000002000000000040000000000040000000000000002200200100400010410080000000000008400010001800000800000000800002040210000000800002800200004200120000000010000008000402000000000800000000000010000002000000004000000808840000200000000000000000800000000048000800000000100000200000000000004000300000000400044000000000400000001800001001000000400200000480002000000000204018000000040000000400004040000000000010000000000000000000000840400000000000000400000000800000000000000000004000080000000000000000001000000000004000000000000000000000000040000080000008100300400c200300008000000080000000000000000080800008000000002000204400000000000010000000000002000001000000000000000000000000800000000000000000010000020100000800000000000012000000040000400008000000024800000040000000000000400000080002000000800000000004000000000000000000080202000000040010014000000000408000000000000000000000040040000000002200100000000000020000000000001008000080000001000000000010000800040000000000000000000000001000100010040000020400000220010000000000000000004000002000300004000010001000002108000080000000000014000000000002000000000000000000000001000000000400004000000000800900001000080000000003000000000000040000000000000000210008000000000000000200000000002000100008000000000001000000000000080840000000000000800801001000040010000020002800000000000002020000000000c000c00008000000100004028000002400044000000000400000002200000000000000000000002000000004080008000000000401000014000000000000000000000000000000020000000000004000200000800000000c00008000000100000900041000100020000000000000000001000004000000000800000000040000200000000000000000001880002000000000000000000000000000000000000041040041020000000004000000004000000000000000000000200000000000008000008400000802000020040000000000000000000100002000200040420000000000480000000805001000000000080600000010080000009008800000000004200000000020000000004000200008000810001c0004404010010000020000000a000000400000000100000210088008800000000000002000000000000408200000000000080001100000004200000400000050000080008002400000010004208800000000010000000000201400801004040000000000000100000100000000008000404000000000080010800000004040002200008000000d000000000000000000020000200000000201000000000000002000000400000000000000000090000040000000041080000080008000000010000000000000000000000000021000800400004080000000000090000000000000040000004000000000000000008080000000000001000000000000020000000000000000002000000000080000000008002800400000000000000000000000000000000810000000000100000000100000020000022000000000000008000000100000000000080010400000002210000000400040000000080022000000100000000000400800000000000000000000000000000000000300020000000080000000000000000002000000080000040000000180100000000048000400000000000080000000202004000000220000000080000080000000000010000000000040c000002400018000000000000000000600400400000080000000000004200000200000010010000810002080008100040000000000000000000000000002000400000000000000400200000000000000108041000000000042000000000000000001000000000000000000000000080000000000000000000000402000000000000200600000000000000000000000800000000000000000004000040000000000080000000000100040880000001080000000040040100200000000080000008000000000020800004000000000040004800000000000100000010040000000400000000400000000140221004000000040000000000000000080000000000000000000000080000000000000a00000000084042000001100000000080000000000200020000010000000000000000300000000012000000004000000000010020000040000000000000000000001000008000000001008020000010080004010010000000000000080000000000080000000000020800000000000000200002000000000000000000000000084000000002000000110000000008000000000000000000000000100002000000020028008000000020001000000000100000008000000000104004010000000000080200000000000000000008100000000040000002022000000000008008040002001001020800000000000040004000000000021000000080000000000800000010140000000800060082040000028080008000000000401600000000000000004000000000000080000000000004010000000000000a0000000000001200000000208000802000000000100200020100120000000000000000040400000000000000002000000000008000000000020000080000000422000080006000080440000000010010004000202000000080000000000000002100000000000000000000020000001000a000000004080002000000000000080000000000000000000080000100000000000000000000a00000000080200000020000000100004001000000000000100004000000010000802000000000000000000000080004000000000888000100000000200000100100040000000000801000000000000400000100000000000020000040000001000080000400000008020021000000040020200000110002040200000041080001000008000000010000002001800040000000000008020824000000000800440000000022000000400000400000c00140000000000000000000000000004000000000004000000020000000044000000000000000000010001202000008048020000000010004000000000040080000100028400100000000000000000800000000000000210000200000000002000220000000000000840008000000100000000108000000000000020000000000004014000000000000000000000000000000000000008000000000001000000000000000000040004000100000000040100800110240040008000000000000000000000000000008000000020000002000100004000000000400000004000080000000004001000000000010000000200002000000000000000000001004000000000000000288000000000000800001000400000200000000400000000000004801400000020000040100012100000000000000000000000000000400000000400000000100000000000001000000400102000000000000000000000002000000000010000000000000000008800202200000000000600000300000000000000000000000000000400000000002400000002a12000000000000800000080000100000000a00400000000000800008000060120880000000000000000004000010040200000000000000c00000000000500000000000400000000400100000001000000001000000000000000400000000000000801000008200000000080000000000001000000000000801000400004400000200100001000080000408602010200080000000000080008004000000200000000000840000000000000000000000000000800000000000040101080000002020000000000000081000000000000002000000000080000400000000410082000000000000000000000000020000000000000000600000000000040800000000002100000200080000000000080000100008000000000080080000200000410001040000000000000000000980080088000000000000000002000008000000000000020010800040004000000000005000000002000000000000004000020000008002080000008020000000000004040000000400000010020000000040010000000000820000008000000000000000000020001000000000010200043000002000000200000000001000040000010000000000000442040000000008000080000000400000002000000000008088000000200001000000400000800000000000000040000001040000024000000080000900000000800002000000000000008000000000000000000040000000010000000000000004000000000000000000004000000000000000000000000080010000200000000040040000000000000000800000000000000000004000000000000008042000020088000002001000000000000030001000000000000000000010000000000040020000201100000000000000008000802880000000008000000000400124100000010004000800000002000104000000000004000000202000010400002000000041000000000008000000800000000040002000000000000004000000400100000000000000000400000000000011020800000102a0002000000001010000000000000400040000080040000100000008000011000800000000004200000000000800008000000000000000000000000000000000010000000000000000000000000000020000024000000002000000000000020000000000000000400000000000000000010200400008081008000000800000000000000000000002000080000000000000000100209804000000000000080004000000002000000008000000000002100000004200000000802000000000000000000800008000000000000220000100000000000020000000100090000804000001001000020008000000000001002000004000000000000000000200000002000020000000000000000800000000000000000010002000100000800800000480000200000080600000001008001000000100000200000000000020010000040002402201000000000000080000002000000001000000400800040020000800140800080000000482810000000080401400000400000020000024000000600000000000000000040100000000040000000000840000000000110000000000000004000400800004800000022000000000000000000000000081000008100100000000040000000000800000410000c00000000000000000020080000001004000200800480000048000030000000000000000000000000000000000000000100040000000000000100440000000820000000000008002000000000000002040008040000100000000000000000100000000000000000000000000000040000000000000000000000000000000010000000020004080200000000000000000000000000080002020008000000000000010000000020040000020002000000400000000000000000100000080040000000000000000080000008000000040000000000010000000001000000020000000000000000001000000102000004008008000000000000120000006000014000000000000200000000000000008080000000000040000000000000000004080000000000000000000080000000020000004000020000000000040020000000000020000008000000000800000000000060000000000000000000000000004080000000000020000001000000000000000000000001000000000000800000000000402100000000040000000000020000080000000000000000800000000000000000040000000020000001000000000000000020000000000000800000000000000000000000000000000000100400000000040000008000020000044000008000000000001000000040000108000060000080008000000020004000000000000010004000000000000000801000000004000008000200010000000800002000000000210000000040002024000000020400000141000100000020002000000000000102000000000000000002000000080000400000000a010020000040400040000000000008008040004000000000000004110000c000000000000000000000000600008820000000000000001020000000040000080000008000010000000000000000000000400000820000800000002000000400000400000000000000000000000810000800000080001000000000000004000100000000000200400040000000000000010000200000004000000000000000080400000000040010000000c800800000020000000180440210000000000010000004000000800000002000000002000000000000100000000001000080400000000000000200400004000000001000000000000000000102005040000000480000800a010002000000088000000000001802000000000000000000000400000000083000200000100404000002001000800004000004c2000000040080000000000000000a000040808000810000000000000000000000200000000010002800000002000900001400000000000101000000000000200041022000400000000000000000000000022000008004000800400000000000000000200010000040020002080000000020020000000000000000000000000004000000000488000000000010000000000000000000000008a0000000000040100000000008040000008001080004000046001208008000000000000000000000000000000000000000080000000000000000000000000806000000000000020000800020000004040000000000a0000000000000000000000010000080000000000110000004000004000000000000020002000000000200020000000000000000002000002409000008010000001001000000000004000000000000800000000100000000800002000004000000000000000008000001040000800001020000000000004002008080000000000000200100000000000000001200000200000000400000000040100000080000000210000000000020004000000000000000000000000000008040000000000000000004008000100000000000000400000000000040020002000000001480200010000010000000000000020024000020000000002080000000e0008010000000200000400000040400001000000000000804000c000002010100000000000020400000002000000004000008000800000001000000000100000008021000004000000800000000402000200010000000010001000000080002000200000000080000000000000000000000000000000800000000000022008000000042402100000000100000040200020000000008000000100000100000000101000000120001400002000400200000040000000000000008001000000000001000000000800000000000010000000000000200000000002000000400040100008000002000000000000001200200a00000000080000000000000000800400801000000000000004000020010208804040001200000000100000000200024000000000000000000000000200102410000000000100080002000000010008040000001060400002100001010040000480000000000080000000000000000100000010609000001000000006000000000000c0000000010000000000000000010400000000000050000000000008600000000400001000000000000000000020000000000000100040002000000000100000000000000000000430000000000000000000000004000002800000000000000280000000000000000001100000000000000000400008000000000000040000001000000100040000001020000000000000200000000000200000080000000000000000000000000000400000000000000000000100400000200000000400000000080000000044001000000800000400140200000000002000000000000011000000800000000100000004000020000400000000080000800001010000001001000000000000000100000801200000000010000830000000001100000002000000000100008000010000000000002000000200000010020080000000000000081000000000000200040000000041108000088000400600000802000080000000020000000002000000000000000000000000400000000000000000000000000000000000000008000001400000000600000000000040810000000000100001000002800000000080044108088008002000000000002000000000100040000000000000000000000000082081000000000000004040040082000900000004200000040000040008000000000000001040000000008100008000800000005000100005100400008000000000100020000200000000001000000002004110000000008020000000009000011001000400002840400010000009001001000000000300000000000000010200000002000000000001000000884000000000100000000000002400000000001800000000000084024000000000800000000c8008000010000000000001200000000000000001040000010000000020040001000002080000000000010000000000442000000008400408004000020040000008004000200100000000000000000090020000000104004000400800200000000000000000001402000000000000008040080000000010000000000080020080200000001010200000000004000058408040a00000100000400000930008000000000000004001000000000000000000000000000000400000002000080000400000010000040200000000040100000000000000020000000000000000000400000000808020000000000010000004440008000020000000020000000000008024010002000000010240000400002808000400000000000002000000020000001000000008000004010000000804802001000000000000020400000004080002000000000100040400204800000000000400000402010000000000000100000000282002000100000208000400480040000008080000000000020010000010004000000120000000000000000000000000088000002000000000000000010009000000000000000000020080002000000004000000000000000100080002010000000000001000400000002200000008000000000000000010002000000000000000002080000010000020000000004000000004000000000000400000000400008000020000000000000240000000000000000000000800000000444080040000000000200001000100000000000002001000000820100040008000000000000000200002140000000000000004000008400000000080001002200000000201000000000800000000002040024000000008000010000001000002100000480000001100000000000000000500000000000000000100000000004000000000800200000080002000000000004400000000004000001000100002000100000400a000000010800000000000001004000000000000002000000082002000000000000400000280100011000000000000000001400010000000000820000000010040100000000000000400200000082280200000000000800080000004100000000001000000000100004000000000401002000200080100000120010000000000000008000000000040000000000000000000000800000000000000000002200028020000000008004000800000008020000000080000000008000080004000000100000018600000070082200200040000000000e0000002000000000000000000002080008000000000008000000080000000040000020200000000000000000010000000010008000000000000000000000000000100000002000009000200000100000000000000000000000000000000000b050010000000200040040020000000008040010000000000401000000000000020000100000000202000400000000020080000001000004000400400000000000000000000000000000004000000100000600000000000900000000000000000000000000000004100008000000000000000002000800000002000000000000000000000000000021000100000000000000000000000000000004000800800000000200084000020000000008000100040000000188208000020000000000008104200000800000000000000000100000000000010400000001c2000000000000000000800100000000100000000200100000000000040000000000200100000000000020000000000000000000000000040000000000001000000000800000000000000000000000000080040000000400000020000080200002000000000000000000000000000000000200800004040000000404000000010040000080000000000000000000010001000020004000000000080000000080010000000004000000400000800000800020000000400000000000200000000000040008000001000000000000000000000000020000000010011000000000000000000000000000000000000044008000800000000800000000000000200010100000000002000100000000001000000001002002000000100000020080001000000000000001020008000000400000000802000021000200040000011000000000000000000400008200000020000000800000002000180020000000000008000000000800000000020100000000000081080000000000004000000000000840000060000000002000000000000000000000000000000000000008004000012000000000000440000000000008000020000000000000004000000000000018000080000002200000000000000800001000300000008000010000004040000000000050300000000006002000004000000001000001000000000000000000420000000000008800800000000000002000100000000004000000000000000000120000400000000c0000100010000000020020000000000000000001000000000000000000000000480004000008000c0000000000080000000000000001000000180100020001200000800000000880000000040108000000000000040000000200c80000000040000000000001000000000800000000000000000000080000000000000000000400000800000000000002000100010000400000000000000004000000000000000080000000000000000009800010000000020010001000044000008100400001000000040020000000000000000001040000000000000000000800000020000800000010000000000000000008000000000000000000000000000004000000020000000008000000000000000000010000040000000000001000000400000080000000000000000000000004000000000004000010000000040000000200000000000001000000200000400000000000000000000000800000002000000200000000020004000000402000000000000080000000004001000008000400008000004000000000080000000000801000000000000000002000000000002200010000004000000014002000000000000000000010000100008100200008000000011001020000000004004000000040020010000054008000000001040002020200000000005800000000000040000000002200a000000000000000504008008000000040000000000000000000000001000080008000004000004001000800008010002080000002000000000020000000000000000000400000000000000244000000001004000001000200200000000000000002000008000000000000040000000000000000080000000000000802100000004200000000020011000000000002000000000000000000000000000000002000000000080000800000000000000004000000000200000200002000180000000000000000000800800000000000000000000000000006040000012000000000080000000400200000000401000000400000300000000010000040000010080000000400080000000000020200000104000000800000000000100000000010000000000008000010000011000800040000008070008000000800000000200000200000000000003000002000100020000140000000000010000000000408000000000000000000000000000000080000080000100a01000020001240000000000100000000002000000000000000000044000a0000000000000200000000000040000000000000000000000000a00000000000000800000000000100000000000000000004000000080000000000000000000000000000000000000000000000000000000000000000000400040010000000000010000002200000008000000000000000000000000009000220000000100008000000000000000000000000000400000000010000008000000000010200000820000200000000000000000000000000000000010000000000040001000000010010000010000000000000000000000200410000000000000800000012100a000202001100000006000004100000000000000000000000000050000000000000040000820000008000000000000000040100000040030000000000000080000400000010180081408008010000200000000000000400008001000000000000000000000000000000400000000000000000000000000040002008000000200140100000000000000000000000000000000000000100000000000000000000000000000000000000040000000000004002000001000000000000010000000000200000000000000004000080000000000000000100101000000000000000000000000000000000000000044100000200000400000010000000000000000002000000000140000000000000000000000008002004000000000400000010000002000000004000000000000003000010000200000000000000000200000000100000000000000100000000000004000000000002002000000000000000000010000000202008000000000020480000080004008000010002000000000000100000000000000010000000001000000010000000001080000000000004000400000000800000000000a00000421000006000000000100c000400000000000000000010000000000800000002000000000000000000000000020000000000400000000060000000080000820004000000000002000029014000000000000000003000000000000000000000000000000800000204000000001004000000800000000000010000000000000000402000101800801000000000000200000000008002000100000000240000000000002400000008012001000000000000300400000000000000004400000000000000000010000000000000000000800800002000000000200000000000000880004000000380800000040000000000104000000000810000000000002040000080000000000000000000000000000400220000000000000000024000000080000180200000000010101000000000000002400000040000200000008040002000000000000000000000800000000000000400001000048000000000000000040000000000200008808000001000000000040000028000808000000000000000301000000002080800000000000000000000000014200020000200010050c00000002000002000000000000400000000100000000000000000000400800000000000000000000000010010000000000000800000001000000004000000000008404000000800200400000000002200000000000002000000000000000200000080000000000000800400100000802000000400000200000080000000040000000090000100004000020020000000001200000001000081200000020000000000000000000000400100000000100000002000000000000400001000000040000000000100008000000000000020000000020000800000000000000400000010000008000000200000000000110000000000000008800100000020000000004000100000000000000000000000100000000000000001000800000000000000000000080000000000000080400000000800600000c0000004000000100000080000820000000000004000000000000100000040000200000000000004088000820c01000000100000020000000000000080002000008000000000000000400000000000011000000000000200400000014000000000000000080000000000020000000000000000000000020000000800000000000000008200000000000000000004000000400500000200000000000009000000000000000000000000000000000000080000108000000200000000000240000000000000000000000600000000004080008008001000000000000000000000880002000000000000001000000004000000004100000000000000040000000000000200000000000400000000004000000100000000002000000002000000040000040000000000000000000400000000000000000201000000000008008110000000000000000000000004480000080800000000000820008000000008000000008000000000a000000000100001000000000200020000000400000000000001008b00000000000000000800000008008022001000002000400000000000000000000000040001300800000000000000000000000000002000400000400000000000090000000000000000100000000000080000000000000000000400000010100000000000020000000002000010040000000000200800000000004000002200010000800004000000000440040000000000040002000000000000048004080000000800000000000120000000200000080000400000010004000004000000000000000000040480000480804001000000800000000000000000000010000040000020000000000000281012000400010000000041000000000080200000000200600000000000001001000104000000001000000000000000020000000000080044000000b00000000000000080000002000000000000000000040002000000000200000010000000000000000000000000000000000000000008000000000000048000080020040020020000000004000100000000001000000000000000008000220001000000000001000010200010000000000400000000800014000000000100010000000000002000040000000000000000000000010100100000000080000000000000088000104100000000000000000100000000000000000000004000000000000008820000200000000000000000000000000000000004000001000000000080000000000000000000000000000000000400302000000000000000000000000000000c00210000000000044000000420000000400000000000000000000000000000100000000020000000080008090000000000010000020800000000020000004000000000800040000000080000100080000000020000000800000000400020a000000000000000000000000001010000000000006000000000000010000000000202000000000000000000000002200002020000000000000000000000180000000000000000100000000020000000040000000000000400000800000000000000000201000200000000014008008400000000080001000000100000100000000000000000004000000000000000040000000000200200001000100000000000000000010000010000020100000000000000000000000000000000000000000000000000000004000000000100000200000000000000010200000000000100804000202000000000100000008000000000000000000000000000000040400000c0000000000000000002001000000000000000000800000001000020400000100000400008800204000000020001004000002000000008000000000080000000300000004000000000004000000000040000000000020000010000000c0000001200044000000008800080000000104000000100000000000000008000000040020810000000000000000020004000000000000008000000200100008000008000000100000020010800000004000240002000000008000000000080800004000000010000000000101100000020000002001000000000000000010000000000000000000800000020001000022000601000004000002002000000008000004000000100000000000108000000000000000000000000004000000401001000000104000000a0800000000020000000000000000002001000004000200000000000800000000000000040000000000000000000400010000000104000000000008000040000000000000000000000000000000000000080000000000400200080000800040000000804400020000000000008000000040400000800000000000000080000000000000000010400000000000000000000000000000000000040000000000300108010000000020000001000000020000000000040100000100000000000020002000a0000000000000100100800000000000040000000008000000008000010000001000000040000408800008000001002000000000200402020000000001000400400000000800000000100000080100000020000000000022000001000000000000000000000020000000022000000040200000000000000000000000010000000000810000000020050040000002000008000000208000000000000000000001000030000000005000000000000040040000000000000000000000000000000000000040020000010000100400001402800000002110080000000000000000020000000004000000000000000000012000000000080000000000000000000080000010000000000000000008000000000008020000000000204c00004000002000000000000000000080000000000400040100000000000000000000004000000000400040080004000000000020000002000000080c0400000001000080050000000020400000808000200000004000400040000000000000100000000008020000000000008000000000001000000000000000000000004004040001402010000200000020080000000000100000004800001008100000100000004000100000100408000000000000000010040080000000010000040000000200800004000000080202020000080000002000000000000000100100000100000000000002001000000000000005000000220000804000000000000c000000001000000002000008004420000008130000000000000400000000000480000400004200000402200000080010100a0000002000018000000010000000000001101082008000000000000000000200000010000000000004800000008000200000000000000000000000008000208000100000c00000000010000000000002000001000000408000000000010080000000002000200008002000040000000000000010000040002000000800400400000880000000000008001000000000000000000000080000000020000000000000000000010000020000040000000000004840000000000000100000002000020000000004100400021800000000000040008020012000000001000000000240044a000088004008000002024010000000200002000000080000000000800000004000010000002002000000400000000000000000000080200000000100000001000840000000000000080000000000000000002200900004000008000000020000000000000000000000000000500000002000102000004000000020008010440022000002000000210200000000000000000000000008010000000000000000000440400100000000000010000000000000000100000000000004000000020000000000000080800c00080010880008014000000000000800000000000004000000000000110000000210000000400000000000000040000000000000000000002088000000000000220000800000044000000000000000000000000000000000000001001000000000000000800000000000040010000400000000001200000080004000000000000000000000000080000000048000000020108000000000000420000200200080000001040000000001000100000100000020000000000000082000000001000000002000100000000000000000000000090000100000000000000400004000000000000000a010000800000000084008000000000280002020000040000008000010000001002000000200102000008000000000800008000000200000000100002000000000001810100000000000080020010000000000000000000000000000020800040000000000002000a02400000000000000000000008000000000000001000000000001400000000000005104000000000800000000000088000000000000000000000800000000000000000000000000000000008000000004000200000008000000010000000000001000000000000000000000000000002088000800000000000002000000000100000000000800801001000010010000000000000000000400400000000000000200000000008820000000040002000000000200400001000000000000100000000401000c001020000000880000000200008000000000000000000001000004000000004040000100004090000002000000000000000000000800000200000002200000400a004000400000080000002200000004000000010000000000000000000000000000000040020000000400000000280002000100010000000100001000000000020010000200000080044000000011008a0000000000000000000280000000000000800800000000100040102400000000000001000002000000020090000400000000000080000000000200200000400000040002000000000001000000000000000000004000000018000404000000001000000000008004000000000000801000000008800000000200040000000000004000000000000000000000000000000001000000001000000000000000000000008000000040000800010000000000000000102001000000001010000000000989200000000800008000000000000000400000000000800000202000083100010000005600000000100040000800000000000000010100000000040000400000010008480000000000840010001000010020000000020000020000000000000011100001000200000000002000000000000000000000402000000000040080000080108400200000000400040000000080000000000040002000000000040000200000000000000800000000800100200040000000000000000020000000000000000000800000200000040100000000000000400000000080088000100000000002000020004400010000080000000000010000000000000080000000000802200200000010060040000000000008000100000000020000082004400000000000001000080000000200020000004010000000001c00400040400a000001000400200800400000000000000001010004004040000000000100000008000000000000000000800040a0080800000800000201800002000070000000040000411080002000040000180002000d00000000120020000000000001002400000000000000000000000000020000000000000000000004000000210000000000000804800000000110000008224002040000000000008002000000000000000000000000000000000002000000800000000000100001010000000000001000000100400000001000000000000000000030200000000060000000000010000200000000000000800000010000100000000000000004000024000000000000210000000000000000001200000000000000000000000000000000a000000000000004000008000000000000000008020000000000000400000000020000020000000080040020200090000000000040000000000000000000000000020001000000000000040000010040004000000000000c00000000000000201000000000002000000000000000000000000000010000000000010000000000000081800000000000004010000000000800000000000000008000000000008000000010000000000400000008000000000000000000001000000408000000000000000000040002010000c000008002010000009000800000000020000000020004000080c00000002000080000000000000400000000000800000000004000400000100001000000000000004000000000000800001000000000010000080000000000020000000400080040000000000000042000000000000000040000000000000000000001000000004000000009080000000000014000002000000c00000000000014000000000802000004000000000000000000000000000000000000000100003080004000100200200000000000040000000000000000000000000000000020000000000000001000000000000000000040002000000000000000008800100000001081084000000020000020000002000000000020000004081000000000000040000000000400000000020000008000004000000010004010500100004000010041000002400008800000000100000000008000000040830040100000104000200000040000000000001000008400080008000000008000400000000000000000800000000000800000000000006000000004000410000000000002000000000000000000000000000000800000020000800000000000000000400000400000000000000200000400000020000001000200200000200000008020000000000020000000080000040000000000020000000000000000204001000400000080000000000000008100000000000000000200080400000000000040008000000000000000100000040000000000000000000000000000042100000000000030000000000000008000001000000008000000000000000000004200002000201200000000010040200002010800000020000000000000000002000000cc00000000030020000800200104080000000000000000001000000000000000000100002000000008000010000000020000008400000000000000040000080000008000000200000000000040008000000000008000000000000000000000000000000000000000208020000010000104200100000000010000000000102080000000200000000000000004000408000000000000000002200000400000000001000000000002008000000200080000044020000000000000000000202000010000000280000000010000000000600000400000000880000000001000000000002100104000000400008000000080800000002000000000200040000000004000008000400002040020000000000210000000000000000104002000800000000000010000000000000000000000000000000400100000000000000000100000000000000000401000000000000000210088000000000800200008000100840000000000400400000001000010000000200000880020000000000000000400000a000000400000400200000000000000000000000000000000000080004200000000000010000000000002010800000001000000000940008080000802000000000040400000000000000000040000000000020000000400081088002082000210000100000000800100408110000020004000000000000000000000000000000008000000200000000800000000000000000000000080006000080000000000000000000000000000000004010400000000010000800000000000000080000000000000804002000000000000000018400000012000020000000000004200010400000000000003000000000000200000000000000000000000002000000000000000001100000000000204000000000000800000004400100000000000000002000000000000000000000000000120000000000002000008000020800000000000000400a0000000000000000000000000000000000000000000400000000000000020090000030000000000000000000010000000000002000000110000004000000000000000400000000010000000410000300000000008000001000000020000100010004000000801000000000000000000000000000000000000080000000000000000080000000000000000010001000000000000000000000000100000080000000000010000000800001000000000000020010000000000000000000000000000000002100000300000004000000000000204000800840000000001000000020010080000000000000004002000000000000000020000000000002010000000000004040000000000108080008004200004000000000800000000020000000000010000000400000000000000000000000800000800000000000400000840000400610000000420000000800100000000000001000800040004000001000000000000800000000000000180000000008000002000000000008010000004000000000000008000c200000000000000000000000000000000800000000000000010000000001000000000100080800000000001000100000100000200000000000000000000000000000003800000000000000000280000000000000000000000104000000000400200040000000000800000000000000000000000000000000008000000000000000800040000000000020080000010a00000000020000000000000000000290000000000000000000000000001002000082000000a0c10200000000000c00000008001001002001005000101000000021000000000200000000000000000020200000000000800000800000042000020000200400080000100080004100000800000100408404004000088000000000000000000000000000200020000000100004200400800000010800200140002100040000000000010000000084000040000020000008100000000080000020000000000000080000050000018001000100004000000420000010000000004002003000000606000000000000000400000000000030000000000000000001020010000004004000000000000800000000080000000000000000010008000011000008000240000000000000008002000002040000000000000000200800000000100000001000000000401200000000000088000100000000000000060000000010a00000008000002001002002000400080800001000000200000000000040100180000100400800000000004002000000000000400000000400000000000000200a00000400440001800200000000100080080200100008008004000000822009000005000000000001000000040000204200000100000000000020100002000000000000080000000100002000041000004000000000000000000080000000000000000000200000000000080804000000000110400010000000000020000000000000800100000204000010004001000000000080000000008000000010000004000400108000040000000000000024000000810000802000000000000000000000000002080000000200000000000000000000000000000000000000200000000200008200000000000080002000000810000400000000000000000000800001001000008800000100000010040000100000108000000400000000800000000000000000080002000002000200000080000040001000000000000000010000001000800040080000000000050001020000000100000000000020040040200000000000000000200000000000080008000020000000000000012000002001000040000004000000000000000401000000000000000000200000000000000000000000000000000200001000000000000000004000400100000002100008000000010410000000200000000000080000000020020000000000200200080000880000010010000020800040000000000810100000020000060000000000008000041002004004000100004000000000800820400080000400000000000000000040000000000008000104000000000000000000000000000088002800100800000000000000082000000210010208000000000241004000000c000000100000000001020000080000000000300000000000000000000000000000200120008004000000000000000040000000000000000000000000000300000000004000404008804000080000000400000000004000000000000140800000400000004000402018000010010081000002002000400810080000000040000000000080000000000000000000080008008000000048000000000048100000000000020000200020001000040000100000000000000010040000000000000000000000c00802800000000000002002000400000c00000008000000300000000000002008100080000000001000000000000004020000000080800000000004200000020400240000004000031000200010000004000000040010400004008800000000000200000400000000000020080000000200000002000000000000100008000000010000000000000000800000000901404400000000000022001000000004001000000000000101080004002100000000200001000000000040000000000440000000080044000100008200100000000048020000000080800000000000000000000000004006000001200008004010000000040010040004000702000000c00020000005002400000000000000000000000000000000390000000443000000004801000000001022200100000000402000000040008000088000100000000000020000000000000000000001c00000000000004000204000004802008408000000000000000000000004000000000200000000002000000000000000002000000020000000000020000100000400000000010000000400000800000000100000010200000000000082280000000000000800000000000901000000200401000900000002000000000000000200000000000008000080000020000000022000000000002000000000000020020000020000040000004100010100000200000020000000000002000000000000000000000406000000004000008401000000001000000000008040000000000000000000800080000000000208000000000008000000008000800008000000000000040000000000000100000000004020000004000030008000010002088000112000000000000100001000800000001000002000000000000400000000018000000000000000000000000000800085000000002100211000000480000800140080000000000000000002000000000000002000000000000000008000000000000000001000000200000800100040000000000000000009000000400000000000000000000000404000000000000000000000002000000000000000020000040000000200004000000001000010000002000000000000001010008000000000002000008200004000000000000000820200000000020000010000000080008000000000000000000800000000100000200100080c40000008000080020000000120800000000000000000000000000000000000000000000020000040000000008000000000000000000000010000480000800000020000000000000000100200200000002400100000000002009000000a000000000000440000000018000240011800000000000040200200000008000140002200000000000000800020100000100008000000000000000000000000000800020000000020140000010800008000000000000000000000000000001000008000010000000002044008000000000000000800004200000140000004000000000000010000001004002200000000080008120000000000000400000080000080000000000000000000000800004000001010000010080000000006000000000010120000000001100000000000070000000000000000040008040000000000080000000012000000000108080400000010020000020000004000000000000000000001000080000000000000000000000000000000400000000000000110000000000000000000000000020000000000000010000000000080000480000000000002080000008000000000000000000000010010000000000000000020000000800800000010000080000100004080008400000980000020000004000204000000000000000400000020000004000000800000000000002000000800800008000020000000000000000000480000000000080000100004200000408000810400000000101040000008000008000000000000001000002000000000080009004001000801040000080000000200000000800000006000202002004000000c000008000000020000120080004004000001002001000000200000004068000000000800000000801001001400000001000000008000010200000000000000004002a004000000002002000000000008000009044041002400200080000000020008000000000000000000000002000000000000000200000100000800800000000000000400000000000000004000000000000000000020001000200010000000008000080000080000400200100000800004000000000000001000400000800000004000300100004100000200001000000000000200800000000000006000000400800440400000000000022000001000004000200000000000000008004000200000000400080900800000000000000000400020820000004000100000400010100080000002000000080000000000000102000000000000004000400080000000400020601040000000040000100000004800021080000000000100000000001000000000100000000300000220440000000040011008000000000200000004000080000000180108100800000200000400000040c0008080000001000800000008000008000800000000000080000040000000040080040020000102400000000020002000040400000000000000008000000000400000000290000000008004000000000000000001000004220000004002011000080004a02000000000800003000000004000000000000200000000000002040000000000001000000000000000008000000060180000000000010400800000000080000001104000002004008012012005000000000000080000000000000000000000000000022000200000000008000040000001000000000500000000000000000800000100000000400000401000000000080000000000000000000004400000000000000001000000000000000014040000002000000000100000001000001000040000000010400000000000000000000000000000800040000000000000020000800000000000000000000001100000000000000040000200000000000000000000080000000000000080000001000008200000000000044000000000000000000000000000208000400000000000800000000000000000440000000004100000000980000400040000404002100000080000020020000000000000000000800000000000000000000000000040000000000020500000020000200000000000004000000000000002000000000000000200000000000840804004000000100002000040000000000048000000002000100000a0040002000400000a000000000000000000020000401000800080400400000010000001004000044010208010090000000102000000000000040100000100080000001000000000040040000000004000100000000000020000010000000000000000000000000080004002000000000000000000000000000000000000000008010000000000000040000000000000020000000101004000000000000000000100000000040200000000000000000000002000104008000000000000000000004000000001020000080000000000000000020000001000280000000000004000008000000000900000000000000000000000002000000020800400200000000000200000000000000000000000000000000000000000000000040000000010000000000040000020140000000000000002000000200020010000004000084000000000014000000100008000040000000000000000000000000050000000000800020000000000200020000000000000080000100000010000000000000000000000001000000000000000000000002000000000000008080110000000000000000000400000000028008000000000000080000000000000000000002000000000400a01000008000000000000000000000800000800000000000002000001000000000000804000400000000000000100000008000000000000000000000080008000000000000000000000000000000000000000010000010000000000000000000000000008000000000001008000400000000000001800400000000004000000020000000000000000018a0000000000000000000000001942000000000000000000001000800000000000008000000000001020000102800000000000000000000004000100200004000200000000000000000000000020000040000000000000002000080004180000000000000400000000000080c0000000000000000001000c4000000000000800010000004000000000000000024100008000010000000000018000000040000000002000800000000401000800000000000000000000020002c0100000802108000004000000000000000000000000000000000300000000000000001000000000200000042000000000000008000000000000000000200200108000000008000000000000300000000081000010000000020000000000040000000000000000000000000002000000000000000010000000000000040000000004048100080000001000080000000004000000000000800100000000000001020000004000000000000008000000200000000080060020000000040000000000000200000000000000000000000000020000000000000000000000000000000000000000202000000000000000080000008000000000000000000000000000080000004100000001001001000000000000040000000800000000000000200000000000000001800000002000002000000000000600000800000000000200000010000000000000000000000000000010000000244000000000002200000000000800000000000000004800000000000000000000220008010000040000000000000004000002000000000000000000000000000000000000000000000000000004202000000800000080000000020000000080000010008000100002000004400000000010040000000008000000001000000000300000000000020012040000000002000000200500000020800000000008002000000000001500000000000804100000000040a000800000100000000001800000000040000000002000000000000080000000000000100000000000200000000200400000000800000000000000000020000040000002100000000000000000000800100000000000010000000800000200000404008000000000000020000000000000020000000000000008000400000000000000000000240400000100001400000000000000000000400000000002000000004200400000000000200200000008000000000400000100000000020000004800001000000000000002000000000002000000000000000001000000000200000000000000000400080000000000000000000a00000000000000820000010000000000004000000000200100000800040000010000000000000000000000040000080000000100080000004000000000000000080000100000020000000000000000000000400040000000000040020100000000000000200002000000000010080000000004000000000010010010000000040000000000008000000000000008024000000000000000000000000000000000000100000000000000008000400000000000100000a000000000000200010000000000000000044400000000400000000080000000000010002000000c000000040000000880000000000800000000001000000000c00000000000000000000000008000800040000000000400000008000408400000000001000000000000200000000000000000400000008000000000000000000000000000000000000000000001800000000020082000000000000000000001000400000008000020000000800000000000000000000000000040000000000000020000100000002000000000000000000000000000000000000002000000000080000020000000200000002000044000000000c0200000000000000000000004800008000000000000000000000000020000004000000080000000000010008000000000000000000000008020008000000000008000010004100040000000000088000000000800000000000080000000020000000020000000000800000000008000000000800000000000000000000000000000000000081000000000000000000000000000000080000000001082000000000001890000000000002100100010000400020080002000000000000008000000000000200008008000008800000004000024000000000804000010008008000000000000010000002000200060000040000080000000000000200008000000000000000100480000000000008200100000040000000000000000001000000000008400080000000000000000000020000000000000088000000000050484000000000000000008021401000000040000002000000000000000000000000001000000000000100000000000a00000000000000000000000000000200000000000000000000001000000004004000000000000204100000000000000400000000000201000000000000000000000000000000000000006000000000000000000000000000000000000000008000400000100000410100002000000000000000000000200000000040000000000000000004000000000000001000040000100001000000000400000800000000000100000000000800000030000000000000080000000000010000400040080220000000000000000000000000400000000000000880000040000000000000000000008003010004000000000000000000000000000000000000000000002000000000000010000000000000000000000a00000800000000000000001000080000000000000040820000000000080000000000000001004000000000000000020400000040000000000000000000000000000060080008400000000000000000000000000000000000000004000000200100000000008002000000000000008000000000000040082000000000000008000000000001020000800001000040004008000000000000000000000000000020010000000000000004000000000000000000002000080000000000000800000000000081200000004000000000000000000000040000000000100010000000000000080000000000000008000010080000000010000000008000000000000020000000000004010000000000000000000000800040000000002001000000000400102000400000000a00000000080000000000000800000000000006000000000000018000000000000004000000000000000000020000000006000000000000400100021800004000000002000000100000800000000000000000040010000004002000000000000000100010200000080000000000000000200000000000000000000000000080000000400000200000002000040000208004000001000002000400100000000000000400000000000000800000040020000000000000000000000002102000300000000000000c000000000081010001000001002400400000000840000100000001004001000002000000400020000000000000000002000000000000000000000002000000000000000400000000000000000000000000000000000003000000008000004000400000000200000008000000000024400001800000000010400000000000200000000000000000100000100200000000000000840000010000100000000000003000000010000080000000000000200000000000040000000000000002400000000000000000000000000000000010000000000040000200000000000400000000000001000000000000000000080000008000010400000000080000000000010100000000000000000000003000000000000000000000000000000000000000010000000000000000000040002008000000000000001000000000000000000000001a4100000010000000000020000000000100000000000001000001004002000000200400000000000000000000000000000000080100000000001000408000000004000008000000800000000002000000000000000000000000008000404000000000001080004002008000000008000002000000500000000000080000100000580000000000000800010044000000008020200000000000020000200200400020012000820000000000100000000000000000000010000000000000040001000000008000004000000000000800000000000000010000000001000000000000000200000000000000000208000000000140000000000000000200000000200000000000000000000002000000000000000000000000000000000200000000200000002000000080200008000000000000000000000000000000000000000000088000000000000400000000000000100040400050020011000000000200000082000000000050000020000000401000010000000208004000400000040400000000000100000800000020100081000000000000004000001004008000200000000000000000000000000020001020000000000480040000000080420000020080040000000000004200100110000822000020000440004000090000000000010008002000000000008000000000000020000002000004000000008042000000001000000204000000000000000200000220100000000400000004000004000000000000000000020008000800008000000000000000c0000400100000102400001000000000000010000000020000000000042000000000000100010000000020000000002000000004800008000000000000000801000000000000000000200101000000000000088002002400000000000000002000004002000000000000000200000000000000020000000000000000000010108001480001400000000000010002000000000000100400000000200000000000000000002000005000004100048020000000000000040101000000000000400000880020080000000008000000000000100002000000000000000000000000000000000000000010020000200000008000000000000000080000000400000020000040000010000000000000040020000001008001000020000802000000000004002000000000000000080001000000000000000000000000000000000000002000000000000000000000000000004010001000040000000000000000000000000000000000800000000000000008000000040000000000100400020000000c000001000002000000000018000002200202008004001000040000001020000200000000020000000000000000101000000008000400004000000080000000000000000000000001000000000040000022000004000000020000000000000000000001000000000000400000800000000000000000000000200000000200100000000004000200040400000000800001002000100008200000000000000000200000004400000100010000000000000080000000000000001300808000000000000004000001000080000000000000000000000000000a00800008000000000000000000000000000000000000000080004000000000000000000008810000000000000000000000000000000000002000000000002100000002000000000020000000000000008000000000000000000000c0800000000000000000000000000000002000000004000000000400000000000000000000000002000000000100000020000000000000200000000000000000000000000000200050028000040000400000000000000050000010000080000000000010001400040000090000000000000000200000000000000000400640000000000100000000000000000000000000820000000008000010000000008000000000001000080000000000000000000001014000080200000010200100000002000000000000000050000100010080000202008200200020000100002100000000400000000000000408000000000800020001800088004000000000000002000010000000000000800000001000000000000000000000001020080040000000000404000040100000400000000000000040000010000000000000080008000000080020200000000008000008000004000400000000000000024000000000400010000000040002000020000000000000002001000000000600010000800200000080800800000020000000000000000040000020000000000000000200000100000000008000000008000000000000004200040000000400000000000000000000200000004000004000000030001008000002000100000000000000800000800000000000000000000000000008100000040000000004000000000000000000000002008000000000080000000004000000400000000000004000400000000001000400000000200001000401000000000002000000000200000000004000800100000020380040042000000000000000010000000000040000040000000080002102000180008200c020200000000800000000009000000000000e0004001000000400000401000800000001004010000000204800002000000000801080010800002800200000090c0804000000000000000001002000000000000020000011010030000004002808000000800008280000000080000040000000000880000004000802000000010000400052000000000000000000410000000000000400000000000409c0000000000002001002000000400010000000000100000040000000020040000100000080000000004010001120800008024000200b0000000000000400000400080000000000000001000000420000004000003000200800000200000000084000040000004000000000049000100020000000000000000000000410000000400002001020000000008000000802001000000000000020040000000880000001800200000000002020000008000400000000004003000000000000000010000020040000008000000000000000000004000000000001000000001000000000200200000000010000000000000002210000000200008000000000000000000800000000000000400201000004000000100088004800000400000000000080000000000200000200000000800000000000100000000002000000000000000000000000000000000000000000001004002010000000400000000008040000008000000000000200000000001000001000000001002000000000000004002200000000100000014000004c00000000080880408004000002000002000000400300080400000000000000090000008008000004000000000000000000000400260880000000000000000008020000000000008000000000080400000000000000000001000c000400000000000000010000000000000000000800002000100008004030041020020000000004004002000100000002000004000000400200800000003020000000000000000000000000010000000000000010000000100000040000400000100000400010000000000000000000000000000000000200000000000000000000000000000000400000080000000000000000000000200000000000000020000200000000800000000001000001000000000200000000004000000000000010008000800000000000000000a08000000000288000004080000000000000000000000000000000100800000000000080008010000100000004001000002001002000000000000000000002000000000000000008020200000000000401000000000002000000000400080000000002000004180010009400800000000000000000020200000000200000004002000200000000000100000000020040000400000000040804400000000042900002002100000400400000020080008000000080400300410810001400800020090200140010000002000004000028002000010200000000002000808000000000100000000000000000010001000000000000004000000004008800000010010000000000002000000000000800120000020000000a0060000000000000000000000000000002000000000108000000000000000000004000000000400011000000001020400001000004000000100000c0000001000000000080300000000020008100008000000000000000000000000000000000000000000000190c00000000000040100150008008000020000000004000001000400000001000008000000000000100000000800c002100000000000000000000000000000000000000002000000000004000000008000010080400000002000000000000200080600000002001000000000000000000100020000000000000000000000400000000000800000008008002010000000004600000000000000000000000000000008000000000000000080000000100000008000000202001000100000000200800000020000120000000004000000120000000000004040108000000000000000000090400000000000040000000004008000020000000000000280000000000010000000000000000000828000000000004400002000000000010000000000080100000000000000000000000000000000000040000008000000100000000080002040000000000004000002000108100008000000100200020000000000000000000000000000002000000000000000000000000000000800000000001140082000000000000000010000000001000000000000000000010000000020000000000000200000000002000080008000000000000000000000000000100000000000000000080200000000000000b00000000000000000000000080000000000000002000000010000000000110000080200000000000000000008050000400000000000040000000000000000040000000100002000000100001000000200000000000000000000200000000000000001000000004000004000000000000c0100000000000000000040000000000000000800000800008000000800000000000010001020000020000000402020010000000004000040000000010000000000082040000000000001000400420008000410000000000000080000000100000000000000080000004000004000000000000014000000180002000000000000000000008000400080008100000000000000000000000000000840000000010000000000000000000000000000000400000100000000000000008001000000080000200000000040000000000000080000000000000200000000088040002000000000000000000080000000000000100000000000000008000000060000000010000000000000810000000100000000000000800000000000010000108400002001000020000000000004044800000000000000000000000000020009002000008001004800000000040c0002000000000000000000000000120008000000000040000000000000104000000000020400004000000000008000000000080a00000000000000000000000000000002000000000000008048000000001080000401000000000000100000000000000080040001000020800000000000080200000000000008100000080000100001000000000000000000000000400000000000000000020000200000000840800002400800000000000000000000000004004010000000000000440200204000008000240800000000000000000000000000420000220280000000000000800000800000900800000000000000000010000800200000000800000000000000800000800000000000000000808000000000081048000000000000000000020002000000001000000000000200000000400000000000000000002804100000000008c000000200001020000000000804000000000000800008000088000012200000000000000000000000200000001800000000000000000001000000000000000200000000000000000000000000000400100000000000000000080000400000000100000000008000600000000000000000000000000000000001000000000000000000000000000000004000000400400000020000000000000000000800000000000000000080000010000000000204804000000000000000000000000000000400040000000040120100000000000020002000000800000200000000800000100000020080000000000080300000002010040000100000040000080000001000000000040000000000000000008000000080000000380000200100000000040020100080000000000500000000000080008100000008000000400000100100080000100000000000000020000000000014080000000000018000000000000000000000000000000220000004000040000000200408200000000000020000000040000001040080000000800002200000000000000000010000200000000000000000000000000000001000000000000000000800000010000000000000000000002000000010080000000000000000000000000000000000100000000000000400044800010000000080001000042008000000020000000000000004040000000000000020400000000000810000000100000200000000000000000004001001000000000000000020040000000010000000000000400000402000000000010008000000000001000000000000000400820000000001000000000000004000000000000004010000000000000020000000800000000000010000000000000000000000000011000000040000000000000000000012008000820000000000200300000000000300000000800000400000000208100000000000000000000000000000000000020000000201000000080000800000000000100040000000004000000000000401000800000000000202008008000000400000000002000004000000008000000040001000000000000800000000200200000000000000000000020000022002000002000080000004000010000800010002000080020000000040000000000000000000000000000000000000004002000004040000000002008040000020020000000000800000000000000200000400000001000008000000000000001002000000000002000000200200008000000000010100402000800000088000000000040000000000000000200008000000000000001000000000080000400400000000000000100000000000000044002000000000000200000000000040100000000020000000002000000000000001200000000000000000000000000000002000000000000000000000100008000000080000040018000002000200000000000030008000008000402000000000000000000000000000000000000000000000000000000008000000000000000000000800000000000000000200000002000100000000140804080004000400000000000000000000000000000000000800800000000400000000141102040000000080000020000000000040000400004000000401000000000000600000000000000000000000000000000400040000000080200000000000000000000000000000000000000000020040000000000010000000430000000080000000002000000000000000000000400080080000000000000200000000400000000000080000000000000000000001000000004100000000000004002010000040401008000000400000000000000000000000000008100200000004000000000000000001000000080000040000000000180000000010000000000800000000000004000000100000002002300000000001000400000000000000000002002000000010000000400000000000000000000000100000000000000002000000004c0020000000000000000000000000000040010080000400100000800800000400000000000080000000000000100c0040000004000000000400000001000000000000200000000000000000000080000000040000000000001000080000000000000800100000008000000000000000842000000000000400000000080080020120000000000000000000000008000000010010010014000000000000008400000000000000000080000000000008000008008011000000020020000000004004000000000000000084001000000000000000000000044000000000010000000400000000000000200000000000000002080000000000000020000000000000008000000000002002000000000080000000000040100000000000000008004000000000000000000000000000800040001000000000008000200000001000040040000000000000000000000000000000000000000000000002200000010000401000000000100002000080000000001000000000001000000040000400001000000000100800024000010000802000000000008000000000100200000000008000020000000000100000000000800480000080040000000000001800000000000002200000000000000800000000000000000800000000080000006000000000000180000500000000000000000020000000000000400000002000000000080040000004002200000000100040000000000000000000040001000000000000000000000000140000000000400000000000001200800000000000020000000008000000100000000000000040000000000011008000004000004000000000010000000140000000020010000000000080000000000010000080000000000000000000000000000000000000000000000000000000000004000000200200000000100000080000000100000000000000000000000000000000020000040000000000600000020002000000000800800200000000021000100000000000000000000000200100080000008010000000000000000010000000000000400000000000000012800000001000831000000000000080040000000100000000800000000000040100000080000000000000000000400000000410010000008040004802000000108001000080080000000028002000000000000004040100080020010100000001002040000008600001100000008000024000000020000800000100008000000000001000000000001004000000000000011000088000402040000000000008002200100808000800000100040000000000000000000000040000000008108030000000000400000000000080800440000000290008100000000000000000100400000100000000000000000000000000a01000000000000000002004001008000020000000000000250000000000000010a08000000000000000000000040800040004000020000000011000980000000000010000000000040011000400821400000000200000000200000000000000000200200000200000000000000001000000800000000004000040000000000008010000000000200000400000000000000002000000000001000000000000040040000100400000800010e0000000000008000101080000000004001200000000000040000000240000000000000000000100002000000010080000000000002010000000000000200200000000000000000000000000000000000004800100000000128000000000000000000100042100000000000000000000000000000000000001000200000000000000100004000000000000000028000000100000000000000000004800600200000080000004000000000000400000000000000000000002000200000000004000204000080000000000000004008000200000001000000000000000000000000000000008000000040000000000000040011008100400000400000001000840000000000020240000000003080002000000010000140000480000008004001000000000000201000808000000040002000000000000408801000000000006000000000900000000000000000000000000080010000100000000000000010000000000000280400200000001000000000002000000000000000000000102000004008000010000002000000000000008001240020000000000004000102000a000000040000000004000400000000000000000000800002000030000000000000040400010000208800000040000800000004000100002000000000220000000000000000000000000000010008202ac018000000000820000000000108000000000820010000000001000010000000004000000000000000000000000e0000000100080100080000000004000200000020000061000000002000000000000000000000400000000400000000800002001000000000810000010000000000000000080000000c0000000004020000000080002000000000002000800002040000000000800000000000180000200000a000800000000000000040020040000804200000000000410000100000082000000000c000090020042002000000100010000000000400c000000000040020000000000004010000000000000000000820010008020000004000004400004040000880000000000888044002400000000000001200000008000200001004000002000000000008000004000040000000000000004400000000000010000011220012000000000000020000000000000080040200000010004002000000080000000000000800000000000000000002000000000002005800000000008006000020001000800000800000000000000040000000000000004000002000000000000000000000000c01000000000000600000000000000000000000000000000000000021000000080008000800000800000000000000008000000010000100000000200000000000000000000200000420010000000002000008000080000000120000000010200000000000080200400000000040000000000001000004000000000040000000000000000200000018000000800000004000100000000000080001000000000000000140001000102000008000010040000000000000000002210120000000004000000000000000000000000000000208000100800050010002000000000040020000000008002000008000000000000000042300200000000005008000002082000000000000000000000002040000000000000000000000000040008400020200000001000001000820040000000000080000000080011054000021000000000000000000000022000000000010000000040000120010040100000090200020400010001000000002000000020000000040000000001000000000000220010000010000802000800800100000000200000000040000010800000000200400000000200000000008008020500000000000000402000000080080200008000240000800000100000100000000000002000100000010000000040200000000000000001000021000000000100200000000000082000000204c00000000005200804004000000080000000010001004000000000200002000002806984000004008008402000000001180000040000000000000000000000400000000000001000000000004200008020004002000010088000000020010200000010000000404000000000400080000001000040000000000000008000000100000000000000000200000000000004c0800000102090000002004200000000000f000000000000220000000000000000000000c0100000000000000000000000000040000001200a0800040004000010000002000000040008000000008200000000001000000000001000000000000008000000001010004000002020100000000010010000024000000004000000000020800080021002002000000000000480040000000002000000000420001200000100000000400000400000020010000000000090400000000001100008004200000400800003200180800000000100045400000000008104400100000020000000009100000100000004000000000004a0800800001082000002000002400000000000002020000000800000000010004000000000000488000020102000c000000000001000000000800080100000000002200001001000040001000000010000000000000000000010000000000000000000880000100000002000000001000c010000000400000000000000040001100040000000000008800000001000000008400000000000010000000000001000a000000888000002000000000000000200000000000004000000000200000000000008040000200000000000008000040000010040000040000000000204000000000004000000010008001000000002020000100000000080020002c0001000000000000800000000000004000010000008000000000000040000000108000100000001880030000001000000000000000000400001000000080400000000010640000000000841000100000002200000000802400000000002080000000000400000000800080000000000100200010001000041010000000000100010010000000600000040001000000008000880000020000002010000000008400000400000020000000110004000000000400010000000080000000000040000000000000000008800000000000220000000000a44000004000000100000000040000000000000000000000100000000c4000000000000800000000002000000000000000040010009000402000100020020260002004002040000000000002000008000008000000008010011002000200000000000800000000000000080000000000000000002000000000000800010000000000000000000800000000000080004000000000000000000000000000000000000004002000200800040000002000000200000001000040000000004000000000000000400002001000001000040000000204400200000000002000000600000202000000000000000000000000000010200000000004000000002000100000000002000d000000000000800000000000000000000000400000000000000100010000000000002000010100008000040000000000000004009000004000000000000000000000000000000004000020000200000000008000020000200000000000000000000000000000000100000020000000000000000004000000000021000000000000002000000000000000000000015000010000000000000006000400010000200100200000000000000000000a00000000000042080000200000000000000800000000000100000000000000000000000000008010200100000000000080400800000000000000000002000090000000000040000000040000000c000000000000000800040000000000000000000200000000800000000080000000000800080060000000000000000000080080002520000000000021000000000001a00002000002000200050000000000400002800000000000000000000200040000000000000001000000000000000000000000008000000000002000000000000000410000000000400000000000000000410000010000004000000000000000000201000000000800000000000000080200000100000400000000000000010001002000000080014000000000000010820000004000200000004000801800080800000000000000010000001000000000000000002200000000000000400000000000003000000000000200000000004002800000000000000000401200000040000000001004000040000000000040100010008000000000004000400000000000040002000500000000000000000000000000800000100000000044000000000100000000020000000000500000020000000801000000000000002000200000080000000080000000000000000080000000000004042000000080000002100000000000000010000000000000000000000020000000080000080000040200011000022000000000000004000800180000100000008410400200000080040201000000000000020000040000000000000004100040102020190000000c0004280100009000000000800024000000000000800200002099000000000000000000000000000001000002000008000018000000000000000000000000000000000000080000800000000000001204100100000008008000000000200010000000000000008000000000000000020000000000000000000108010000000000000000800000000400000004008100000000000000000000c000000000000000000000300000000000000000000040000000000100000000808008020004010008000000000000000000000200000000000000000000000810008000000080042000000000008800000000400000000002000004000000000000000000009000000008000001000000000008100000008000000000000002000000800000201000002001800000000444000000004000004000010000000022000300000000080800401000000802088104000000400000000000000000000000000000000000000000400000000000801000000000000200000000000100000000000020200000000000000000001000000000000000000000000100000000000011000800000000100000001000000200000000000000000000080000000002000020000001000000000000400020040000800000020000200010000000100010200000000000000010010020001000040000000000000000000001000000004000000800800000000001000000200000000000000200000000000000040000000000000000400000000000000000200000080000000000000000000000082100000208000010000000004004000100000000000000000000000044410200800800100400000000020200200080004020000000080f0000000100088040000000000000000000100080000000000000004000000008000014000001000022010000000000002200000040800000004040004000400000000010010000100002011000400200000000000000000001000000006000000000000000800020000020020000000000000000000000000001000000020400005060002000000b000000000001000000900000000000000000000000000020000000400000000000000000000000802000000000000010100000080000000000000000000802044800000000120000000000000000000000000004080000000000000040004000000040002000000000000000002000040010000009004000010200000000004000000000000000040c0000120028000000000000020000100000200000000000800000030005020000118000000200000240000008400008010008000000001010001810000000040002008000008010401002000000800000000000000000800000040000002000000000000400000000000000090000000000009080000000000800000800000000004000200000000000400804000004000020020000010000000000102000000000000000004000804000200000000000000000400200000000080000000000000000000200000000000000000000000000001000100000a000002000000220100850800100000100002000000000101000200020048400000000000000000000100480000000100000000400800000000000002000000000000400180000200200000020001c0000000000010000002000000000100400000000000000000060000000080001000500001000008000000200000020000020000000010020000020000000200000a00000c0480400010100010000000000000800002000010002000000000004400000200000000000000800001000100900000000000002000000100000000800000000800000800000000000000400001000000240000000000000000000000000000000000020000001000018000000000000000000000020000000000000040000000001000000000000000000000000000000040000004000000000800000400800080000000002000000800000400200000000009000000000000000000800022000000000200000001000000000000010000000000010000000000000000000000810410000440001001000200000000000000000000081000008000400001800200000080000020000001042000000200000000020000000000000002100000000000200400000000000080100020020000000400004001000080000000000100005000000080400000041020080000004000000200000000000000001000000000000100000040080000000000000840000000004001100000000020000040840000000008000800000040000000000000800100000000800000000002401000040000000000000000000220010200040000008000000000000800000000000000000000000000010040080000000040000000080408000000000000000000000009010000000000082000010000000000000100000000000404000000004000100088000010098000000402080000000000000000000020000800400800000000000000001000000000000000004080800002000000000000000040040000024100000000200000000001000000004000000800000000000000080200000000000002000000010000000020000001080000204000200000000010000000000000000000000020000000000000000040008000000010000000000000100000000001000000000000000010000000000010044002000000000010001000008000000000000000000000000040000000010000000000000000000000001000004000040000000100000020400000000004000000000010000000000000000000028008000000040000000400100000200100000000000001001002000010000000400000000000000000000000002006001040000000a0000000000002600000000000040000000000000000000000021000020000000000008000000000000000000000000008800400000000000004000000000000000000000008002000008080000000000000000000000200800082000000000000001c0001000004000004000000011000004004006000010000000000000080000000800000200020000000040001000000000040000000000004000000008400400000002001010010080000200000800880004000000000000800000000002000000002000000040000100000000000010000400c00002000100001400080040000006000008000000c0000000000002120010000002000000200000000000000000000000000000002000000000400000000000000000000000000000000001800000000400000000040210000000000000800000400400100040000080000000000000000040000100000010000000020000000008000000040000801000000100000000000020000000000200000000000800100000000000000008002000000000800400000000040000000000000080000000000000600020100000040000084001840000000c0000000000008004000420080000008000000020c000200010020000040010000020004000000000000000000000000000000000000000000000004800000300000980000000000000000001001000200000090000000008400000002004003000000000200220000000000000000001000001000000000000000000040024010802108000000000000400000801000080000002000000000000402000000000000008040020000201000000004000001000000008080020000028000000000000008020000a000100100000000000000000000002000000000000000000080000004000000000000010000000040102000000000000050000040000001000000041000004000000020000000000000000000000000008000200000000000000000000004000004000200000001000200004000000041004000000000040001040200000000080004000000000000400000000000000000000040000008000000400000000100200000200080080000000000004000008000000000400000000000001000000004000100000000000000022004000000000000000040000000900000000000000000200000000000000c00000000010100004000000000000000000000000000000000000000028001000810000000004420400100000004000000000000008000004000000000000000000024000000000010000000000000000000000000000000100000020000000000000000000000000000010000000000000000000000000002000000000000100000002000000000000008000000010200000000000000000000000000040001000000000000004400000000000c00000000000000200008100000040010000000000000000000000080004008008000002800040000800000080000000040000084020000001000000000080800000001000050000120040100004000000000000000400010000000000000010000400001000100100040000000090032000008000000000000000000400081000000000000002020000040001000000000188004002010020000800000080001100081040000000040904800000000000800008002020000080020080000000004000000008000400000201000000008000000000000200000002082180010300000400040000000000000000000000000000400010000210004400001000000000000000200020020000000000000244000000000000c0204000000010000000000000004100000000000022001000000000018000000000001000000000000000000000000004800000200000000010000040000000000000400000100000100000008040000001000000020000000000000000000000000040000080008000000000240000044004040000000000011008000100000400000400000009000000000000000000000000000c800440000040080000100000000000020000000002000000000001200014000210000000000000000280d0c0000080100001000300020000080000080000000000100240000000000000000000004000010080010000008800100100000080000004000002200000000a020400080000080180000200200310000040000140400000800010800000000200000000000024000000000000000000000000000000000000200010080008000000018000000000002040000000000008000002000000000400000000000000020000000001000100400000400000001000000000000084040000002000a000000000000000400000000000000000000008000000000000000001400000000000005000000000000800004100000041000000000000000010000000000000000000000000000000002000080000004000000000000000000000000008100004200000000000400000000000000008020002000000010000010000000040020000000000000500000000000000000000000000000400000000000000000000000000000020000000008004000008000000000000100080204000000000000001001000000000000000008000000080004000000000000004000000000000000028200000000000000000000000004000000000000000000000000000000000400000000000480000000020800002000000000000000000000000000000080000000001200800001080000001000210008040000000000010000040000800400000100000000008030000000000000000004000000000000000000004000000000000000000000200000010008400000040000000800000000000000040000000010000000000004400000100000400000400000200000001000000000000200000000000000084000000000004400000000040000000000008020a00000000000000000080000800000002000000000000400002000800900200000000000008090001000004000000000000000100020000000008000000000008000000000000000000000000000000080000000000000201000000401040000000000000000000000000000000000000000000040800001000000002000000000000400000000040000000000020000000000000200000000000060000000000002000010001000400000800010800000000001000000082800000000000020010000000000000000000000000000000000000000000010021001000c04000000000000000000000008040002000000000000000000000000000008004000400000000000000000000000002000000000000000008000800012100000000000000000200004010000000800000000002002000000000000000000000800000000000100004400010010000000020000000000000000800100000020000000080082008004000200000800000040000000000040000000002000000201009000000000800004000400010000800000000002000000200000000000000000808000000008081000000080100000000010800000000001000000000000200802000002000000040000080000000100000100000004002000000040082002000000002000000000000000000001200000050200000400040000804000000020000000001000200000000000400000142004000000000400800000000000000000000100280000048000000000010100000020110000000000002001000008000040800800080000100000000021020000000001004000000000000900490000000002000000800000000000000400000000000004000000080008008220004280020001000140004002000010000000000000100140000000020200400000401000409000800000004040300080000009020c00200100008080000008001a100200000200008000000008001000000000400100000000000208040080008020105004000000000400000000000080002000100000000880004001000080000000004002000000000000000002000012000000001004000000000800400000000000020000000000000000008800000000000120000002400204084200005100800000400200100000000020010000800000400000800800000000100000040001000000000000000000010000080040000000420008020000001000000000000a0000040080000000000000000000041000220000000004000004004000801010000000000000000210000008000010020000000040040000000000008000000004020001000000000000000100008000002000004000002000000c000022000289010004080000020000110000104000000000200004000000000000010021000000002002005000000000000020000201400020000000000208000000000001000a820000000240090400000000002000000000000000012000107008080800014000400000001000000000000002011400040420000080000800000008200040060480060004000020004000200000200000000a1042080800012000110080000888020000000110010000100000c0000000100000000020000004000000801400010002000000002100028042001008000080000200904410000020000000001000080000000025000100000200800010000020000400000000000000000000400000001840000000000002402010000041400000000008000000000800000200000000004400010000000000100000300000000000000000084000000000000000200100000000204800000000a401000000400000000000008000000000000000040000002040000008000000000000000080100000000000000002000000000000000000000080000000000100010020000000000000000000014220000010800000000000020004400000000100040000002800000010000000008000000100640020000010000004000040000001400001080002005020040000000a800000000000000000000000000000000a000000000001402800000000004208000000001801000800000000001890010100080000008000c010000020000000400000000000000000200008000800000000000002000000000000c000008400080000000080041000020004004000000080000400100080000000000012000400000000000002002100000000020000008000040000c00200008100000084000020000000000084400010000001000000040a0140000000800080000000400010004000000000000008200000000000000000000000000000000000200008000400000200008000000000010000000000000400000041000000000000020000000082400002000010000000008000000000000000000000e0001000002000008000000000000000000000000020020008000000000200800000000010002000080010000400410000002000014000400000000010000000000003010000000000000820000314000000040020002000000000201000000a000000000c202000200000000001000180000002000000210080090001000040400001000048000000004000000000000810000040000000084000000000000000000100000000000000000000000000080008400240000000000000101000000008022100000000000401180400000000000080002004000000030800000000800000000000000c40000000000002110200000000521000000000000008000008000000004004000040000000000240000000080002000000000000031000000000204000020008020100800080000000000410000000000020000000000000000000b00000180400000000000000810000000000000000200000040000000000100084000000000000000000000000000000000480000220020000810000188000000000050000000000200000000040060600000490000400000000440041000100008000200000000000020000000000000080400000082414100400000000000000000e0000000020008000001000000000000000000000000000008000000000000000000200000000400000030000080001002000000004000800000020010800100000016004000c01000000000080008000000000000000000004000000200003000000000000048000000000021000001401000000010000000000000000004000000000000000100081000000200000000800000804000000000100000000000000000000040000000000000100000080000020400008000800000000000002000000000000400000482000000000010000040000000040400000000000000000000000200000000000000000100800000000008200000400000c008001000000041000200000020000000000000000000000011000040000000000000020008800000000002000400004000000882001000002000000400000200000000000080004000000000100000804002000000000000028000200000100000a080000002008000000000001000000000100000000000000000000000002000000000000000000000000000000000001240000004000400080004000000000000000010000100000000000000180000000020000000000000000000000020000010000000000000000000200000080801000000000040000000410004000000101040800000000008040000100000000000000400000000042200000000000001000000000020000010000000000010001420000000000000800000001c0000000008000200200000000840000020400000000000028000002400000004800040100100000040030000000000000000000010000000000000040042000000088002400080000200080100000040000000000020000000000000220000020000000081000000204000000000000080000000004000000000000040000000000080000010000012000004000090000019000000000041000000000000008000000050008000000000400020000000000144000000000000000008000000000004004000000000004020000000000100000000000002884000000000000010000000100002010020000040000040000000000008030002000000000200000000000000010020001000000040000000040008001801020240000204000001020020800000400000014000000000000000000002000000000000000000000000000000800000000000010000000004000000000201000000200000000080000100002000000000800000000000100000080000000000008000000000000004000040001400000000000001000000001000201082040000000002000010000000040400000000000000000000800000000000002001000001800480000001000000000120000000000000200000200000000881010000040012000000080100400000000020000004000100400000002001400200000000080400002004000000800000000000004000000200008200000000100040000000000000100400000820000001000000000000200010000020000001000000008000000000000000000000400200000000000040008000000000001000000000000000000000000000200040000400000000000080000000020000000000000002041000100000000000880000000000000000000000000000000000080020400020014000080000400000010000400000010000000100000000082000000000000200000000000000000000000001200000000000000101000010000000004000000000000800040800000000001000000000000400020000800000000000000000000020080000100800280000020000010000000040108001000000000000020a000002008000000200000000082004000000000a00000000080000500008000008028400000000100080100800000000400000040000001201000000001200800080000000100040080000000200002200000000200840000000000002000000000000400000000000400020100800000000820000000010000080000000080000000200000000000000002040000180000000000000400000090000000000000000000400000020000048000000028000000000000000100000120010200000200000010020000800000040000100000008000810000000000200000000000000000440000000a000000000000000040420400400000400000000014000000000000000000000000000000000000000000000000010000800000000001000000000080040000000002020000202000000000000100080040000000000000000000000080800000000008004020000000004000010000000000000000000002000101000000400100000000000200000000020000800000004100000000000c000000000000020000000000004000100000000000000000000000000000000002000000000000000200000000000000000000000004100011000000012000000018000000000000000000000000000030000000000000000000000000000000000000000000000a00000040020000100010210000000000000000001001024080000000000002000400000000008800000000000000000000000040000000400000002004000000000000008000000000000000000002000000000200000000000000800000001040100010400000000000000000000000400001000000010080000000000100000000000c10000880000000000000000000000000008000000000000000080000006800420080000000004001008004000000400000000002000080000000001400000000040080000000020000000000001002000000100400000000800000000080000800000000000000040000000040000000000004000000000000000000000000004000001000020000000000000002400000000000000120000000000000008200000200000000000041000000000000001000000000000108080000000000000008800000000000000000020000000000000004000480000001000000000000100000000000000000000000000001000000000002000800004014000002401000080000400000080000000000000040000000000020000000040080000000020018800000100000000004000000000000008000000000000001000000000040000000800000400008000004002006100000004200110800000000042002000000000000400400000100000000120000001000000000000100400000000010000020a10000000200000810000280000100040000000000008000000000810000000000000051004000080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1285554175 4 lowWeights highWeights (1285029888+i) || R86RankSplit.branch 1285554175 5 lowWeights highWeights (1285029888+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
