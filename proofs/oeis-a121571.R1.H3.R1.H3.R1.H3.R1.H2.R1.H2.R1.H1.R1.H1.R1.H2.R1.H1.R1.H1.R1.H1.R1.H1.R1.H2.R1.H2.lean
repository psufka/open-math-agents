import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

private def localWeights : List ℕ := [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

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
namespace HighBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount
open FourthExchange FourthExchange.Numeric

private abbrev rank : ℕ := 5
private abbrev ceiling : ℕ := 944242687

private def clip (win : Window) (lo hi : ℕ) : Window :=
  let start := max lo win.offset
  ⟨start,FourthWindow.trim (win.bits >>> (start-win.offset)) (hi-start)⟩

private theorem clip_bit (win : Window) {lo hi q : ℕ} (inside : lo≤q) (under : q<hi) :
    (expanded (clip win lo hi)).testBit q = (expanded win).testBit q := by
  by_cases here : win.offset≤q
  · have reach : max lo win.offset≤q := max_le inside here
    have small : q-max lo win.offset < hi-max lo win.offset := by omega
    simp only [clip,expanded,Nat.testBit_shiftLeft,decide_eq_true reach,decide_eq_true here,
      Bool.true_and,FourthWindow.trim_bit _ _ _ small,Nat.testBit_shiftRight]
    rw [show (max lo win.offset-win.offset)+(q-max lo win.offset)=q-win.offset by omega]
  · have outside : ¬ max lo win.offset≤q := by omega
    simp [clip,expanded,Nat.testBit_shiftLeft,here,outside]

structure Step where
  weight : ℕ
  lo : List ℕ
  hi : List ℕ

private def next (s : Saved) (t : Step) : ℕ → Window
  | 0 => clip (row (unpack s) 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (row (unpack s) (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (row (unpack s) i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def runOne (s : Saved) (t : Step) : Saved :=
  forceWindows ((List.range (rank+1)).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤rank) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<(rank+1) by omega),Option.map_some,Option.getD_some]

private def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range (rank+1)).all fun i => decide (
    (limit t.lo i < limit t.hi i → limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i) ∧
    (i<rank → limit t.lo (i+1) < limit t.hi (i+1) → t.weight < limit t.hi (i+1) →
      limit lo i ≤ limit t.lo (i+1)-t.weight ∧ limit t.hi (i+1)-t.weight ≤ limit hi i))

def fits (lo hi : List ℕ) : List Step → Bool
  | [] => true
  | t::ts => fitsOne lo hi t && fits t.lo t.hi ts

private def weights : List Step → List ℕ
  | [] => []
  | t::ts => weights ts ++ [t.weight]

private def lastLo (lo : List ℕ) : List Step → List ℕ
  | [] => lo
  | t::ts => lastLo t.lo ts

private def lastHi (hi : List ℕ) : List Step → List ℕ
  | [] => hi
  | t::ts => lastHi t.hi ts

private def around (load : ℕ → Window) (t : Step) : ℕ → Window
  | 0 => clip (load 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (load (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (load i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def rankAfter (s : Saved) : List Step → ℕ → Window
  | [], k => row (unpack s) k
  | t::ts, k => around (fun i => rankAfter s ts i) t k

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤rank) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤rank := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤rank) :
    rankAfter s ts.reverse k = row (unpack (run s ts)) k := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.reverse_cons, rank_append s ts.reverse t k hk, run]
    exact ih (runOne s t)

private def rankPair (w : Window) : ℕ × ℕ := (w.offset, w.bits)

private theorem unpack_pair (w : Window) : (⟨(rankPair w).1,(rankPair w).2⟩ : Window) = w := by
  cases w
  rfl



private theorem reference_step (w : ℕ) (rows : List ℕ) (k : ℕ) (h : k ≤ rank) :
    lookup (FourthQuotientCount.advance rank ceiling w rows) k =
      FourthQuotientCount.newCell ceiling w rows k := by
  simp [FourthQuotientCount.advance, lookup, List.getElem?_range (show k < rank+1 by omega)]

def Exact (ref lo hi : List ℕ) (s : Saved) : Prop :=
  ∀ k ≤ rank, ∀ q, q ≤ ceiling → limit lo k ≤ q → q < limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup ref k).testBit q

private theorem one (ref lo hi : List ℕ) (s : Saved) (t : Step)
    (legal : fitsOne lo hi t = true) (old : Exact ref lo hi s) :
    Exact (FourthQuotientCount.advance rank ceiling t.weight ref) t.lo t.hi (runOne s t) := by
  intro k hk q bound lower upper
  have need (i : ℕ) (hi : i ≤ rank) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have current := (need k hk).1 (lt_of_le_of_lt lower upper)
  have same := old k hk q bound (current.1.trans lower) (lt_of_lt_of_le upper current.2)
  rw [at_row _ _ _ hk, reference_step _ _ _ hk]
  cases k with
  | zero =>
    rw [next, FourthQuotientCount.newCell, clip_bit _ lower upper, same]
  | succ k =>
    rw [next, expand_union, Nat.testBit_lor, clip_bit _ lower upper, clip_bit _ lower upper,
      same, expand_shift, Nat.testBit_shiftLeft]
    by_cases reachable : t.weight ≤ q
    · have prev := (need k (by omega)).2 (by omega) (lt_of_le_of_lt lower upper) (by omega)
      have pred : limit lo k ≤ q-t.weight := le_trans prev.1 (Nat.sub_le_sub_right lower _)
      have nextBound : q-t.weight < limit hi k := by omega
      have prevBit := old k (by omega) (q-t.weight) (by omega) pred nextBound
      simp only [FourthQuotientCount.newCell, if_pos (show t.weight ≤ ceiling by omega),
        Nat.testBit_lor, Nat.testBit_shiftLeft, decide_eq_true reachable, Bool.true_and,
        FourthQuotientCount.trim_bit _ _ _ (show q-t.weight ≤ ceiling-t.weight by omega), prevBit]
    · by_cases small : t.weight ≤ ceiling
      · simp [FourthQuotientCount.newCell, small, Nat.testBit_shiftLeft, reachable]
      · simp [FourthQuotientCount.newCell, small, reachable]

def referenceRun (base : List ℕ) : List ℕ → List ℕ
  | [] => base
  | w::ws => FourthQuotientCount.advance rank ceiling w (referenceRun base ws)

theorem reference_agrees (cost : ℕ → ℕ) (base ids : List ℕ) :
    referenceRun base (ids.map cost) = Balanced.runRows cost rank ceiling base ids := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, referenceRun, Balanced.runRows, strictRows_eq, ih]

theorem run_exact (steps : List Step) (base ws lo hi : List ℕ) (s : Saved)
    (legal : fits lo hi steps = true) (old : Exact (referenceRun base ws) lo hi s) :
    Exact (referenceRun base (weights steps ++ ws)) (lastLo lo steps) (lastHi hi steps) (run s steps) := by
  induction steps generalizing ws lo hi s with
  | nil => simpa only [weights, List.nil_append, lastLo, lastHi, run] using old
  | cons t ts ih =>
    have both := Bool.and_eq_true_iff.mp legal
    have updated := one _ lo hi s t both.1 old
    simpa only [weights, List.append_assoc, List.singleton_append, lastLo, lastHi, run]
      using ih (t.weight::ws) t.lo t.hi (runOne s t) both.2 updated

theorem init (lo hi : List ℕ) : Exact [1] lo hi seed := by
  intro k hk q h w bound
  cases k with
  | zero => simp [seed, row, unpack, expanded, lookup]
  | succ k => simp [seed, row, unpack, expanded, empty, lookup]

theorem flip (ref lo hi : List ℕ) (s : Saved) (old : Exact ref lo hi s) :
    Exact (Balanced.reverseRows rank ref)
      (BalancedWindows.reverseLimits rank lo) (BalancedWindows.reverseLimits rank hi)
      (reverseSaved rank s) := by
  intro k hk q bound lower upper
  have ix : k < rank+1 := by omega
  simp only [BalancedWindows.reverseLimits, limit, List.getElem?_map, List.getElem?_range ix,
    Option.map_some, Option.getD_some] at lower upper
  have exactBit := old (rank-k) (by omega) q bound lower upper
  have getRow : row (unpack (reverseSaved rank s)) k = row (unpack s) (rank-k) := by
    simp only [reverseSaved, row, unpack, List.getElem?_map, List.getElem?_range ix,
      Option.map_some, Option.getD_some]
    cases s[rank-k]? <;> rfl
  simpa only [getRow, Balanced.reverseRows, lookup, List.getElem?_map, List.getElem?_range ix,
    Option.map_some, Option.getD_some] using exactBit

private theorem transfer_rows {s t : Saved} {ref lo hi : List ℕ}
    (same : ∀ k≤rank, row (unpack s) k = row (unpack t) k)
    (correct : Exact ref lo hi t) : Exact ref lo hi s := by
  intro k hk q bound lower upper
  rw [same k hk]
  exact correct k hk q bound lower upper

private def lowWeights : List ℕ := [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]
private def modelMask : ℕ := 0x200000000400000000000010010000000000000000000080004008000000000040020000400001000030880800000000000000000800000000000040000000004000000000020001000200000000008000000008000110008000000000000020000000008000100000000000001000004000000000000010000001000002001000404000000000000000000000000040012000001100400000000031400001c0000000000800000000000400200000000210000040000100000100000008808010004000002000004410010600000800c000021000040000000000000000020000000000000000001000000800000000000000000004000000010000000020001000000000800001000000002400000000000401000000000000000000000002000000000020200000000000000000000010000008000400081002000004000000000000000000000080000000802020000200000080000000200000000000040000000000008400000004000000100000000001100420000000000081000000000000200800021040080800000000000100000000001000800000040180040000008000000000400000000000000000000080000000000000080000000810020200040080004040000000090000401020000100002000000000020002000080000002000900000020000010082440000200000100000000000010040000000000002000001000002000000000000080000001000000000000008000001008004800000000080400000005000200000400100200001000000000000000050008000080100008000000000100000010000020000000000000000000400040080000080000004000000000000200082080000000000400000000000000000000101400000000000000000000000000000000041000000000000000010010004001000000000000000208000000020041008008000001000000000080800010008000001000008008008004010200c0080080000000400000000000080000000000000000080020010000000000000040000080000000000000000000020201000001800008000000000000020001000000884000000040000000000000000000000000008000000000002000000200000000020000000000000080000200000010000018000080000100010004020000000200020200400000800000000001000001000000000000000040000008000000000000000010200000000080000100080000001000000000000400080000000400000100200020000000c08020340800080080000000000000204000008020000000004000401000000008000021041000000000000300000020000020000004203000000001102200040042002000000010000820000000080002080020004000000200000000010000000000000000080000410000111000040000000000000002400000400000200000080208401008000002000060020280000000014000000000000001000000000180008000000080400000200000001020000000000000020800001080000002000000004400400000000000000000000000020000000000800800000000042001008201001400000000800000000000000000000000008000000000000002040000000000400000000010000000000000000020200100486100000050000000100002001020000000000000000000c1000000000a00000001040100000000000024001000000801200000080000000000200000000010002400000000000080000000000108000010060000402000000608080000020002040000000010000000000008000040004000000001240040000000020800004000100100200000040000000000000000000000004800000000020000000020040080000000000000100000000000000000000400200014400000000000040000020008008000000044000000000200040000002000000004040408000a104200010000000c000000000004800000000400000000202040000000001000000000000000080020000002000000000001014000000011200000000000808000000084000008002000000000000000000000000000800082000000200100101000000020000000000020012000000000020000000000010008000000000000000000000400000c000000000000410080000000000000000000040000000000002080200000000248000000002001000040000020100080000040000220000400020000001c00010400000100000000040000280000000080000000001000100100200000000040022820000000000100000200040000102000000100000000000020800000000080000000000000002810000000000000000004080000000000000000200008000002000200000000000020000000000002004000000010000800080000000000414000010001200000000000000000000000000000006000040200000000020000020900080000000808020000040000000008000000000000000000000000002000000000000000000001000000000000000000000000000000000000000020000000000020000100000004000000000000000000000000000000000040000008100004400000000080000000000000100000041000002002000810000000000002080044000040800000000040000100500000800800000000008100000000000000000008000000002000000200000000008008800000208000100020000000004000000000030010000000000002000000000000000000001000000000000000000100000000120000100000000000001804000480400000400000000002004040400001008000040000000820001002010400000000008080000000400800000000000000000014000004200400000000200000040000000c004008000000000000010800084020000000000002000100080000000000008000800000001080000048000280480010000008000000010000020000040200000000000000400000001000000000000000900800000000000000000004000020000000000400000000080000010000000000000010090000000000000040010008000004806001000000000040200400040000000002800080004800080000000001000000000000004000010100000800080110000000000000080004102800000000000000000000000000002000000000800010000000000800010000000000000001000008000000000000000000000000200000000000000000301080320000000000802000040002000010200000000800000020000100004000000000401040000000080000000000104000000c00000820000000000000000000080000000110008800400000002000000200400000000000001000800000000300000000004080000000000000000800000010000002000000000280000000000000200000008000000000000488000001000008000000000000800000000000000080012000000000000000000100000000000000000020000000000004000040000000010400400480000000000200201020000000000000010008000000030080000000210000002000000000000000000000000008000000009200040002000000000100000000000420000000000000000040800000000000000000000000000000000400010000000000120080020080100000004080000000008010000000000000004000000080000000000800a8000002200004000000000010000200000200014480000000800440000000100400180000000000120000000800000040002000000000020000014000000000000080000001000400040000041902000000000800000408200000002008920000000000004024000000000100000000000000800200100000000000000000000000010000000001000040000000008008000000000000002000000080000000200000000201000000000004010000008020000000080000000000000200040020000008c00000000000080000000000200000000015000002000000040100400000010080004000002200800000020000000000000000008020010000000800000008100000000000000000000000000000000000000000000000c220000084200030080000240802000000000880000100000000000000100008010000000602010000000080404000000000000000000000800100000000020002000000080080000000000000000000800000000000000000000000000000004040000000000000140000108202020000001000000000000010000000000040000000000040000200000000004044000004000000000000000004500000000010000000000000420000000000000000001000000000000000040000000008000000000201200008000000000000000000000000200400008a800000000000100080000000000000004000000020800a000000008000000000000000109100000000000000000000000004000000000000010000000000002000000000000000000400002000008008000000001000000000000000000000000000002000004000800200001801040000010000100018000000000010000000020000000000000000080000000010000000000100000000000000000000000000000000000084200000100000000000000020000000008000200000008080000000000000000000000001000000800000000000000000000200000001000400002000000000000000400000000000001000002000000000004000020001000000000008010000000000004000100008000000000000000000000200002800000000000000000000000030080808000000000400408000008001000000000008404010000100000800009080000000000002028000000000000002000000001000080100000000004200801000000040002000000000010000200000080002000000000100000000000000000000000000000000c80000010040000200000000000800000020208200000000802000040001000001000000000000000000000200000100000400000000000204002200000400000040000000000100000400200000200000020010000800000000004100000000000400400000000080004008000018000000500000000000100040000108001001000400080002000000000200088000000020041100000000000000000000000000000008002040000000200000000000000000000000000014000000001000001800000000000008000000001004800001000200010000000100000900000000000000400200000002240000000028000000000004008000000000000204100020000000200000400200802080000000000000020180000800000020000200000000000000080100000000000000000002000000000000080000000000000000000000104000000008000000000000000000400800000000001002008000802100800000002004010000400000000400800000000080020000000000000c00004000000000000000040000000000000008000000000000000040000008000008000021000001000200000000000000000010000000000180000000440000000000000000000040000000001000000000100000000000000080000000000000000000000000000000400140000000000000000000000000000200001000000070000000100402000001000880000008200000000000000004000000000000001800000000000140000000010000000000000000002000000000010008000000004001004000000000002000100000000100000008000000000000100800000000280020020404081000002000100100008040000000000000020000000000000000000000000004800000000010080000000000008000800000000000004000000000000c00800000000100000000000000000100010010000021000000000000000000400800000000000000000100004140000000000000000000000004000011000800000c0000000200000040009100000040000000002000002000080000010000000000080000000000000120000100000022008000000000000300000000000000000000000000000000000000100000100000000000000000000000100000000800000020000000000000a4000080004800001010000c000000002000000002000400100000000000004000000000000002020000000000100000000000000000000082800000800000000000000082080004000008080020280000000002000008000000020000000000800a8000000001000000080000000080000000000000000002000000000004000000000a00000020001002000000008000400400000000001000000000a0000000000000000000100000000000000016020008000200000000800002000000200080000002000022800000000014000000020000040000000000809000000100000000001400000000000005000000001020a000000300002000200080000000000000000010101400800003402000000100000000000000100000200000000000000000002000000000010002000000000000000002000000000000000080001000200000400000004044040020800000084020000000000000000100000000000200080005000000800000200280100000040010000800000020000000000000000000080000020000000001000000000000800000800000000000010408000000000802000000000008000000010000005800000000000000000000000000100000000040020000000000000000000204000000002000000000000000200000800000040000100000000000080000000040400000000000000000000010084000020009020080000800000000200100010000000000000000000000001000010000020000000000102000000000000800000000000028000000000121001002000000000400000000000000409000002000000000000000000000000000000060002000000800000000020000000000000000000010004000000000000100000200000040000040000000200000010800000000000801000000000000000000040100100000000020000000400003001000009100010000000200000500000000600000800009000000000000000000200041000000022010140008000002000000000000000000020040000000008004801000000200000000000080000000006200000462400000000000000000000200000000000120000040000000000000000840000000010008000000000080000001208000020000000001200080000000000010000000002800040000100008000000800100000000060008000010000001000004000008000040000000000000000000400020800000000044000000100008000000000000000000000000800c000000000000800000040000200000010009000480000080100000400000100000040020000008002010200800000040020000000000000000000000084080000200000001000000000000004019000000000a00040000400000008000000000080000001000200000000000000000000000018040000801000000080000000000020000000004000000200000000000000020000010000160408008001000000400000040080010000000800002000002000000000000000090000100008100000000000200800000000000020200000000020000044800000000000900000000000020000004000000000000004080080000000020008000010000001000002800020000000000000004012004000008020080000000000000000000000000000000000800000000202000000000000008208000000001000001000000102408000000001000020000004800000000800000000000022000000000010000000000200000000000000000000000000002400014000000000000040011000000008010042000000000000000d000000000000080020002000080000000020400000000040000400000000000000000800004000000000008800000000000000000000000000000004280000000000000000000400001000004002000000000010040801000000000002000000000800000001400000008020040408002020000004002000000000000040000000200210000008040480800000004000100000000000000000000000000000000004800000000008000004000000000000000000000000000000000000000000008000a00000001000a00000000000200008000000022102800000000000480400000000000001000000000012200000000000000020000000000011010007008000000000c100200010000000040008004000000000400000000000000000000010000400000002000800000480000000000000000000000002001080000000000000080000410000000000005003000044400200000000040000020000000100000000000020000001000084010010040004000000008000000000000220000000000000000840020000000000100000000400000010000040040002044000000000000000400000040000000000000000000000400000000400040000000000008000010000000a0120100000000200020080100000000080014088300418010000000009048000000000200400440000000010000022002000000000000000000000000010040000000000000000000000000000000000080000000010000000000000008000400000100100000800020000000800010000800000000000000048000020802000000000008000200000048000000000000000000100008810000000000000000000080000000000000001000000000200004000000000000018008000000800000002000000000100041820000400000000000080400000010000000200000008020200000200100000004100180000020000000002000000000040001000000000000000000404000040000000100000100000004000020000000001000080000000000010000000004000010010000000000000000400200000000000000000000000000002000000004040000000004008002800000000080000200000000020000000002002100000000000000180000020140000000000000010004020020000000000000800000000042004000020a014000000000800800000000180000100000000000000000000000000000000140050000000000000000000000000000001002000000002000000028081000008000800200000000002040000000000000100082800000028100000000080010000000000000001000000000000080008000000044000000010000000400202000000002004010000000008000000000000000040800400000080000008802000000008000000100100020030200020004000000000800000000400002000001001001040000010a000010000000000000000000000000040000000000000040080000c008008000000000400000000010002000100000000000010000000040000080000000000000000100000002040000200000000000400020048800004000000040000000000000000000008000100040002801820002800000000000000000000000000000204010000200000000100000100000008004000010000000000200080000000000010000000080000080008001201000000000048000000000000001000000200000020000a4000800000020000000000090000000000200000000001000c018000000004000000001000000000000000040000000000000000000000400000020000000000008000800008000000000000000000000000080000000000020000000000904002000028000000002000000000000000440000400008100800090002000000040000000000100040100000010000020082000010800000000010000001000000000002000004000000000002100000000000000000000000010000000000000000000800000000001000000000000504000040000000a00000000040000004000000000000050020020000000000000001000040000000400000000000000014000081000080000004000000100800000000000000400100000801802000000000304008000000200801000000000000000010000000002000004000000120001000000000000100008000000000000000000000000000100000000000000000000000444000000000000000000000000000040010000000000002000020001000000000000200000000000000800000004000000004000c004000010040100000000000000000001401000000080040000000400000008000000000000000000a004000008000040000100000000000010000004000108801000200080000200000804800000000000000004001000000000000201980000000004002000000200a2040010000002000000000000000000000022001000000004000080000000002000000084800000000804004000000000000008001000000c0000020000000000000000000010000000000000002000010400000800008000002000040000000208000000020000000080000008000000010000024020000008c04440000000000000000000008200002000000002100000000000000000900240000000000000040000000081000000000000004400001000000800000400100000040000020040020040002400020000800400080008000000110000000400000008000000000010000010000008000000002800004000000000000104004000410000100110000002000012000001200000000000004000008000800801000000082000000100000000000900000000000000000010200020010404003000000200010000000000100008024000000004000100000000400000c00000000002080001000000809200000000003400000000000008000000000081008200000c20000000000002014002000100409000000000004000084000000000000200000004000000000000000080000000000000000000006000000000200000000100000020000000001000040000000000000000000008000014000040800000000010100000100000000000008004000000008000000000000000000000000400004000000021000000000000010000000004000000800008000000000001000000000000000000400000400002000080010000000000000000000020000200800000082000100000000000000080000001000000000200008020001000040040088021000004140008400000020000400002002000020000100000200000000100400000001100008000000000000000104000000000000100000000000000400000000200080000000000000090000000000000201800200000040008000002000001000010000000380000040800c00080108000000000000004000088080200000c00001010800020000000000004000000000090010040000000000000001000000000400200000000000800008011002022000200000001000100080080000000081120400020200800000100000000000000800000000040100200000402100000000001020000428000000800000000210000000000000000000080000006000010000002000000010000000040020400800080040084000008000c00641000000200000000400000000000001900004000110000000020000200000002000000810004000000100000204000020000804000000000000100000010a400000400000000000000010000000000000000080000000000008008000000000008000000000000200000000000000002000002000000000100002000000000000000000000000040000200200100000000010000200000000000000000000041000000140000000000800000000100000500000000000000040000020000000822000000030000192008000000210005000001000000100800020000000902010021000000002000000000000000800100000000000000000000084014000200200000000000000040100000008000000011010000000040000000040000000001000000000000800000400001000000000000020000002000004080000000000010040000000000000000000000000008000000000000000220000400000020000000000020100000000000000000002204000000000040040022000400220800000040000000008104000200440080008000082000020004000000800040000020000000000000000001000800200200000000000200008000000000008000000080108000020000000000400400400001000004000000000400040100000000200002000000020800000100000000000001010000010000000000002000000000000088000000002008000400021001000000020000000200000800080000000000000000000000020000040000400000000020000000000000400202000000000000010000000400000800000000000000040004200010000002000001000000000a000004000000000000000004000000000000000000800000028000804410004000102400004080000000400000400000001004000000000400000000000001000004090000204000000004000000800000000000042100001040000400000000080000000000000208000408028000800001000208000000000000080080000800000001000800200000000810240080280000000000400000202000000008020000000000000000000008000000000408000000000000120800002000000000200000000000002000000000000064000002008000400000000000080004400000022000902000000000400000080000000002000010008000000000300000008000000810a00200000044000200800000500000500040020080000080040800200000480000040000000000800000000000112000000002201020000000000004080000100000010000400000010000000010000000000000000000000000800080800000006008200040001000040000000000000080000000002000000110800001000000000000004008204000440820000000040000800100080410000010000001000002000000020000800000100000000010000000028000200000001000000000000000000000000080001000002000200800800000040020800000010000000000000601000000000000000000000000000000400820000000000260000000000200010000408000000000008000400000200080020000020000000000080080000000000030040200000000000000000000000a80000000001040000400000040100088004000020000000100440000000000000900200010100000800000010004010000000008400400000000000000000000000020000004000000000000000400001000000000480228008040002000800400000000000000000000000000000600000000100000008800000000000022000020040002000040000080000040000020000000000000810421080002000000000000220019001000000080000000000010000000000500000000000000080800000000401000000000000000000000080840000000000000000100800044202000000004000000010092040000000000000032400000100000008000210400000008000808000008000054420401010000004040000002040000000100000000000000c000500832000800000100088004000000011000000800000000021002200000000000400000000000000080000040240001000000004040010000000000000000000040000000000001000000040000000260a000400000000000000200000800080000010000800000000000000080040004000008000000000000010000008000204000000000000004100000080000000000000000020001000000000000004000400000000000080001200000000000000000000882000808000100001000000000800200000040000500000000000000022000400000100000001000001000200a00200002000008000100000040800000000000000000200100010002400000000000000000800000206000000080000400000014000002000a000080a0000004800000100008180080000000100000020020000204000410040000020000000800000000040000001000004180000000000020040200080000020000100000000004080000000004000000000800000000200000000000000000000000060000000200204000000000000000210000010000000000008000000000240400800000000402000000004008000000004000000004000000001000010804080002002000000006000000000001040000000001018010000000000000000400000001100000008000000000009000000010402000040000000260000000001001000004000000000008810010100000202000000000000400900000401200000000000020000008000000000000800000020000000000000000a04000000020004100000020020080000000000000010000048000010104000000000000000010000000000000100000000021000c10000000042020000008400008008000000001000020000000200004000000c044000000040000100040010000000040030001000000040000000000801000000001020000022008000200000010000060000110000100000000008000000000000004600002000000000000084000000000010040000080000010000080010000001000008000000004000000000000800000000010002000001000000000000000000000004000020000100400110000008000020000000020008000000024000a80008000002000010200000001000000002000108001000008000000000000004001400000201000004004004018001800010000000902000000000404400000000080000002000000000004000000000001224000400801000000004000001000000020400000000002000000001012000000000008008200000000001000002000000000000800400c000000000010000008040002204008401000000000002001000000000000600040008020008020011008001000000044000000200800002400000006000004200000400000010000002000002000000000000000000004402002001000000008050000002001100008000000020080000000000010000000000a0000000000000000410000000080000000000040000000000010100001001000000000000000000000000808000020000000000000000000000200040000000000000100000400004080000000000c100200600008028020000000004000000a00400000005002000010000000401201000004000000a000000001001000400000002040000002001000008600000000000420000004000004000000000000000400000000000080004000000200008000000000000100000000000060000000000000000004003000000000000000000040100000000020020000000000000000000080c04220000020002000080200800400000000820000000108000000080100000000002400000000000000240000000000000200200000400a000c004000200000000400000000000000000000030000005000000000000000000000000000001008000000001000010000000280400000020000000000000000000000000a0020000000000000010040000000000000a800081000000000008000120000000000000400400001100080000000004000000000004000000000008000000908000020000000000000010000010040000002000040000000408002000000001000000000000000008000000004000000000000000000000000080000010000000021010000000000000000000010004040000000000000400004000000800000000000000002000000000004000000000000008021000004000080100000000000001000000000000004008000000000a2100000000201880000000000000000000000002100000000404000000800802010001010000080000000080000000000000104000200020000001020800000020000100000000040000000800000200000000040000000002200008002000000000220000004040000000000000000000000000000000000001202010000000000000020000040000000080000020800010000000000080800100080000000000000000000000000800000000001000000000010000000000020000000000000000000000002080000002000001008008000000000000020100400020004000000000001000000200000000000000000008100000000408200080400000000490020000000410040000002080100080000000000002001000010000000010008080400000040000000000008000000000000000200002000000400006008000000000011020400000802200400000400000800008000000000044100000080000802000002000002000400000000000000100020001000000000040000000000000100000000000828800000000020000000000000000000400400000440011100080008800000000200000280004100000010000008000100000180480000000000000200001000000040900000000004080000000008000400000001020000000000080000000000000000008000000000004000000000012100000000000040000080000000000040000000000000000028000000000000004200000000040000200010448000010000040000010000000000000050000000004008000000800000008000000040000008008000000000000000000020000000800000000004000000000000030000400080002000000000240000420008001800110000000000204080000000000000010000044000001000000000000000000000000808100200000000800000020002000000000100008000000001001800000000000000000040000000080000010000004000000080000000000000100000000000004001008040000000000000000008000008000000010000000000000050040000000000000401080000000480000000020000020000000000100000000000000020000000000000000000000020010000000000000000800040080018000000000400200000040000000008000000000042002000000000000000000040004000000200010000010000920000200000010408022000000000000000004008400011000080000000000000208000000000100820000000000200000800040000805000000080800000000400000000000400000000000002000800020000000000200000000000001080000082c00400000000000000400080200040001020020000000200140000000000000100000000200020080000010000000008000000000082002000000000200008000001040200100000000402000300c01000000000104000000000000000000000000000700000184000000000000000010001000000000000000000000000000000000480012000000000200800000000044000000000000014000000800000200000000000000000480800000000000000a200001008800400000102000100000000020000000000400400000004008008c0000041100000220000200080042400000000000820000000000000080200000820010004008800200040800050000000000040004000000000000000000000000000800800000000220000000000000000000800000000040000000000002000000000000000000000208400000000010000000002000000000000000000002000400000000800000c021100000000000000000000000000000000050000000000000000000000000000000000000000000000008880000000000000000000000010040020008000200000000000080102000000001000000000000100000000000000000000000000020000000405000400400000000000000100208000000000860001002000000000000060000100080008000000800000000001008000000400000802000000010001000000100000054000004000400000000000000000000041400008100000000000020000000800204000000000000400088000000020200000002810001000000000000000000000080001000000400020020000000800000040000001800000000c000008020000000000000008000008040000000200010000000100000000040000000100008020400000100100000008001000000200042000000004000040200800011000000000000000001200000000000000000400000000000000090000000000001000000200000800000400000400000000000000000080000020000040009000000200000001008200000040800000200000000000010000020c00000000000081000000000010020000200000000020000000200000000000400000010000006000000000000000400000000000000080004002000000000000000002000000200000008000000000801000002000000002100200000004100008001000000000000000000000020000000001000000000000000000010000000000108000000200000000000080100000000008008000000000004000000200000400000000020000000000000020000000000102000000400000000000000000888000000000000000020800004000000000000000000000000000000000000000000100000000000000800000000000000000000000000000040008000000081032100000060000010000000000000180000000000000000000000004200000000000001180030010000008800400020000000000008008000000000000400880240002000000200000400000000000000000000000003000002000000000004400000000000000600000000000004100080100000000020200c00010000100400020012000000000000002080400000000000000000000400000006000800000040010000008000000000000000400001000000000000101000000000020804000000000000800000020000001008008004000000000000000c001000008100000040000000002008000000000000000000000000004000000000000000024000000800000080000010001010000040080002000004020000000000800000000100000000000088040000200008000000000000000000000008001004000200000000080000100090014000800040001000000010000000000000000018000010000000001091100200004110000002000000000000800000002000800000800041400000100000000000000400005080000080000090100000040002000002200000000400000020080040002000010000000000200000000000002000000000000000000000004200000040200000080020000000000000000000000000800c000001000000400006488400000008000000001000000200000000204000020001000010000800000002020000000084008008800000000100050006000020c000000000002800020004000000000000000000000000010000000000000000080000000020000800000001000000000800000000000004000000000000000200080000208011000020202400000011000000000000040008000000000010000208000050000180082000010000008003000000044004000001000000000000000000000000000100000004080c8000000801000200000000200040080040000000000000008000810000000000000000080010004008800002000000002000400104000000800000490000102002012100c00001100000200000010000000000080000001000000400000400000200000040010000800000000000100000400000000000000000000000800940000500000000000000000000000500001400000001060000000100004000000020000000004000000000000000080000000000000200002400000000000000000000000000040000000000004002000000200600000000000000000000000000000000080400000000000000000000800000000000000000000002010010010020000400001000060001000000000000000000020000080008000180200000220000001080004000100000000000000004000000000000044000050000000300000000000424002040000000000000020000000000080008000010000002000000000000000020000002000000018000000000000004001001040000200001100004000000000000000008000000000002021000000000004000000200000000002000001000800028000024200004004000000000400001404002020000000200000000820002000000010000000000000100000004200000088000000000000400000000000041000200000080200040000200000800000000000000000020000000000400000000800000100108000000000000000000000000080000000000000000004000000000000c0000020000000000000100000800000000c022008000080000000000002000000408000200800080000800000000000010000400010080000004000000000800000000110000000000008000000000000008000100100000040000002000000000000000000000000100200000000800040000008002401000000200000000000000000000100100000000000000000008000000000400000000000000008000040280080000000000000202000401000040000084000000000060000000000200000000000000080000000000040000000000000000820040000000000180000022010010110020000200100000102000000000004000000000400020000000000002000000010000000021000000000000000004010000000000000000000000000880000001000000000000004000000000001000088010000000080000080000008000000040000000000000000000000004000400000000021000004000000001000020000000040000080000001000002000000000800000018000002000000000000400010a0000008800800000000000800000000800404000000060002002000018000000000000040000040000008001000000200000004000000100b00000080000000001c0100000001020000020000002000000002000024000002000000021000000000004a8000000010000000000000000000000000004000100000100000000210000000002000000000010400200090000001040004400000001000000400000200000208000002081004000080000000000000000100000000200000000000000800001000000100000004040002002a008000000080000808000000000000000000000004000000000000000000800000004000000000000000000008000000000000000880400000000000000000000000000000000000000000000000050000000000000000000000000000000000110000000000002000020000000000000000020000000000108008000004000000000007000000000000004000000000004800000000000000000000000004000088000000000000001002000000000000004000000000001000000000000000200008000000400000200800000001000004600000000000000100040000000000000000100000000000800000000008000800000000100200000010020000240000000000000420010040c00001080000000000200000000040000004000000000220000000000400000000000040000840004000000000400004000000000000000200000000080000000000000002000000000008000000000004204080000a10000000004000000000200100300100000000040800080000400000000000002000000000000000000408000000000000000080600000000000000001048800000200040000400080000000000000000000080000002040000000030001000000040004080400000000000000000060000000000000020000000100000c0000080000800000022000000000000800000080000080200100600000000010080000000200000000008000110140000000002c000000000000040000084000100011000000030000000000000000000000000000004080020000000000000000000000000020000000020000001008000000000000000080000000000000000000000000000002044000000000000020000004800000000000000000004000000000002000000004000000000001004000008000000000000000000010000000000200002000000000000008110000000001000002000000804400000008000000000000000000001000080800000000001000000000000006000000000000c20000000000000000000040000000000000000000000010042400006000004800040000000004000000000000080000002000280000001a01000000000100080000000000000001000101200000010000000000008004200020001000000040800202200000014008010004000000000001800004000009000042000000000800000000000000000000000000000000008000000000004402000004c0000000010020100000000000020000000010000200000400000002000400100000000000000000000000100800000000000000020000800000000010100000020000000000400000000000008000000420000000000000800000000004000800000000080001000000180000000400000000000080000000000000000000000000000000c8000004002001000100000001000000000000000110000020004000000400008000080000000000020008100000000000100000200000000002200200000000000800000002000100000000000000000000000000000200000000000000000000200200800010000000000000000040000000006000000040004300000100000000000000080000000000030082000001000080000000000010000080000004000000000000000000020000000000000000000020000000200100008000000000000008000000080000080000002400000008140000004000000000000000008000200020000002000001000020500000000000000000800100000000120010000a08000000000800000000000080000000000000000400000800000000000100000008000000000000000000000000300000000080004000000000008001044200000000000000000000000000000000000100008000000024040080010004000400004000000c000100002000000000000008000000000020002000000000400000000000000080002002000000000000000010000040440000000040000010840000000410010000000100000000020480000002000000000010044000000000001060000000000810000000000000180000200048000000000800000000400000200000008008000081040020000000000c04000020400000400200000000904000000000400000000000200040000000000000000000022000000800020000000000000000000000000000c00000000000400002000080020009080208000000000000100000000090040000000000104800000000000010000000000000000080000004000008201000000000040000000000000000040000000000004800000200000000000030420000001000000000010000000080400040002000100202021000000400002080000080200000000000020010000000000c800010000000000000040000000100008000000402000000c00000000000000024002018008000000400000000000000000000800008002004000000000002000002000000010020000040840000000000000a00002000000040040008000008000809100000400400200410000020000800000000000000600000000000000000000004000000c00000000000000000000000000000000001000004100010000000200080000000008000000004040400000104002024000020001020000000080000000000000208280008000001008008004200000002000100000000000000000000000000800000000000000800000084000240000030000040000000080008000000000000000040000000000000000000000000000000010000504000800040400000100000000000000000000000004001002801400100400000000090000000100000000000010000000000000010000000001000000004000000400200000008000108030000200100000800020001000000000000080000000008408000440a0000220010000028000000000000000000080040040100000010002000000000000008000010001001000000020000000000000800000000004000000000010400800000000000000000800000000000000000008000000000000002000200000020020200000000000000000000800040101000000800000004040040000000001000000000000000000800001000000000008800c00040020200000000804080000000000010000000000000000804004000000000110000010000082400000800000080000000000000040400000100020000000000000000080000010200001000020002000100000001000000000000000040000000880200400000050000000000200000000000000000000000000000020000100000000000100420000520400080442000400000000000080000000001000000100000000000000000000012000002100000000004002002000010000002013000000004000000400000000400000000000000000000000010000000020000000000008012008000000042000000000000000020000004000001020000010000040000000004008000000000000000000000000200000000000000000804800000200000400800000000080000000000200010004000000100000c000000000000010800020000002000104020000000000000000000000000000000000000000000000000000000001400000000000000000001000000010480000000000000020000000000002000008800000800000004000000004000000000000000000802000000000000100000000020001000000000000000000000000040004000000000010000000002000200c0000000000000004000200001000400500800004002001000400000000800000000000080a10000000000000008020010010800000040000000000000000000000180000000000000600010010000080000000004010000000000400200100000000000000000000000000004020100000020000800000010200000000800900000200000100000000010000000000000200080000000000200000000000000000000400000000000020000100010040000001080000000000000000000000000000008080800000000000000000000000000008002000000001000000002000008200402000000000000000000008008000000000000040000000000000000001000000800000000a00001200000208000000020000000200080000000008000520000002000102000002004000000000000010000040000022000000000401400000000000040100000040004000000002000000000000000000000082000002000000000020000100000000000000a080000081620000000000000400000000000000800000400008100000000000004000004000000000000000000000000000000000000000080000000200000004000400008810000000000000000000000000004000000000000000000010000000000000004000020000000800000000000000000100008000806000000004014000000020000000900000004000000000020080000008a040004000000000800000000000000000000000040002000000000002080200000000200000000000000004000000804000000000000000000000020000000001000182000000000000000000020208000008200004000000000010000200010000040000000000000000000204600000420000000000208000840000001020000000000204008200000000090004800000000000000000000000000000000008008010020000000080000000000800000000401000000000280400802000000400000000000000000800202000004000200400010000000004002000800000000000000000000080080800000004000000000000080000000000000000001001000000000000000000000301000000400020001000200080000000000000440200000000d820040000002000000100000200000020000000000010000400000000000800120400008010000003120001001200000000000400002000000000000000000000000000000000000000000000000001000000020040020801004400000000020400000000000000000010000000000000000040080000000000000000000001000000000000000000000100000000000000000000000000000000000000010000440000010000000002000008000400000000900000000000000008004000200000000c2200004004001020000000000040000000000000002000004000020000220000031020000000000000000040010004000000000000000000400000000001000000016000000020000000000000002002000000001000201000000280000000000000404000000000400000000400420000084000000000000000020000000000000000024910004000000010000000010000040000040000000000004800810000000002000000000400009000000000001088002800000000000400200000008000000000418010000000000004402000400000000040007000000000000200200000000000000000000000000000000000100000800000200000002040000000000400000800000000000000000080000080000000000080000000840004040000040010002000000000001000002000400100000000000000002000040000800100014000220400000000000009000000040080000000000000000000808000000001000800000000804000000000000000000002400000000000040001020000000001000000820000000000284000410000040000400000100000802000001000000000000004020000008000000000000400000801001000000000080200000000040000000004080100002000210004000000002000100400000000800000000000000000000000000100001800000000400020100000080000000008000000000000000000102000000000000000000080000250000000200000400800040000010000400c000001000800020080800000000000000000000000000008000008000000000000000000000000000200000200001000040000200404100008060000000000000000001000000000000000010000000001000400001080100000000004002000000010000004000000008020800082000010000000000000000420400000000010000000000000001000004000000000104480000000000100000000008000000800001000401000000000000000040208044000000100000100402060000000002000000008000840000200000000100001000400080000040000000300001808440042022000000020000000800000000008800000000040000400004000000000408011000800000202100010000800099001010040800200000100080000002040001000000080000400000000200000020000048000020000000000000000000000000208000000000000050000000001000010000000000008400000000000000000008100000a080010001800800000000000000000000080000000008000000010000000000060000000000005000200000400000000002000080000000010000000000000010000000800110000004000212004004800000000800000000000000000002080000000020000800000000000000000000000008000800000000000000000000000000400000000000001000400000c00600220080041002000000000100008000801002000000000000840000001080000000000000000001300200000000100000000000002000000008000000000000008000009000102200a0000011244000080000008800000000002000001040008010400200000800010000008000000000020000002080000200000002008040002400000820001401000804000080000000000202000000080080100000000200000000010002000000000000000000800000a0000000000020000010000000000820040000000000018000002040000010002000000000000010800000040000000000001020000000220000000000080000000000000000210000000002200000000000000000000000000000000000000800200080000000000000001000081000002040400400001000000008820000002000000000000800020001000200000000000000000000000401004000050000000110000000000000040004040000020402000000200080024400000800000000140100400000000000000000000000008000000000000000000220c000000000000000000000008040000000000000100004000000001000000000000000000000000000000008002800084000000080008000000000000000000000000401400000000040000000101000080000000000200000000004000060000801000000000002010000800000401000002000010028000400000800088010012000000000000001004000030800000400010000000000000000000000000000400000000000000000000000800001004000000000000800000000800000000000000000840c000000400400000100000000000400000000000010100000000020080200100100000010000200000000001002000100100000000000000008000000200000001000000000000000041002400000200004000000000000800000000000010000004000100000204028000000004300002002000800000000000804000000000000000004000000000004010000000000000000002004000000000000002801000000000000040080000000000002000000000000000000000000000200000000000000080000100000100000000010000000004040000000000000008004000000000020400008000806000000000240020000000000000282100004020010800000000000000010000002010010000010020001000000000000000020008000000000080400000002100000010042100000001010000000000000040000000000000008000010000002000002200100000000004200000020002800000004000000000800000020101080000110000005000200000000a004000000000000000000800000004020201000000000000400000000400000000002000002000000000000000000000700000020204000000080020940400010400500000000008000000210000000000000000000000000000200000040000000a000000000001000000040000000400000000000000000000000000000000000000000000800080100020100008000000001000000000004000040000000000000000000000000000000000000002000802000300010080000000002400200400000000000000000000000000600808201000081000000021008210a00000000000001100000200000000001000000040000000000080000040000000000000000900000000010100a8000000000000000000000000000000002000101000000018200000000034000000000000020000000220020200000002200000000400000000081000000000020000000000080c90100000001000040c0000800400808000000080072008400400000000000000000080000000000002000000400021080000100020800000000000000000010020000000000000000000000040009001102000104004008800020900200020820000000010000000005003000000801000000000080000004001000000001000000000000000000000004008200000000000000004000800000000000000028000000004000800001200000001900008000004000020000001100004100000800040000000200100000004000000a440100c200000000000000000000006000120010a0000800000004000100020000840000004000200000000802000100000000000400000420800000000040000000000000000000000002000080000000000000000800000000000000000000180000000000000000040000002000000108000000004020000800000000000000000000000040000000000000000000200400000000002020000040000800000000000100010040010020010800000000000010000000000000004002000000600010080800001004000000000000400080200000000004000002000000200200000000000000000000000000008000001000400200000000000004190000000000000d4000000000008200000000000000500000000020000080000080000000000000000000080000000008000000000000008419000000000000000000040000000400000004800000000000000100008048000800000220000000000204010000008000010000020010000100000000000000020000000000000000000000000000000800080001010080400002020000000000000000000040000000800000000410004800000000000002000002000000000000800000100000000400000000100040000000000000000000040001000000200400000000200000000000400400000000000000000000000000800000000008000000200000000000000000000000000000204000400000000400000400190000400000000000000000001000000000002040000000000008020000a0000110080000000000001000000100000200000020000000201000080000000600000000000402100000000000000000002002003000008000040000100040800000008000000000000100000000000000064000000008000000040000800c000009000000010000020181010008000000040001000000000100400000000000048000000204000400000000000101800000000000000000000000000000000480000000000001000000000000000000008000000000200090080028001000002000000000000000000000000400000008200000048000000000000120000220000024000800000800000000000000000020000000000000000000002400000000000004000000000060400000000040002100000000000020001000001020000008401000000000000000000000000000000080004000220020000080045000000000000010000040000002000020000000000000000000000000000000000000800400000000000000100004000000000000000000000000220000000000040002000000000040000040000000080008000000000004000080000000020800020000000000020800000000040000208000000000010000028400000000000000000000000000000018004808100000000008010000000000000000000002000000001000008000000000000000000000000000000010040004000400814080020000004000020120080000000080000000000410000000000000000000000000000000080000000000000000020000000000000000000048080000000000000200000000008000220000000200000004080002800000001000000200000000000000020000000001000000100000800100000500000004000004001000040000000002000000000000120000a0000000800000040100100112000000000000000000000200800004020000040040000000000000004081000000000000001010000000000400000800000000000000000400004000000000000000000000801000000000210000000000004000004000000000000440000000000008042100008020010000003000000000000000000440000008002040102120000000000000080000000041010000000000000000000204000000000000000000000100800000000000400000800000000000000000800000000040000000000800000000000000000004400010000810000000040108030000000004000000000000000008000012200000002200000000000008100000000000080101000002000000000000000000040000000540004000000000000000104808004040000002000000000000400000000020000000100000000000000004000000000000008000000000080240000400002000090000000000000000020001000100000004004010000000400000000002000000001000000000401000000000000000000000000802020000000000000004010000000000040100800000000000000000004004000020000440000280284000010000000000000000000000000000010010000042000800000800008c000000001000020000040100000000000000400200840900000020800000040000100000000000000004000000000100000020000000020020000000000000100000040000000000000022480000000000400200000040000040000020000000000000000000000000000000020000000000000000000010000000000000000000000080800001000000000000000000100000000000002000020000040000001000000000000080200000000800008000004080008000000000000000000010000080108002800000000100010000000001000000000000000000018000000002002020000004004004200000000000080000010000000000000000000040800000000000000100000800000000608001000000080020000800000000010044000000000000000200000000000000022008000000020400000002000000000800400000001000400002000006000008000000080010800000000000000012000000002000000000000010200000000000000008000000400a000001000400000000000000000000004000000000040000000002000080100000008004000108001400010100000000000008800010000000040000006080000980002000000020000004000000000000000000000400000000010400200003012000000000204040000400000820048080000010000000000000000000400010000000402004000200001000000000000000004010080002000200204000000001100000000002000040000100000002000002001800000000000004000000008000800000000000004000000000000810044000000000000000c0000000002010000000000080000040080040430000000000000000000004000000840000000208002001000040000000000000100000000000030000000000000008004000000000000092040400400002010004000000000c40001008800000040060080000000100000000000001800000000004030000008000000000000000080000000010000010000000000000000404040405100000000000010010000000002800000000000000100400000000008000000000200000001001000008000010000401000000000000002000000000000000000001000000008000000000000140000002000000000000000000000000000000101000000000004000000000000000000000000001040000000000000010000000000002000100000040400000000020010000000000000020000200000000004000010000000000100000000000200800220040000080018000400000000800021001001000000000000040000001020000022001000080800020000010000000000000000000000000000000000000100000000000000000000000000000080200000000000000020000000882082000000440200000000000040000000000008000000000000040040000080000000000400000000000000000000001000008000010000000020000000000000000000008000000000004000020004000000020000010000840004002000040000000000000080002000000200000000000004000400000000000000000000000000020000000020000000000004000000240200000000000000000000000000000000020000010000004000000000001008000000000000000000000000800000000080000000000000002100000000090000008000020021000000000000000000240000000000000000000200000000040000000000200001008800c000000000000400000004000000000080000000000008000800000200000000080080000004040000001000000000000000000000000000050000000100000000000000148000040000018000000020010000000000000000000800000000a0000010001000000000000000000002000000000004820000000002000610000004000000000008000000001800000000000080000000040000100000001004000400000000002080000002010000000002008000000001000002080000000000000800000000000000000000000000080004000000000020410000000000000000000200000000044000000008000020000000000400000100000000000000000000000040000010110000810000000000010000000000020000000080900000220010000401000800000010000000000000000080008004000000002010020000000001040a00200000c0800010000400000000080000000000000200000020000000a420000000000000000000030001040000000000000000100008010008000400000000000010000000000000100000000020000020000000008000000000101000000002000001000009c000000000000001000000000144000000000000002000002800001000200000000020080008000020001000020040000000000200410000000001001000000000000200000000000040000040040000000000000000040808401000000000240200000000000200408200000000041002000000000000000000004000000400000040000000200000000000400000005000000000000000000102000000000000000000000000830200000000001000000000000000004800100000000000100000400030000000000000000004000000020000000000000000000290000800400000280000000008048100020000000000000000480010000000000004000000000000000000000000080000000000000000000000002000000008000008040000081008040012000800001000000000201001000000000100000040000000000000800200000000004001100008400c2000208020080218008000800040100010000200000020040000000010008000000000800000000100000000000000000001000000000000000010003040008000004000000000000000400000000000000000000010000000000000400000000800400000000000000400000200010000040000000400000000000000000000000000602000700001240100000000400000000000010000000000c0001000080008100000000800000080040000000200008000001000000000000000000000100000008000000000020010000000000000000000000000000400000000000000000000100000000000000000000008000000000200000000000000000000100000002002000000000800040008000000020000040000000000000410000010000000000000000000000000000000000000000000000000200010000000020800208000000100004000000000000000000000000002000000000010000020040000000000000000000800000000000040000020000000004000008040000004000000000000000000082000000000008000000000000000000000000000080021002000000000000400480880000000000000000000000000000003000000000000000020400002001001000008000010010000000080000000000800000000000000000008000002002000040000000000000000000000000090000004000000000200001000012000000000000000000000000000000000000000000000000000008010000000000000002000400000004008010004004000000000000000000000040400000000000000000800040800401000000000000008408020000040000202000001400000000000480000000010241010a0408000020000040020000000000000000000010400000000000100000002000002800002000000020000000080000000000000000000000000040000040000000200100000014000001280000000000000010000020000000090000010004000000000000000040000000000001000000004000000000008000000000000004000804000200010000000000000000000420802000000403800080000400000000000400000120000004008020040200000000080000000100000000000000000000000000100000000100000000000000000000020000091000000008004000000000002800008004000000000020000000000404000000000004000000000008004010000001000000000000000000000000200000080440000000000000000200000400000000000000048000010042004000000000002000100000080000002000001000000020002100000000080240400002110000000000000000000008900010200002006000200800402400200106000000000010080000000000000004028000100000000200080040100000810000000000902000300000080400000000400000000001400000400000080022000000000088000000801000000040400000010000200004000000000000000080040000100000000100000002000021000000002080000220000208000000000001000400204000002000000000000402200000000000800000000002000000100000440000000000000000000041040000000000000000000020880000800000200000000000000000060000000000014040000000044040000000000000300000000000220000000000010008000000000000000000000400400000000002000102008000000040000200000000200404000000000001000010000400020a010010001000000400000104002000000400080010000040000000000000042000000000000c0002000020000000000008000002000004000008008000020000001020000000002000080600000000011000000008400000000040000000000008000000000000800000000008000000000000000200000000100000000000000224004041000000400000000200040000000040200008000000400001000000000800040000000802000000200100400d000000000000218000000200108010080000000000000020000000000000000060000000001000000000000000000000000000001000000008002000000000001000000000000800000480000000080000400000001000000000000000100000200001004000000000400080000000088010000000020000000000000000800240000000000010020000800800410000148010000000000401044020000002008004008000000000020000000000011000000000000000000000e0108000000000008400000000000180400100008000000000000000000100400200200000000000000020001000000000100000200000010000000000000000000c02000200410000800080080240082000800008000400008000408000000400000000008000000002000000000000000000088000000b800000000000008000000040001000000010200080001000008004000200000000104000000200080000000000008184000080800000000000000100000000000000200000000021000000000000000400000020010001002000000000200000000000010000010000000440000000010008000000000050400804000008004000000000080020020000080100000000000000800400000080000010008000000000000000004000000000000000000400080000020041008000000000200002800000000000000000022000004010008004020000000080000000000000200001000000000000408002000000400000009008000000001000080020000804000000028082000000000000500000200020000000041100000000000410400800002000080000000000000001000000800102000000000000028202000100001060000000000004500102000000000000000000000000000000080400000000000000000000000000000000040000000010000000004020000000080020000000080000000000000000000000000000020401000000800000000020000000080000000082020000000020000100001820000020018200000000000000000000000000000000000000000400000000000020040001000000000004000000000000000000000208000000010000000000000000000000000040020022100000000008010000000000000000000000000000000000000010000000080010000000080000000000000000000001000000000280402000200010000000000000080000000000000840c800000080080000080000000000000000880000010000000000000000082040000000010000000000020800000000000000000010400080000000000000000000441000000004000000000000000000000000400000100040a00100000000000004400400000000000000002000100000008000400000081202000000200000000000000000000000900000010000000200100080000000040000500400200000000000000000000000010004190000080000000400000000000080000200000800020000000000000000110000001001000080000000000001000010000000000280000000000008000040080100000200020802000000000000008000200000000400200000000010400000010000040000000100010000000001040000100000800000000000004000000000000001000000000800006000000000000000000000000008000000000000000000000240000000000000820001000004000000000000000000000000020020000001000102000081000000000000001000000000000000000000000000100000000000000040000000000000000000000000000000000010000420084004008000000000000000000000c000000002210000000000002800000000010000000200000000000000000000000108400080000020010010000010400100000001000202000100000000200000000402000000000200000000020000000000000000000000001000000000000000000000000000000000001000000000000008000000000000000000020010000000000000000000000408000000000000000010000000000000000200000000000000002000004000140000000300000000000008820000000002000080000000000180040004000800040040000000000002000000080000000000080000000000020c00100000020000000010020000004100000000404010000800000000000000000100000000802000000020004000000000000010000020002000020000000000000001080000000000400000000000002004080000400100000200020000081000000000080000800001004000400010002001000000000000020100000200000000040000000004000000200000000000200300000200000000000001000000004000000000000100004014000000420010001800088000000000000000000000000022802000200000000000000004200000200028000008400810002200000008004000000010800000000000000100000004000000100000000000000401000000080000000000004000004000000800000020000000800002001002000010008000020010000004002040000000000000200001000080040001000000000100000040000000000020000800a1100000001000000000000002600801000080000000100000000000018100000000000042000000000008000010000000000000000000000200200000000000000000004801000000000000060100000008022022010000100200000000800020000008000020000008014040000000000000000000000008000002001800000000010000400000000040020000010108808000102000800000000000000000000000000000000010001010000000000080080020014820000002000000004080000000000000800000000000003000000010000400020000080000a00002000000000001028002200000000000000000000004000000028820000080000100001000000000000000000400000000000024400000000020000000500000040000880040890000400028000000042400000001110008200041000041000000000008c00003000000400000000800000200000000000100000204000000000000000000000000008004000000000082000000002204000060000000004080000040000000000000000080000000000000800000004004002000000000000000002000000000000000100000000400000000040000000008000000000000401000000090001080000001002008202000000000840000100400000000200000000000080004000000000010008000020020000000008800000000000040010000208000001800120000800004020080100410408000204000040100000004008000201220100000000000000200000000000000000000020000000080010000000000e20080004000242000102000000020001000040000001200000400000000000000000000400000010200008000000040000000000000000000000000000100400000000000100004000100000420098000000080402000000000020200010000000000200080080020000000080104048010040000000000040800000008000201000000003000800040000000000000100001000000020000048000000001000000000100000000040010000000000000410000001020002000000048000009028000000000000000080000000000000040000000000010000000000004000040000008010000000040002000000000000000010000002004000000100000200400a2000a000080200100000002000004040000000000000002000000000000008400000000400000042040010000004000000000000000000042000000001000000200080000008000c0000040100014020002000000000010200000000100000000008020000000800200000000000000000080000200000000000000000000000010000400000000000001400000004000204000000000040103000100040000000001000000100000000420000000000004000000004000008000000080000000080000000020201020000100001000000200000000000000000000020002000000200082000000000000000000620000000000000000200000000001000000000000000020000000000000000080000080200000000200000000000200000000000001041000000000204000410000000400000000000000000000000000200000200208000001000000000000000000000000000000000000000220000200000000000400000000000000000040000000880000000018100000000080000080000000008000000020010000000000000000000001000000040004000000801100000140000028000000080001020000000000024000020000000000000000004000000010209020000802900102000000800040004020002000000402040800080440000000000008040000020000000000000210000100001020080004000005080000004000c10000100000008000000000001000000000000010000810000008040002000000000000400000000020000001018000010000000020040000000400000000000000000400080200000400208004000001010080000002220004000002008084002000000000000000100000000000000001100000000000000000040022020000000000200200004000010000080010000004000204000000000000000008010204008000000000000000000000000010000000048000000012000000000000000000000000000000000000000002020000000000100090000000850080000008000000000000000000000000000010010000040040800000000000000010000020008040004004002000800000000000002200004000400860000002000000808000008001000000000000404000080000002800000000000200000400000000000081000100000000200000020080000419000002000000002010000000800000020000000044001000000000000200000000000000008008000000000028000000000004000000000880000044000004000000001000010000004008000408240110000000020002100000000480020000000000200000000000000000080000000000200200040000002040800000800000010411000001000002000000004800000001000080000020000000000010000000040000000000040000000400010000102000200c000020001000000100000000000000000080010001008001004000000000000840000200080000004000002000420002300020000000000000000000000080824000000018000001000000000400004080000000000c01000000440001000080000800400000000020000000000000002020000000010000000c020000100200020000000000204000000000000050410008400000000000000400040000020010000000000000000000000000000800108000008008000000000000101002000000400000000000000000000080000004200000000000020000080200000300000000020000000020040200020100020000000010000000020000000000000002080000000800000000000002000100000020010000000000000000000000400000000000000000010000000000800000000000000800080000000010000000010000008044000000000000000200088000000041000000000010108200000000060000000000000000000230000081000100804040211020000000000000810000010000000400000000000020008000020200020000000080000010000030000000000000000008000000c0000000008008000000000000000000200010000008820800000000002000a0010000000000000000402000200000040100100000000000002000000000000000000000001000000021800000000000000000000021000000180000004002000000004900010000000004000040000020002008000000000000000000001000010050000000000080000001000000008000000000441020004000000000800000003000040000000000000000000004002000000408c000000001000020000000001000000010010000000000000000000000020000400010000000000000000000000000001004000000000000000000800000c0000800000000000001000000000010000000000000100006200000000804000000000000000002000000000000000000400008200000000201000100000000000000009400000000010104000000011000800000000000502000000000400005000020000000000001000000000000000000100000010000000000000400011000000000000040000000000038000000810000000000000020000000000000040000002008c0000030280008080000080209000002000004081440200010000000000000000110000000000000400000000008080000210000000080000000002000000040008000000400000008210000000000000100000000000100001000004000000001000000101000040000000018000000000880000000000000040040000800004000004006000000000000700010040000008000000420001040000080000000010420000000000000000000000000020000040100000000200000000000000000000000000000100000000010000000002000000200800000000000004000000000804000400021000400000000000000000000000000000200000008000004000000000204000000000000002000000000100000000008000000020040000000008000000080000100000010008001008000801004000000000001000000022000000040000000201000100002000000000000200000000000000000000100000000000100c00080000000402001200400080400250000000000004000000000001080000000004000000000400030000000000000000000080000002000000100004000000800400400000000200c0040000004000000000000000000080400002008000400030000000000000000000080000000010000000100000000000080042000000000000000000000000000000008000001010000020000020080044008810001000880004000000002000000000000000001000401000020000001080002000000008000000010000001000000004000000800000000080002080200420000400000082000000000000000000001801000000000000000000000000c000000004200000000002042000000000002000001100000200000000000000800000000000000001040000000000004040200000000800020080000100040000000000080000404000002200028008120040402080004020020010000000000000040000001000400000080000080000000000011000001000000000010000000000800004052440012000000000100420000400020000020000000000000012408000004030000000000000000000400000001000400000000004000020000000080010000000000000800400800000000000004000000000000001000000000000000000000000000000000800001280800000000000000000000840100002000010844000002000c0000000000000100000040000420000000000040000240000000000000000200000280008010020040020002000000100000000000000000200100000000000040000a0000010040200010000080000200020000000480000000000000004000008000000000001100000000000000000000020800000000000000200000200008008000000000000000000080000800008000001000090023000000000000000101000080000000000080200000000000000008000000000000000002000020000000001202800002000000000000000000400000100004004000000000404200040000000000000000000030000000200000000000000000000800000000001001000004000000000000000000004000000000140000104400000000000000000000000100000400220000000200000200000004000000020000000040800002001000000010010000000040002000000000000000000000088000000020040000001040000400080000080000000000000000000800000000000000010000100000200000000010000800000000000100008000000000010800000000000000000000001000400000000008001000210400000008000000000000008000000000000000800000100004000000000000000000000001000000000240000100000000004000010004000100000100000000002000000000000000000000002000000000000020880400000008000000000200000000000200000000800000000080000000400210801000000000000000000000008020000000400000800048004000000800000002000000100100000400000040000000006802000000402002000600040000010000028000000000000000203000400000000000001000000008000200000000001000000000000200000000020000000000000000800002000000000004010000200000000000000000080401000000000842040001000004400020800000204202000008008000000000000000100000400440000080000000000000000000000000002000000000001000000010410a00000000008000000000000000080004000000000000480000000000000180000020020000000000800002000800000100000040000000002000100400200180020000100600000000040021010000000000200400000000000000000000000010200004000800000000000020000004000004001040000000100080400040006001080000000008008400202a030404000001102000080000000030000000000400000000400000000000000000000004008000000004010200000000400000000a000000000000008010000000001004000000080800000040110010020002000000001000000000000000000020180008020010000000000000800000100020000000000000000000004000004019000000000010140000000002008000000000400a000000000000100800000000000000000000000008000000000400c020001000000000000020000000000000001000000000000040a0000002000080000000000200000000005000400000000010000000000000000180200000042048020000000000a000100001000080400000000000200010000010040002040000000000080010000000040000000000000000200000020000000004000000000000008080000001000000000000000000000040000000000000000000001104200000001000010000000000002000200000800480000000000000000100000002000000400000000100080400000000000000200000000010000000000000000008010000000028004000000200000000000000000000000040000000000000000000000042000000000000000000000000006000000000000000804000000010020400000000000180044000100014000000200000084082000004000200000000000000000004000000000000000000000020000000000000010000000082000000000000000200001000000000000000000000000000000000080000000028000008040000000400100010000000000000000000000000002000000000400000000010000000005000000004000000800000000101000400000400010008000800000000000000000000000000000000000010000000000000000000000000004000000000000001000000080000300000000030000000000000000010000002000002000200180000030000000001000000000049000000000040000000000000000100000000000000000020000010000000000000000000000200008000000000000000000c00100000000000100000010001000002000080000004002000100000041000000000000000000200000000040000000080000000010000000c400020008000800000c00001000000000000000000000000000a008000000000002000002000140000000000120010004280001000000000000000080000002000000000010000000000000080000000000101010000000000000000000000000000002100000800000000082020000002000000000100000000000000000000100400000000000001002000100040004000000000000802002000000000000200000000000000000000000000000040000080000000008040000000024000000000008000000000020080000000000000005040220400100000000080000000002010000100000000000000001000002000000100000000000020000080000200401000000000101000000820010000000400000000002040000000000000000000000800000000000000010000000400000000000000080000000100000000008004500000042000000004002000000000802000000000080004002000a00200000000000040000010400000000000000000400000000000000000010405000000000001000000002202000004000000000000000000000008000000040800440048000000000004800000000000000020020020000000000000000500004900000000000800000000000000002000014000080000001000000008000000000000800000000090000000000000000000000000000800000100000000004000004048000000400000002006000000400000000000088000000000000000810000080080000000010000204810004100040000000100000000080000040004000000000040000000040100000020000000000000000000000000004801000000120800000000000010010000000000000240004004000408000000000000000000002000000000020000080000101010020000000000000000000100000000040000010000000000001100000000000020000220100000000040000000000808000200020000820802000008004000000000000000000010000000000002102c000000000004006000000000c00200020100009000000000000000000000000000100000000000010000000000008000000000000000000000000000000000840000020002080000000000000000000000000000000000000000000400020000010000040a008000024001000000000000000000c0000000000000000200000000000080000000018000000800000440050040004000020101100000000020040008000100000000018000000000000000000000000804000100000000200000000000020004000000000000010800000000002000000000001000040400002000002000000400000000000000000000000000000004020000000000000000000000800004000004000800000000000040000000000000010000200100040000000400000040200000000800044000000000400200000000000020000000800000000100000000000008000000000000002008000000008000000020000000200000000000400022000020000180008800088000000000008000200000004008000000000000000208000000000000000000040000060000000040000002000000000200000000000000910008000400028000000000002000000080020000000000020000002000000000000800000000010000000000000000410000000000c000000000000000400000000000008208000000000000080200000000000000000000000000000200000000000180c000800000002000000000008004000000010100800100000000000000000008000000800000008800000000000000020000000000000000000000000000001002200200810000000040008000000010101040000000100000000000800000000000002080100000000c1000001008000000100002000000804008000000200000000000000002000008200800008800000000000000000000000800400000080000004010000000008008000004000200000020000000000010002400200000200011004040000018020004400800000200200400000008040000000000000107000000880000002080000080000008200004000021000911000000181500000040010004000004100004c0800002000200000010008800000000000000100000210000000000000008000000100000400046000400000100010480000040002100000000000010000000000000000000000100000000000000000001000000010020000000000000200000000000020000282000000000000000020010000000008100000000001002000000000000000000000000000000002000010000000900400000010040000000000000000000000100000200000800000020000000110000000000000400000000000000000000000200000000000400000001000000000060000002004020000002005000000000006000000000000000002000000800400000200810000020000000040000000000000800001000200000c00000000800021000000000108201280000080800000000000000000104400000000080000000000010000000000000004000002000000000000000000000000020000000022000004000000000620080000000000000000000000000000000000000000004000000000000000102001000100000000080000000000080000000000000000000020000000000002010080000000081008200000000000000000000001400080804000000000008000100000008020002021000100001000080020000000000000000000080040000000000800000001000000000000000008000800000102000000000020000000000000010000000400000000000000020088000000000040000000404000000000000000028000004000000004002001000004000000000000000000000000000000000000228000010480000000200800000400000001000000008000100000000000000800000000000000100000400000020000000001000000000001100002100000010000000022040000000000000000000880000020008060000200000000000000000000000001000000000000000000000000000080000000000000000004000000000800001000200020000000010000020000000008000200000000100000040004010008000014000000500500000002402000010002000000008020040000000000080000000000090000810010000008000000000800000000200000040000000000000020000000400000000000000040041000002000800000080004000040000010000004000009000000000000100200000000800000400000000000000002000100000220000000400080004004000408a0000080000104000001000028000000000000000100010000002000000000000000000000020000200110004000000808000000000000000000420100000008040000000000400000000080000040000400000020000802000000000100100000000000000000000000000000040400008000000000000088108000000000000000002000100000000000002000000000001000000000000000440000000081040000000000000000000200000400c00000010000002020000008020400000000000000000000000040000000000000200800000000000000004000000000200200002000080000800001000401040060840008000800000100000000000042000000000000000000000a200000000004000000000840000200800000000000000000000000000100030400000000020000000000000001004008000400000000104000004202010020000000000100000000000000088040020000800000c00408000040000000080000000000010800200000000490000000000200040020020000808000000400100010000000008000000002000000000000000080000000000000000000800000004000400200200080000000000000000800000000000004400000000044000010000000000008000000000000202400000080004010010000210000008002100014400260040400000006000008000a0000000080000000000000000000000000002000000008800008000000000089000000000400000440000000000100000000000204c0000000808060882000000000008000000000000000000000000000000000000c000000000000000000000000000080080000000000000000000000002000000000000108010000000011800004000000000000020000000000000000200000000400000800000000000000000000002000000000002304000080080000000000000000000000000000000000000004000000010210040800002000002100000000000020000042000000000100000000000000040000200000000000000800800000000400000902000000000000000000081000000000800000000080400200000000090000000200400200000800c01040040000000010140020050000000104000440000020000009000100000a400000000000000000000000000000100200000200000040000000000000100080200000000000000000000a012000000000008000000000000000008000010000040000010802000000008000000022100800000000000000000000410000000000000000000052000440000008000000100000000000000800000000000800000000000000000000000000020000000200003008080000000000000001000000000000024000000000040200000000000800400004000000000000800000000002000000000000108004000001025400800000000080000008000008004004000000000408000100000000000000002000000000000800000000000000000000000080020000000010400000000880040080000000000000020002000020000000000000000010880004000004000000000000010000080400000000000002226000040006000000000002000000000000000000000000000000c0104000000000000c010040020000800004000000000000000100000000000000804000000000000000000000000200800800800040000000200400010000000000800000000000000080000001400000000140000000020000000000000004008000000000000000000000000040000000000000000000040100002420040000000008000000000000000000000000000000018200000200800000040000000000000001000000000040000000000000000000000080800000000000000000000000000004008000000040002000005000000000000000800000200000100000000000000000000000000100001000000010000100000080004200400000880000008040080000040000000400002000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000c0010000200000002800000000000005000008200000020000100000000200000200000000000000000000002000000000000000080000000000000020000041024000000000000000080000400000000000000000000000800a0000000000040000000000004400000000000000000001010000000010000000400080000000008020010000000002000000100000000000000002000000000000000000020000002000000020000000000001000000004002000000010000000001000000000000000000200000002000000000000000000000800100000000400000040001000081004000000000000001000000000000010000000000000000000801000000000480000000000000000002001000002000000000000000400000000000000000001000000000040080140000010003020020000100000000000000000000000010000200000800400000000000900000000002000800200000000800000400000000c00201000000000000a0000100000210022040010001000010000000000000084000000000010088060000000000000000200000000050000100008000000004008000410000002400000000000401020000000008000000000000000000020000000000001000000000000000080004000000000010004000001000002000000000800040000000000200001002000000000080000000000120020020008000000000000080000000001000000080000004010000000000800000100009000c0012000200000000010400002000101000000012008000400000000004000000000000000200010000004001000000001000000000000004002004000000800000080000200000000000000000000010002200000000000084000000002000000100000000800000400000400000080004000000000400000000000000100000020008000000000000000000000000000201200000000000000cc200000000850020000000000004002000000000000000004000000100000000000000000000000000000000082040184000000000010000004000000000000000000000000000000000000004000002000000800000000008000000009408000004010a00000000000000010000000000000000000090800000000c0000000000000000000000000000800020000000000000000000000000000000000000100000200000001000000000000200000000000000048000000000000020010000000000000000000000208000000000804000000800000000040000000000000900010000000000000000280300810088000000010000020100000000008410000000000020000000000000000200000002000000000000440020000000000002000000010020040800004000000000040000000000000000002060010100000006002000042000000000000000000000004000008000000000000001108000000000000000000800000000000000000000000000040000080104000000000000030040000000002000000000020000302000000000000000020000000000000010000100000000000000020000400200081048000000000000000000000008840000000080000008000000000001000000000000000010000000200000008000400000000000000000010100001000001000021000004000000000000000400080000401000000800420000800000000000000000000800011000000002204100000000008002000000000000000000000000000808000000000000020001000800004000208000000000000000000004202000008002000000040000200000100000400000800001004400000200000000000000800001100000000000010000000006000040200001000000005812000100000100800020800000000020000000020000a000000001800000000000100000000080000080000080000000400800000000000000000000000000000000801001000004020000100000000000004000000000000000000000000000104018020090000880000000041100000000000000040004210000002002500000050800008008100000001000000008000080080000200000820000000000100000000000000000004000800000010004020000000000020000000204000000020000000000000000000004000000200400000042000000000000000000801200000200000401000100000008080001860800000001000080000000024010042400004200001000008000000220000000040004002000000000810008040002010004008018200000000001002800000000000004000080000000000020000000000000200600000100088000080000008040000000200200000020000100210100200808000000c00d000040000801000000004000000040000000010000008200800000000006101000000800020000000000000000004000000001000000000000004000000400400000000000001000000000000200002000040c00000000840040000000080000000000000000100000000100000000402000020800001000000000008200000420004080080000000000000800000001000000000100000000000800400000000a00001000000000000000100000000010000100000000080304300004000000000000020000000004000000001000000800000000080000000000000200400010200040410000040000008000808000000000000400000200000000100012000000000000000000000000000000000100000000000000000000000020080010004000000000000000002000004000002000010020102000000400000020200000400000080000000000010000000020001002500008000000000000004000000000000000000000000050000080000000000000020000000000800000000000004008004004040002012000001004180000000000000200002000000800006008020400000010050000000012000000000400008020080400400000800000001000000008010200000000000000000040000000200001020000200a0008000040010048102000220000000000000010000000000080000000201000000000000000020000002010000000000000000004080000000000000404000000400406000180a8000100020020040000000000000000000000000000002000800000000200000000002000000100000000000001000004010000000000000000000000000030000000000001000000100400000200000000000000100000000000000200000000000080000000400000000800000000000000100000000000800400044200040000000000000100000000040020000000800002000000000020008010000000000000000000420000000000000000800000000320000440000000200800400001020080040000000000000082000000000000000300000000000000008000200226000000100000000001080002006000040000000000000002000010000008000000408000000000000000000000000100080001100000200000800000040000000000000010020022000800000000010100002200001120000000000000000000040000010400000220000048000000000008010080000004020040000000000004000010000020000a4000000000900000004000000000000000008000200000000000008800000000000100000104001000000000000800800000100000100000000000000000000000000000140000000050004000000020000000000108400002010800000000001000010020000100000400802000000008000000000000000000100020000080000000100000000000000010100000000800000000402000000000100000000000002000020000004001004000000000000000000022000001400000000800080000000008000000000000000004202201000000000040140000000000000000404c0100010000000020010000004000000200000000000000002000000000000024020040000000000013000000000000000040000000008108800000842000000020000008000000000001000040300000400000028000046020000000088000000880000010000004000400000800000004100000000000010000000000002100200000000000000000000000000000010000000000000000000000010000080000050000008000000000010800000000060100000008000000000801001204400000002004800000000012010001100400008000000000010000800000020409002001000000024402000800000860000012000020000000440800800000000208000000000040000420000008000000000020020000000040200000000000000800000000120800000000000000000100000001120000000020000080200000000010000000000000000000004004000000000000000802002000000000048000000040000000000000800002000000000000200080000000000002000000000000000c00000080100000010002008000800000000000000080208002080000400001000000000000800000100400880000004010010000000000804000000000000000008000400000000000000000800000000000100004000000000000504000000000080000020000400000000001000000000000000000000000000000000000000000000000000200000000000000040000000080000008000000000000000000000000000000400000800000000000000000000100c40008002002000000000000100001000000008000000010100800000000400000001000400080000085000000002000a00000000080140000000200200401020000862000000000900400020001000000000000000400000000000004000000002000000000200104002000020000000050002000800000000000000000200001000000000200000000000020400800002000000020010000100004004404014000000000000000000000080008000000060000010800000800041000000020000000000000080000000000884000000000028000000000000000008002000100000000001400000000040200000004000000800041010000409040002000040004400200000001000000c02040000080100100100000140020000000000000000000100000008002000000000000001000000000000000000000000000801001042000000000000000000000000000000000000008000000000000000000000000000000000000000000000000200000000000000000000000000010000000000000000000400001010000000000001000000004480000020000004000004800400801001000002000300000000000000000000000000010000000000000021000000100000000802000000100a0004000000000000002000004000000000010000004000000020000200000000000000000000000200000000000000880000100001000000000080080000000000000008000100000040000010000200000000800000000000000010200020000000000000000000008400000100001000000008000010001100200000000000300011000000000000020000408000000020000000080000100880000044800040000000000000000000000000000008000000000000020080000800000000000010080000100000000000000000000000082004000082000000100000000001010000000200000108000000000000000000000000080100000000000048000020000400000000000000000008000000000040040000000000004400010400020004000050000000020018000002000000004000810000008400000000000000000001000000000000010020000000000800088000000000000000000020000000000200000000000000401040000000100001000000000000000000000082000080000000000000000000008020000000000000008000800000400000000000000400000400000000014000000000000084100000200000000000000200000020000000000000000000000004000000000000000000000000004000000000000000000000804400000100000000000000000000000000000080000000800000009c000000000000810000000000003000000020000000000000000000000000000881000000000800040000001000601180040000000000400000088040004000088020000a00000000001100000000000001000020000000000800000000000000000002008000008010000200003004010104000400004100000000806000000000020081000200000000000010000000002000100000280000010000008000000420100000400014000400000000000080000000000000200000800000340008030000000800000200020000000000000100000004000001000000800040400200000000000000080440a0001000500000008000080000804000000200000000000040080200000000008000000000804000000080020000200020000000000000408000080000000000000000000000000040000010804000000000000000000002000400000080000000000000000004000500000100850000010000000000000000008100000000000004000000002000900802000000040000000040000100000000008000000001000001000020100208004100000000000800001000000000010000000000000000000010000040000000000000000000c0000000080000201101000040040082000000020000200000000000100000000000000800001020600000004000000000210000040000000028100001020000000000000010000002000000000000028000804080401110000081000000000000000000800000000000000000018000020090000000000000000000000000880001000000000000208402001000088080000000000020000040000004000008040400400030001000000000000040000000000000001000008000000020010200000000880200810000010001180000020004000000000000000400000001000000000000020000000080000001000480000000000000000000000000000200000010082000010000064000012000048000002001000000000000200400000000000000000000040000000000000000010002000040010000200000200000000800044010000110000000000000000100000000000000040000000000000000a000000000400000000010000100008000010000000010400000000000401000000000110000000000000000000000000801000000200800000000080000000002020004100200800100080000000000000000402200000000000000000010000040800000080104000000400a002400000200400000004180008000000000000000001000000000100040000000000000002000000000100000000000000000000000000000020000013400000080000010000010000000000000004001000200000200000000200400000000000800000000000d0020000000004000000000000400000000000004008000000005002840000200004002100000000000020002000200200000000800402000000000000018000000000001100100000000000000810001000000004000000000000000000000000000000002003000004000000000004000000010000000000000001002002000000000000000000000000000021000800000000200400000000000080000000010000020100000000400000000010000000000000000002000000180000000000000000002000004040000440000000880000004100000000000000040002000080000010000000440000008002000000000200000000280100000000010000020001010000100060100802000000000000001000000000000000000000000000020000081000000004100000000000100800000040000000000001000010000400000000040000000000008000020002000000010000008080740000002000000000000008841008000000000000000020000002044000000000000100000000008020000000000000000000040000000000000100000000000000000000000000000000000040400000001000018030000000400000000000000000020040010020020200000010400000900001000000000004000000000000080801000000000000000000000000000000000100000000000002000100000020400000000000000002800000008001000000040000000000000012009001001000000000000000000004000000001000100000000000000001000000000000000020000000880300000000000000000000000000202000000000000001080000000000100004000040c004000000400000801200000000000040000000800000008000801000004002040000008000000400008800000000000000000000000100000000000008000004000000020000000000000010010010000000000000000000c0010000008000000008000000000000000000004010000810000000000000200000200000000000004000088000000000800000100000200002000000000040c00000000000000400000000000000000000000000000000000000800200008000008000400400800000000000000000000200000400000000000000000000000000040000000000000000000000000000000000000100000000000000000004010004000800000000000000000000000040000000008002000004002020000000000000000000800000000800000000000000000000020000002080000000000000000000000000020000000000014000000000000000100000020000000000000000000000000008000040800000800000200010120400000000000000000000000000020200000000000000800000000000000000002000000404040040800001004088040000200000060000000000000000c00000200800000004040000010000400000000000004000000000000008080000800080004000000400000c000008000000000400000800002010020001000c024000000800004000000008410000000000000010008409000000000000000000001000020000000000000080400080000000000c000040800000020048004000004000009000000010000000040000000000004000004000000000000001000000000000000008000000010000000200000020000000000800000040000000000009000000000000200020000000000000080000200000000000000000000000000040000010000001000000000080000000000080000000000000002000080000000000011000400020000202000000000000000040000100000000000000008000000000000000020004020000000000000000000040080000000000000000400000000000000000000000000000000000000004040040000000800800000000020000100000000000080000000008000000000000002000100000000000000001000000000000000000004000000000000010011000400002200000040000000000010020013000000408001000000000000220000000000001000100024000041000000000000000000000000000000002000300000020000040880000000000281000000004000020000000008000000000000000000000000000000800c40100000108000000080004000000000100400008000000000004002400000000000001404008000000200000000000000000000c00000000000000000000000000000000100004020000200400000000000010000000000000002000200800000000000000000000000000000000102000000080000000000000000000800000000021000180400008000000040001000011004000000000000000000020000000000100000100000000000800000000020000000004000044000000000000a0000004000000000000000100000040000000000000000012008004024100000800000040000000000000000000000000000000000000000000010040000000000000040000004000000000004000000000000008000000000000000a00000000000000a0000000000000000800100200008000000800020000000000001000000800000000000000001000000100000000000000000010004000100000000000000000100008800200000024202000000100000600000800004000808000000000000000400000080020000008000000000410000002000400208200060000000000002000010000000820000040001000000008000000410000000004010000800000000000000081080008004000000000000000000000000000000000004000000100000000001000400000200008000010000000001000000180000000100000000010000020000010000000000240000000140000010020020020000008000000000000800800000060100000000022000400800800000080040000000020020000001000000000100200000002000000000000000000c000200000000000805001000000000200000000000000086010000008000040000000002008000000000002000040004000000000000000000000000000000008010000000000000040000000000000000000000000000000000200000000000040000000000000000002000084100000020200000000000002000100020000009000000000014000000020000000000000100100000020000000000020000000001200a0000000000011000000004200000010000006400008000004000000002000000000000000000040000000000840000080000080000420080080800000210000200200000002000000000000008008020200000000400000008000000000000000000000020000000000124010000010004000000000000020080000000004000000000001800000000000000000000004000080000500080100230000000000000000000000000000400000000000000000000010000000000000000004000000000400000000000080100800000000000000000004000000000000000040000000080000010000000000100000080200020001000008800040000080000400000024000000008002000000000000000000200040000000000404010020000200000000080000000000000000000004000200000000002000000000000008000000000001000000000000000200000000000000002400000000000000200000000000000000000000002004000000000400000000000000400000000048000000000000000000008008000440100000000000000000104000000000000c2008000000000000000000100000000000000001012000000200000800000000000400000000000000000000000000000100000000000000010000000100000000800020000000000000000000401001000000000804000003000a00000800002800008000000040400000001280000001000000000000022000001000004000004008010010000000000000400000000080000000000002000000800000410440100000000000000000000000022000000000200010000040000000000080000880000000000000000004040000000000000002000040000000000000100400000000000020088001200401000c008000020000000000000000020000000400000000008000000222000040000022000000000000000040000004080000000000010000010000002002000000000000000000000080200000000000000000000400000200000200400000800000100000000000000400044000100080000000000a0001000000000010020200080002002000000000000000000000000000000002044800000004400000000006000000000000000200000200004000001040000000002204101000000000800100000000180100400400060020080002004001004400201001080300000000000004118000000000000000000000100000000000000000000000008000000094000000000000010000000002002004000004000000000010001080010000000010000000000000101008004000010000200000008000001000008020000000020004800000400000240800002020001420000200002400001002000010002000004000040864008080008000080020008002410800000000000000000000060000002000002000000008000000000001000000004000480000000200000c0200000008800000000004000c0004000900000000000000000000102000000000000008000200002001000000400000000000001000000000000200000800000800000210000000004000000000008000000000100001000000000000010080000004200010000000200000044000000000000000400000001020010000000000040000000000000000000000000000000000000040002020000000200020000000000000080004000000010000030000000000000010c0000000004000000400000a000010008000004020000018000400000000000000000100000008000000000000000020000000002200000200001000100000000008000000000000000000000000220000010080040100004000a0000000000008000008001001000000000000000000000000000002002000000000000000000400c10000008000000000000000000000000000800008000018080002102008000000000a00840000200000100000044000000000000040000000800400100000000000121018200800000000800000100000020000000000000000000004000000000800000020040004800000000000010000000240000000010000000000000000800001000000000000000000000004200108000020400020000000000600400000010001000001080000200000000200000040000000000000020000001001002080000000000020000108000001800000000000020000000810001020200000000000000800004000000000000010000000080002008001000000001020000000000004000010000000000040000400400000000010000000000004000002008000000000004100000040000020000000000280000000000000210000000000000008000000220000002000020010000000000000000000000a00000000104000000000000010000000000002000000420000001000000080800400020000000004200000400000060000000000018000000c02000100000000020100088000401000040000080008400400000000000400022000000000000002000000000000000020000000000000008000001000002800800200002004000000080000000000200000000000108000022000000000000002000000000010000000000004000000000040000000000000000000000000000200000040000000000000000000040000200100000000000001000001040000000400000200008040002000020000400401000000000020000000000001000020000000040000000000000100409020000020000000100220400040420000200000010000000000000400000000020000020000000000000000000000200000000000400000000000000004000000020000200000000000000080001000000000240080100002000000000020000000001000000804002020001000000000000000080000001008020000080000000000080041000080000000000000000000000002000000000000000000002000000000000000000000000000000000000028000000000000000000000000820021000000000010400000020000000000000000000000020000010004004000000004000000000040002000000000000000000002040000400000800000080000001000000000000000000000040840001000020008000400000000020001000000010000a080080000800000000080000000000010000000000006100000002000040068000000002b401000000000200200000000001000000000000000000028000000000000000100000020000002020000002000010000020000800080000020000000000400400020000000000100090064000000008004010004000000000000020200000000000010802460202800100000000020000000001000000000000000400000000000c000010000010000080200000400000000000001004000000004020040000000080000000000000000c002020000000000200210000900000100810000008000000000000000000000000000000000000000000000080800000000000e0000002000004800000000000000000000010240020000000004180000000000000201002000000000000c00800050200000040000000000000000000000000000000000040000400000000000000000002400000140000000000084200000040000000000000000000000000000040000000120000000000008000000800000000000020000000000000000000400000000000000040020100002400000004000400200000000000100000000000400000000000000000800000000000040020000004000000000884000000000200080008000400000000000001000000000000200000004000000002000002000800888001100000080400000000000004000000000000000000020400020800004001000002000000000000040008000010000000020000000000000000000000010000000004000024000401800000000000008000060000000000000000008100000010000000000000049102000000808001040000000000000000020000010000000200000000a0002000000000000020000108000000000100000000000010810000808000060000000000008000040000000010000000008000080004a04200000010000041009000000000000000800000001080004040000000001000400000001000000000000000000000010800000002020000008000000080000004000030000000002800000000400200008400001400000100000200020080000000010000000000000000000882010000000000008000100400000010000000000000000c00c4000000000000000800000000000000000000000001000001008000008000000000000000000000000000000001000000000004000040000000008000822000000000080000000200002000000000004000000400000000100880208000100000001000000000000000000200000000000000080000000000148100000000000000000000020000000000044000000800400000000820000000000000000000000000000802010000000404800000180002000100000000000600000002000000000000000002008000009000040000000000000000040040000402000004a02000010080000006000080000000000000000000040000040400020000000004000000000000000000080000081000010010000000000000040400000000020000000001008400000002000008410000000000080000008040000004000800102000000041880000000004000000080000000200000000040000000100000000000840000004000012100000100000c2000400000000000000000104004000000000000001008000080000800000800000000080000000000008000000201020001000200000000000000000000002000100c0084000000000012080000000000040200300028008240001002000000000000000000000000080100020000000000000000001000080080000000000200400024000020000000000000000040002000000000008000000000000820000000000000000080000002000080001000000000000000000000098000000010400000000000000000960000280002000400000000000000000801008000000890000022200000000004004020400000000000002000000004000000000000000020020200000000200000020200000000800080000000200000000800000040000000000000000000000060000400000000000001820000800040200000000000001000000214004000000c00000000000008080000000000000000000000000084102000200000000000000002004000010200000010100000004012000000000010002000000000400080002400000401000000008000002000810040000000000000020000000000000000001800000000000000000000000000000000000000000800001000000020800000000000002100100008000400000020000000000001040000000002000000000000010000000040800040000200000000000200000000000018000401000800000000000080000200000000000020000040000000040000000000080040200088000000020000020400004000010000000020000400000000400000000000100000000004000000000000000020820000000000000000800000000008000000000000000000020000000084000808000000c000000000000000020080000080400000100300010040000010008004440000000040100000000008010008000080000000000000200000000000040800000000802000000000020011000200000020000000002000040400100000004001000002200000004000000c000008000040000000000000100000000000200811000000000000040001000000408000020000000000000000001000080400200000000000010000002000000002000000000020000000080010000000000002002c0000000000020000000000010001001200000000040000000000000020000000011001084000000010010000100000000040000440000000020081000000000002008000000000000000000002000010000000000000000100010000001000000020000004000000000440800a0000000000400020000000008000000000010000000000000100008000040000000003804000100000000000020000000000000000000000040000200004080000004000000004000200000200000040000000000000000110000000000000c00000000100080010000000000000000000000008800040010000400000000000000000000020000000200000000000000002000000000000000000000000000000000000000000000000000240000880000040040000080000800000300000400000000000000000000000002000000020400000004000000400010004000002000041a00004100020000040000a20000000020a1004000000018000000000020400000000000200002010000000000000000000080000000000400800000000000000000000000000000000044000000400000000000001000000100000010001040200000000000000004020020000101000080000c000000200200000000002000000000020000200008080000000000000000000000040000000800000000000000000000001000000000000000000400000000000000000008000000080008824000000000000801201000040000008008000000000100000020000000000800800000000000000001c00000001000000040000000128000000080000000000001040000000010001000000000000000000000000000000000000000000002800004010000000000000000100080000010000002000080000002001000c0000004000401002000008080000008400020000000000480000000400000200000001100000000000000000000000040000000000000000000010100002000000000400000000080080000040100000100000001000000081000000010000004000001000020000000004800000000000008000042000001832801000100001000014210200000040840000000020008001000000000400004000010040000800000800000200800000010000000000000000000010820000050000000000000000008000802000004800400000000000410000001000080008000002000820402000000000000400000000000000000000000000000810004000001000010000000000000000000000000002008000000000000000001000000000180000000084000080400000000000000001100000000400000000000000000000004004000400000800010041084000410000a00800000000000080000000000200000000000000008000408000080000000100000000008000000000000000000004010400000000000000000000000004008400000800000000000180000000000010001880040100000000000004002000000000008000106000000000004060100010008000000080000000400400080000040000000000004000011000000800000040000100000008200000000000000200080000100002000000000081000000000000000000000004010200000000000000000000800004000008002000000082000000000008000a00001000020001100000004000000020000080008000000020000208000000000000002008000000000d000000000000000000002010001000000000002004004008000200800800001000100004000000800000000000002200000000000200000040000000800000104002000000000080002110000400000000200000080000404400000000000001002000000000a4000008000000030010080000000002000000004020000000080000000000000000401000000440010280000000100000000000020100008000000000020010000140020000000204400000000000000000000000400002000040000000000000000000000001000000010000048000000040000100000000000000000020000008000000000000000400020000080202000000000010000000080000000000000000000020000040000000000000000000000002040000000000000020800000000004120000000000800081400800000010001000080000000002000000000000000002000000004200001000000040814000000000100000000000802400020000000400420004800000000000000000000000000100080002000000000040000000000000000000000000000000000000000000000020000000000000040000000020000000000000040000040000100000001009000002210200000040000080000000008000000008c00001000000000000000006000000000000800000000104000001200000018800002000002002000001801000400000020000000200800000040080080000000080000000000000000000001000800000800080000000010000000000001000000000000000000000000000000000000000000000000000000084000240000002002000000001000000000400000000000000000000000019010000000000100000400000000010000020000000000200010600000000400002008000000000020000000000400000100008100032000000000000000004400000000000000000000000000010000000000100000000000004000000000000202100000010001400000420000002008080000004008001000100000000000100e000240000000000000000000000000000000000000000000400000000000200800000000400000000120820000000000800000000200000000000080800000008008100000000801000000200010000000000000001000000104008000000000000000000040420120020000000010000040000000008000000000001000000400000004000040000020080800010000000400000000004000000000800000200100102000048000000400000000001000002000200020000000000020000000000000810000000000000400080000000000000004001000006000000100000000400000000000400000000800000800002000000000030048000000010001020000000000000000000000000000000000000080000000040000410000000400008000000100008020000000000240000000009400000000000000200040200000400000004880200004000000000000000020010000000000418000c0842000004000200910000000040801000000000000200008000000100100008800000000100000000001000000020000000000000400000000000000400800010000000000000100000200000000000000000000020000000024000100080000000400101000000000000000000400001000000000000100000020000000000000000002000000000000000000000040100400000000010200004000400000000000000000000800020000000000000024000000000000020000000001000100000000080000000040000040000000000000000010004000000000000002000000400000400000008000000000000408000000001004000400000000000088000000200000000000200002000201000000008020400040000000001000000410000000400041000000100004000000000400800480200080000200000000000200004000a0400180400018000010000000002000020000280000000000000000044000000000000100000000000020000000000100000000000800010000080000000000002000004001000080000800800000000000400040000020001080002000000200400000000100400020002008200000000200000000000080000000040000420000002000000000000000000000000000002000004200000000000001000000000400000020010000004000000000000000000000000010000000000000000000000400002000000000000000000000004000002000100001000000000000201000000000000000000082000000000000100002000000000000000000800000000000400040102080000000000004100000000001020400000002000000000200000020000004800000000000100100009000e0000000000200000800000000000004000000000000000000000000009000000000000000802008000000000000000080100000000000000000000000004010000a000000104000010001000000001800000000408000000001000002000000400000000000000040000000004000800000000000001800000000000002000001000010410000004010200000200800100000800004000000000000801200000000000000102004000001020000008000000000000000002000008000000092000000000000100200080000200000000200000000004000002000000000010010010000000000000004000000001400000000000004000000000000080000000000000000040040000000000801000000002000200080000000000008040080000000000000000000100000260004040000010000002000002400000010020000000000044000000020800003000000080500000000012004000008200000080202000200002000008000004000111000000001000000000000000000080000000100108002000100000800001200000010000080010000000080000000000000000000000000802000004010000010000000000002000000000000008020400100001004c100000000000000400000800000000000000009000000400000008008000000020000000800001000000c00000000240000000000200000200008000000000000000000020010000020020000000000040800104000002041000000000000000408820800000002000002000020000004000800080500001000c100000800000000400020000a00000000010000000000082040000000400010000000004000000000000020080000000080200000080400000400000000002300008000010000001048000022000000000040000008020002100000000000020002000100000008800000401000000000008000000008000000000000080000000010000000020801002000000010000000040080004004000000080100001100040000000200000000000000020000000400011000302000000002080000000000000200000000000140000008000000000002000000000004000000000000001100080040000000000000001000000020000000000000000020000000000000200800000800000000000004008000010000800000000000010000100000100000004000004001000002000000000000008000200000001000000000000000000000000002000000000080008088100000824800000000000000000000000080000000000100082008400000040102000000008004000000000000080000002000000000000000004000100000200041400080000000000000008000400002000804000108000040220020000000000200100080100000000000000000000001000000000000040000200000024000000000008000180000000100000000000002040000000c000000100004000000000400001020002280000000000040000000004000010a10000010000080000212000010000000000000000000000400000000009000110000800000001080081000000000000000200000000000040002000100000000000000408020040000c000000010000000000000000000040000000000000040000000004002020000000000000001800000000000000008000022000000000000001000400c00000804000000000000800000000200000200000000000400000000000110020000000000000000404000000000008000000000000000002000000000010004000040000004000000000000000040000000000000002000004c0c14000000008810800004000000000000014000000000000000040480420002004001003002000000008200020820000400800010000000000000000000000200800000004000000000000800000004008010000401040020000000200204000000000000010000000000000000a800000000000002048100000020420040000000000000000000000001000000000002004000000000000800a000000000000000400000000000000880000080000200001000000000000000000000000000000000800000002000080200200800000000000800080000000000000400484000000010004010040800000802040200900000000020000000000000000000010000000404000000100008030000000000000000000000c004008208000400400000000000000000000000008000000000000000000000050000010000000000000000001200000000000008000100000000020002001000000300000000050003800040008000002000400040000400080200010000000040c00000800000a00000000080000000021080080000200000200100040020000000010400000000004000000000000220000020000000000000020a0000004000080000000200004000000000a020400000001000100201000000080000800000000000022010800000200080000000040010000000000000000000000000000000000020000040000000000020000000000204020010010000010140800001002000000000000010000000c002000000000030081010004004000002000000000800000000000005000000210200010040c0000000204010200000800802040000108100000000080008000000080000000000000000000000000000000000020010100080004000808800000811000000000002000a00000020000000000000010000008000000600000000000080800000040000002003000010001410000000000900080000002008000002000200000000000120000000840002080000002000000000800400000081000000002008200400400000000000088100000000004804000000000100020000002000004200000000000000840800000001500000a00008000002000000000000000004000000000000008002000000100010000004000000000000004000000000000000400000000000040000000101000000008020000000000100000200000300009000000000800000000000100000000000000000200010000000000007040000000001218200001000002000804004008200000000002000000401020008010000002001000800000240800800000000000084200020002000800000401000080010000020800020000000000000000000200001000000000001024004000010000800000000000000000000000000000006a2000400000000308400000000000802000000080180000040000000010000000000080040000000010008000000000000000000120400001000000080000200000090000040000002000000200000000000000900000000000208020020020000000080000000000040020000000000100088000000000004200000000000000000000800000000020000200000190201000004000000000008000200000000020000000218000000800000040000000000008810008000000000000000000000c00000800000000000002018000000000004a4000000000004000002080000100020200002009000000000000000004000000000400000000000000000028020000000000000000010000000000020000214000300000000a00800000004100000008000000000000000000010000000840000080000000008000000000000000000000100000000000100000000c00008004000400220000000000000000010000020000000100002100000000020000000000204002040000800000000000000022088000004000000a0000000008004000000000000000004000800000000000000004000010200400400000000000000004020000000000080000800200000400000048000000000000000008048010042800900000040400000011008001028000000000200002000000102000008000000000001000000800004000000002000400000000400280000004000100200000800000050110002000400000000000080000000000000000000000000000200000004002000000000000000000000080000000000000008000002000400400001000000000100000000000000000000000000000008000000000000000002000200000000000000000400002004000200800000000800024000200010000000042000040000000200000000000010000000000000000000100000000000000000040000020000000002000200000200400500000000000000000000005000000000000000000000000000000000000000000000002000000a002401000000100000200010000000020800400082000000300010000100000000000000100000000220800000020000000000080002004040000000000400200000000000000000000002000004941000000004080100002000000000000000000000000208100000100000000000200000200001800000000000000100000080001204200100040000040200000000020000000000000000801000002200000400220800100420000000000042080000000000210000000000040002000000000000000000000000000104040000000004000000000208a000000000002201000800040000400010200000002000000800000000000100000000000000004000002000000000800000080000800000400000000400000000000000000000020000000000004100000000000022000000000080080000000000000000000000000000000604400000820000000000000000000000000000000400000050000000001200000800000001c0000002000010000000008000080802000000000000008000001000001000000000400000000000080000000200000000000001000002000000000000000004000000000200000000000000200000100000000008000400000000008000010800000000024200000000100000410000100000080000000040100020000000000000000000000220a0000000000100000420000000000080004402000020800000000040022100020000400060002000000040000400000000000000000040000010000000000000000000000000000000000000000000040000400000010008000300020080000020000040000000000000000000000010040003000000000000800000000000000000001000008000000000002000001000404000000000000000100000010000200001008000000000010000000010001000000200040000010000040000001000000000000000000020000000000000002000008008002000000000000000110000000000000020100400000000000202000000000000100000204000000000000040000000200000400000000800000000000100000000240000040000110000000000000200042080000000800000002c00184000020000000800000400080880040000008000002000000000802000000100000080000000080040001404000000000000100000180000000000040010040000000401000100410000000020041000000001000000800000000800000000000050000040010001004000010000000090000080004000000010000000401000200800000000008000000000000000000000800040000000000000040100400000200000401000000008080210000000000000000000080000010080040000000000000000c000000000000400000004004000000000020000000000000000004008000000000000000000000000000000400000080800000000008000000100000000000400001000000a010800000000880000000040000000400008002008020000080000000000002000000000000000000040000000000000400000000020020000000020100000000002000000004000040000004000200811801000002080000000000000000000000000000000000002000800000100000000100010040400001000200000000000000011000010000820000000000000000001000002000000000000000000800000000000100000000000000090000000000000080000000000000000440000080010000100400000000000000000000000000040004000800000000000001000000000000000000000c000000000020000004010004000400200800000000000400008000010000400000000000000000000000810010000006000000000000000000080000000000000000012100800000200000500480000800080000000100000000008000000080000000000000000000000200000000000020000200000000822000001000000000000000010000100000020000000010024000000000000000000000000040000000000000001000000002000022002004000000188000000400001000000000020004040001820010000000000000001280000000000000200000000024600800000000800081000000000000049002200000002100000000000120000002080000480000000000080000000100000000000000000004000000000000000000000000000000000000400800a040000000000000000800000000600000400000008000001210000000000004000000000000410000180000001008100000000000a00080080000002010000000000400000000000100000000008000440000000208000000000000000000000400000000000010000200800400212000000400400000046002000000008008000440000002000000000000080100008000000000000100010840220000040200000000000000000400000000000010400000008020000040000000000008000000000040002000100000010000020001000000400200000000000000000000000000001020000000000000080000000000000400000000000208000000800000200000000100004000000000000000040000000208400000000000800000000004000000010000000001000000008000000200000080040002000000000000000c0000000000100200000000000000000040000000000000010000008004004400000001000002100080400000020000000002000018400600100000020000100000004000000000000000000000000000060010104042000120000000000a00001100800000208000000000c004000020400002000000004000010000000040100400000004000000000000000000000002000000000220420200000880800002001810000001020080000000002010000000002100040088000400000000020001000000000000200000000000000000008000000000040020000000240000000000014001000000010000400008000010000000000000000080000000040000000004000000000014000040001000003100002000000080000240008080000000000000002000000000040000000002100000008000000000008000400000000002000000000060000000008004000000000000000000000000000000009010000000000002000000000000008000000800000000000200005000080000010000800080000000000000000004000001000010000001000000040000000000000008200000040040000020000000000000080204802040000000000000000800008400000008000000020000000001020000008000000000000000440000000000020000001000a00001000041100000080000000004000000000000001020200000001100000800000000403000000000080000800800000200002000000008000000400001000000000000000818000000000001000000000000001400000080080000002000000000000000200000000000100008002000000000008400001040000000000080000100200000000000c40002080008090000000000000004000000000200000000000000400000000000000011000000000000000004000000000002000000000600000000001100800040000000100000640800000000000000100000000000000000000000000000088404000040000c0042000000080000800000040000000000000001204000000040000010001080004002000004000200100080a00001001000000200000001880004000000000008208000040500000000000010040000000000000000001200200000000002000000000000000000200400800000000000000010008000000000000102010000000400000100008000000100000000000200843000000008082100000000000000008000000000100080000000000000020010140000081a000000000000000000000100000200000000000004002000000000000000000000004000002004000000000002002000000000000800040020002802000000000000c00000000000000000000004000000000000000000000000000000000000000000000800800010000000004040000000000000000000000000001000000100000400012000000001000000000020210080000000100100000208000002000000202908000000400004004200000010000000c000000000200000000200000200000000000000000000000000000000000040002001000000100040c24000000800000200000000000080000020000000000000000800000000000000100800000000020018020000000008000000012010600010004400041201000800000300000000000100000000818040040000000008000000000000000000000000000004100000000000000000000002000080000000000000200000080100000080c00008000000680000000004040001000000200000000001100000004100000000000100200100080004000000080000000002000080000000100000200041000000040000005000000000000000080200004000000000000000000000000100000000020001001000000004800400400000000000000080000000000010404000020000000400000000000000000180000000000000000040080000020000000001000000000002000200000000000000000000000000000002000000000000800010000000000010000000002001020000000000000000400000000000104000000008800800000100000080000002000000000000000020000200000000000000002001000000000001800000080020000000000012000000000000100000a004000008000010400040000000000000008000000000a0008000800000000000800000000000800400002000000000800000000001000000000000000000000080000000000000060000000000000800000000000000000091000001040008000000000102000000000020000004000000080808001000040100002000000001000000000000800000000000000000040020000000000010111100040200000100040100000001000002400000100100300000010400000000000000000000000000002000020000004000801090080010000000800500000000000000000000100000004000800000000008020010000000000000008400000000200000000000000000000000000400000200800000000002040000002000002000000002000008000040000000001000000000000020000000000800081000000006218000000001001800004000004440000000000044041000000400000000000100000001100000000100040000000800000000200000000020001000080000000440000200000000000842000000000000000000000000000000000010400000010000000000000000400400000200000100000000020000020000000000100000000810000000000042000000000400000000000000000004000020400040002000000000000200000000020040000000000000000000000040000000000000050900000000020000008004040041002000000200000000002020000020000000000000000000000004000008000000004000000000000020080000000204000a00000000002c00000000000200000000000002000008000000000000028020080000000000000800000000000000000000000400000000000000000004000000000001000040020108000000002008000002000000000000000000000008000000100000000000000000000040112000000040000001000005006000000004200010000118000002020000408000000000000000040000c00000000010008000004000400008008010000000008002000000000012000000001000000800000000200000000002000004000100001000111080002006002414000000000000c040800040000000000000914000000000000000002008000000000002020000000800008400000000401000000000110000400004828001003000000000000000000000000000000000000000000000000000080004000000200010000000001000001000040000000000400200020040040000801000000000000000000280000000040000000000400080000020000000000000080200000000110000000000000100000000020000000401000100000000000800000000000010008000000000400000000200000000808000100000050000800000000a000002800000000000000004000000000808010000000001000000000000000480000000800000000000000002000000000200000000000000000000000000000c00000000000811000080000400200000000000002000100000200000000110000004000000000000000000080010000100101000000002000080080000000000000a002000000000580000820080000000000010800080000100048001000020408002000000040020019000400000200000000410200280000800000800100000000000000010000000000080000100c000006080000010000c00000000000000002000000000000004040000000000000000000000000000000000000400000004040000000800000000010001080000000402000400240040000000000000c00000a000000010000040000300000000000100000008000004000000000000800000000080000000008000000000002080008000000000000000000000008000400000000000000440082000000000008000000000004000000000480102000000000040004000000200800000000022000002000000000000000000008100000020080020000000000000100000004000000001a000a1000000000020400000000000000000002400044000002000090000010000000000000042000000000008000000000000200000001000000200000000000080000040040000000008004000000080000000000000000000000000000000004000200000000000000090000000000104000000000000000c0000000000100000100040000000000000804000000000010000020040000000000000108000020000020000400400000000000000000000008000000000000018000000100000000000000000000000010000400010000000000080000080040000018000000004400400a000060000000000000690000000008000000000000200000081001010020000100080200020001800000000000000a00000030000008000000000040000060020000000800520000000002024001800000400200000000430000000408000080000000820010040082000800300100000002008000000000400008080000000000010000002000000000000008020800000000042000000000000008000000001000000200010000000080000000010000020000000000000001180000460001000000000084000400000c0000000000000000c00004002040200000810000050024080200042004000008080400000000000100800000100000000000000000040010008280000040400800000000100200100000020000000001000000000030000000100000000000000000001000080800001000200000001800900000010010104000000c000004000000000000200000000200000010400000800800000080000000000800000000080000000000004000040001000000000000000000000041000000000000800200000d02200101002008000020000000000000000000000300000000840100000001040000000000000000000000000008000000100000000000000000000800001010000002100000000800400000000080000100100000200000000000042000400400000000000000000800000001000000000800000000000000010290001000800040000000000302080000000004000100000002800000000000000080000000010000a000000000000000010000000410200000000800040100100000008000000200000c0000004000040009000084000000008220000038000000000000100020008000a0101420800000004002000000000400000000020000000040000008010000800000400042002000000008008c00000000005224800200820000200000000201000010008800800010000000100000400a0000000000000c00000000000001000000000000000000000000001000040000000008000008000000000000000200000000000000000080000000000408400000004000000000000000800030000000800000008200000000000004000000020000001000000000000000000000020008000000000000000010000200200000000080000000000018000000040000000804004000060000010012000000000200000000000000000050000000004000000000000000000000004000000018001000080000000000000200002000100008004000000080000400120001000000000010000000000000000000000000000000000240000480000000002400080000000200000000208000080010000012100000000000400000000000000000009000000000044004200000008400000000810060008000001004000000800000100240022000000000004481001000000000000000800086000000002000008008000c00200800002201000100000040002200000002200100000010000200442000000000001000000400000200000080008020000000002004002000001200100001020000000000100000000000000000000400002200000000010000000600080000001000000000001060000040300004000040800880000400000300000808000080020000000000000000108000000080848000100000000100042000600020000000020840010000002000040000000000000140000001000020000000000000000001000090000000010000000000002000100000000000010000400200000200020080000001800000000000014000002000010000000000002000000000000100000000000000000000000001000000000000044000020000000800000000000400400000000000000010000000201100012040000000008000000000000000000000000000c080000002000000000001000800000000000c080000000000000000000000000000800000000000084000000010000000000000000000000000000000000000001004000000000000800000100004000000000000808100000009000000400100a0000201000004004000002000000100000000000000000010001400044002000080411800200020000c0000000000000000000040000000008000808400000000000001000000100c00004080000208080800000000000000120000000028020000000000102000000000620000000040000000084000001000000110000400000110840000000401008000000000004080000040110000000000200000010401000800040000000180000000000000000020100002100000200000000000a000000000008000000000010000000040200004004008000000020000040000000000000000020800040000400000000004201020000000000000400000000000020000000020000000000000090000000000010000200000000040000000004008000000002010000006110000000400000040000000000001000000010000000001022008000000004800000400040800000200000c0280000000000200000000000040000000800002000000010000080002000800000000200000000000000008000400000000000003000000020000312000000000012018000000000020000040400000000000000010000200000000000000000000800000000000000204001000100000a00000200000920000000000100030004000800200000001080000004004020008002000800000000020000001000420100004000401004400000080200080000000000000400000000100200081401020040002000000000000008040000000001c000500000000000400000000000041000012010004260000020000000000200000000000000840000201000100000000004000000800000001000004000000400000a000000000000000000050020000100200010080020001000010000401000000040000004010000000200800004000000000000000008000000000000000000000000000200000000000000500000000008000500000020000000040000000008000200002000000000000001000000004000001000002100200100000000000000000000000000000000000000400000000000010000000001100048006000800000000240200000000100000000040000002000000004000000000018000000010000200000010a000000000000100000000008000000000040002000000001100002800000020800000000000000000000022010000010000000180000000001000000002000004400000020000000080010000200200800000100000000000020110080020000400004000042800000800040000000080000000000004004000208000080000000020000000002400080000000000010040002000800040010200000000004812000800000000000a2000000200006208001000100000000000000c02000000024000000000000100000002000001000000000000408000002000000002000090000000008000000000001000080040000000000000000000000400000114000000200004000000540048000000020001900000000002020000040000000008000000800000000000000801400000000000001800209020002084000000080000800004210000002000000008000040000040000400000000000000000000004100000009000000400002000000080000000000008040100000000020010000000800000000080102000000000000400000400020080001c008400000000000200000000220000000000000008802008400000010018000000040001100000000800000400000400000280a00001802000000000200001000000100400000000000000000020000800000810000000080100000000000000500001000000000300400000000040000004000020000004800000200000400088100100090000000000000240200000800040000304000301000040000020400000000000980200000000000000004000004000800000d0080000000002004000000000000000000000000040002010002002000000000000201000400082000004008080000000802000018000000800000620000000000004000000000000000000000000004100400000000010000003000008000000008000000000000200000000400000402040000000000000000000000000000008000040400000040040000004040000000800000020000000000000008000020800008000000000000000010000000004000000001000000001000000840002000000000000000c100000000900200100008002040000000030000020000004000000020400010000000000000020000008000000008000000000000400002000000000000000000211000802040004000100000000110000000000000000000001000020008000800008000000000000000000000000400000001000000000000104000020001000010000400000002040000000010008002000000000000001000000000000800000000000000000000004000200080000400040000000000000000000010000000000000000002000000000000800000000000000000000000000000041000046000000000000000010008080020000100000000000000000000000000000000000000000000100000800000a000008000000080400000000000000000000000200000020000001000000000000000000000002000000000000000004000000000050000010000002000101000002408000000000000000002000010000000008000001000001000000000000004000000000010000000858000000020002000400000a000108000002081000000000000000000000000000000000000000000084000000000040000200000000100002000000020000000400040080000008000048000000028820000000004100000004080030000000010000000004020000000410000880000002080110000000008000000040000020000010000004000000000900000000000000002000000000000000100000c000000000000000000000000000001000000000000020000000000013000000020000000002000000001000000000004200000004000000000008002000004000002c00000008000000000000000000000000000080008010000000200000001000001000000000000000100000000004298000000000000800000001000040800000020002040010000000408400001000000000000000410000001000000000000080111000000000000000000000000800000400000000001000000002000000800000100000002400000100000404000200000000082000000040500000000000000000000000000900021000008080010000000020000000000000000000000000400040181000000000000201801000000000004000000800000000000000084000800000000000000200000000000400000000000000100000000000000000000000000000000c000000000010800000000000100000020004300400210800000080000002000300000000000000000000080000000000000000000000402000000000020100004008000000200020000000000000000000000001000000000000100000000000080c0002000102000000002000000000000100000000000000010000000110000000000000000040040005000000000000000000100008100010000001220000000000007010000000000000400038000000000000000000410101000000000000100401004002200004000400000080000000000000040102000000000000000000005000000200000004002000000000c000000000000100000040000000000000000004800000020080000002000000000000008400000000001000000200020021000000080000010000000000000000000000800000480000000000010000

theorem shared_reference (base : List ℕ) (ws : List ℕ) :
    referenceRun base ws = R86RankSplit.ref ceiling base ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [referenceRun, R86RankSplit.ref, ih]

def onlyRow (s : Saved) (k : ℕ) : Saved :=
  (List.range 6).map (fun j => if j=k then rankPair (row (unpack s) k) else (0,0))

private theorem onlyAt (s : Saved) (k j : ℕ) (hj : j≤5) :
    row (unpack (onlyRow s k)) j = if j=k then row (unpack s) k else empty := by
  simp only [onlyRow,row,unpack,List.getElem?_map,List.getElem?_range (show j<6 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=k
  · simp only [if_pos eq]
    cases (unpack s)[k]?.getD empty <;> rfl
  · simp [eq,empty]

private def omitLo0 : List ℕ := [0,0,0,0,0,0]
private def omitHi0 : List ℕ := [687962291,687962352,687962362,0,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0],[687962182,687962301,687962362,0,0,0]⟩,⟨61,[0,0,0,0,0,0],[687961895,687962243,687962362,0,0,0]⟩,⟨119,[0,0,0,0,0,0],[687961471,687962014,687962362,0,0,0]⟩,⟨348,[0,0,0,0,0,0],[687960653,687961819,687962362,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0]
private def omitHi1 : List ℕ := [687960653,687961819,687962362,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [348,119,61,10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨543,[0,0,0,0,0,0],[687958249,687961196,687962362,0,0,0]⟩,⟨1166,[0,0,0,0,0,0],[687955567,687959415,687962362,0,0,0]⟩,⟨2947,[0,0,0,0,0,0],[687950705,687958514,687962362,0,0,0]⟩,⟨3848,[0,0,0,0,0,0],[687942779,687954553,687962362,0,0,0]⟩,⟨7809,[0,0,0,0,0,0],[687936343,687950588,687962362,0,0,0]⟩,⟨11774,[0,0,0,0,0,0],[687927785,687948117,687962362,0,0,0]⟩,⟨14245,[0,0,0,0,0,0],[687909153,687942030,687962362,0,0,0]⟩,⟨20332,[0,0,0,0,0,0],[687878996,687929485,687962362,0,0,0]⟩,⟨32877,[0,0,0,0,0,0],[687854182,687911873,687962362,0,0,0]⟩,⟨50489,[0,0,0,0,0,0],[687820708,687904671,687962362,0,0,0]⟩,⟨57691,[0,0,0,0,0,0],[687772517,687878399,687962362,0,0,0]⟩,⟨83963,[0,0,0,0,0,0],[687738154,687856480,687962362,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0]
private def omitHi2 : List ℕ := [687738154,687856480,687962362,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [348,119,61,10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨105882,[0,0,0,0,0,0],[687681744,687844036,687962362,0,0,0]⟩,⟨118326,[0,0,0,0,0,0],[687602327,687800070,687962362,0,0,0]⟩,⟨162292,[0,0,0,0,0,0],[687503193,687764619,687962362,0,0,0]⟩,⟨197743,[0,0,0,0,0,0],[687332064,687700936,687962362,0,0,0]⟩,⟨261426,[0,0,0,0,0,0],[687159905,687593490,687962362,0,0,0]⟩,⟨368872,[0,0,0,0,0,0],[687059815,687528777,687962362,0,0,0]⟩,⟨433585,[0,0,0,0,0,0],[686947235,687493400,687962362,0,0,0]⟩,⟨468962,[0,0,0,0,0,0],[686828038,687416197,687962362,0,0,0]⟩,⟨546165,[0,0,0,0,0,0],[686694839,687374203,687962362,0,0,0]⟩,⟨588159,[0,0,0,0,0,0],[686199062,687282998,687962362,0,0,0]⟩,⟨679364,[0,0,0,0,0,0],[685651343,686878426,687962362,0,0,0]⟩,⟨1083936,[0,0,0,0,0,0],[685267465,686735279,687962362,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0]
private def omitHi3 : List ℕ := [685267465,686735279,687962362,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨1227083,[0,0,0,0,0,0],[684939127,686494548,687962362,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0],[684353256,686406941,687962362,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0],[683742487,685908677,687962362,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0],[683264617,685796172,687962362,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0],[682489508,685430807,687962362,0,0,0]⟩,⟨2531555,[0,0,0,0,0,0],[681780245,685021063,687962362,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0],[680989273,684721544,687962362,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0],[679952484,684230091,687962362,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0],[679212742,683684755,687962362,0,0,0]⟩,⟨4277607,[0,0,0,0,0,0],[677945085,683490349,687962362,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0],[676635898,682417098,687962362,0,0,0]⟩,⟨5545264,[0,0,0,0,0,0],[675905585,682181162,687962362,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0]
private def omitHi4 : List ℕ := [675905585,682181162,687962362,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨5781200,[0,0,0,0,0,0],[675152455,681686785,687962362,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0],[673169201,681428032,687962362,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0],[669399475,679703531,687962362,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0],[666594815,677658306,687962362,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0],[665440294,676898871,687962362,0,0,0]⟩,⟨11063491,[0,0,0,0,0,0],[664223387,676503785,687962362,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0],[662086928,675681964,687962362,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0],[660311482,674367326,687962362,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0],[657368493,673906518,687962362,0,0,0]⟩,⟨14055844,[0,0,0,0,0,0],[653247377,671424337,687962362,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0],[649850608,669785402,687962362,0,0,0]⟩,⟨18176960,[0,0,0,0,0,0],[646210425,668027568,687962362,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0]
private def omitHi5 : List ℕ := [646210425,668027568,687962362,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨19934794,[0,0,0,0,0,0],[643671967,666145219,687962362,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0],[640958529,665489110,687962362,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0],[637453283,663431781,687962362,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0],[635257831,661983864,687962362,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0],[630527784,661236329,687962362,0,0,0]⟩,⟨26726033,[0,0,0,0,0,0],[620241842,657253817,687962362,0,0,0]⟩,⟨30708545,[0,0,0,0,0,0],[611971421,650950387,687962362,0,0,0]⟩,⟨37011975,[0,0,0,0,0,0],[608992042,648983396,687962362,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0],[605895845,647971008,687962362,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0],[595872146,645887199,687962362,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0],[584205985,637947309,687962362,0,0,0]⟩,⟨50015053,[0,0,0,0,0,0],[573811341,634221038,687962362,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0]
private def omitHi6 : List ℕ := [573811341,634221038,687962362,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked

private def omitGroup7 : List Step := [⟨53741324,[0,0,0,0,0,0],[565738150,627552665,687962362,0,0,0]⟩,⟨60409697,[0,0,0,0,0,0],[561450335,626147847,687962362,0,0,0]⟩,⟨61814515,[0,0,0,0,0,0],[554055216,623264850,687962362,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0],[543164700,618752728,687962362,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0],[0,612374334,687962362,0,0,0]⟩,⟨75588028,[0,0,0,0,0,0],[0,0,687962362,0,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0]
private def omitHi7 : List ℕ := [0,0,687962362,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7 : Saved := eval% run omitState6 omitGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge7 : run omitState6 omitGroup7 = omitState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood7 : Exact (referenceRun [1] [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo7 omitHi7 omitState7 := by
  have fit : fits omitLo6 omitHi6 omitGroup7=true := by decide +kernel
  have checked := run_exact omitGroup7 [1] [50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo6 omitHi6 omitState6 fit omitGood6
  rw [omitEdge7] at checked
  exact checked
private def insertLo0 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi0 : List ℕ := [489051354,592553841,687962362,777619290,863589027,944242688]
private def selectedState : Saved := onlyRow omitState7 2
private def selectedRef : List ℕ := R86RankSplit.keepRow (referenceRun [1] [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 2

private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  intro k hk q cap lower upper
  rw [selectedState, onlyAt _ _ _ hk, selectedRef, R86RankSplit.kept _ _ _ hk]
  by_cases eq : k=2
  · subst k
    simp only [if_pos rfl]
    exact omitGood7 2 (by decide) q cap lower upper
  · simp [eq,empty,expanded]

private def insertGroup1 : List Step := [⟨80653661,[0,0,0,0,37001787,943718400],[461967675,569705015,673207502,768616023,858272951,944242688]⟩,⟨85969737,[0,0,0,0,37001787,943718400],[431341858,547937412,655674752,759177239,854585760,944242688]⟩,⟨89656928,[0,0,0,0,37001787,943718400],[392575183,520998786,637594340,745331680,848834167,944242688]⟩,⟨95408521,[0,0,0,0,37001787,943718400],[357090487,487983704,616407307,733002861,840740201,944242688]⟩,⟨103502487,[0,0,0,0,37001787,943718400],[316813186,460592974,591486191,719909794,836505348,944242688]⟩,⟨107737340,[0,0,0,0,37001787,943718400],[278083338,424550526,568330314,699223531,827647134,944242688]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi1 : List ℕ := [278083338,424550526,568330314,699223531,827647134,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R0 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C0 : rankPair (rankAfter selectedState insertGroup1.reverse 0) = insertState1R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R1 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C1 : rankPair (rankAfter selectedState insertGroup1.reverse 1) = insertState1R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R2 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C2 : rankPair (rankAfter selectedState insertGroup1.reverse 2) = insertState1R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R3 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C3 : rankPair (rankAfter selectedState insertGroup1.reverse 3) = insertState1R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R4 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C4 : rankPair (rankAfter selectedState insertGroup1.reverse 4) = insertState1R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R5 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C5 : rankPair (rankAfter selectedState insertGroup1.reverse 5) = insertState1R5 := by decide +kernel
private def insertState1 : Saved := [insertState1R0,insertState1R1,insertState1R2,insertState1R3,insertState1R4,insertState1R5]
private theorem insertEdge1 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState1) k = row (unpack (run selectedState insertGroup1)) k := by
  have point : row (unpack insertState1) k = rankAfter selectedState insertGroup1.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState1R0.1,insertState1R0.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C0.symm).trans (unpack_pair _)
    · change (⟨insertState1R1.1,insertState1R1.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C1.symm).trans (unpack_pair _)
    · change (⟨insertState1R2.1,insertState1R2.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C2.symm).trans (unpack_pair _)
    · change (⟨insertState1R3.1,insertState1R3.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C3.symm).trans (unpack_pair _)
    · change (⟨insertState1R4.1,insertState1R4.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C4.symm).trans (unpack_pair _)
    · change (⟨insertState1R5.1,insertState1R5.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match selectedState insertGroup1 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood1 : Exact (referenceRun selectedRef [107737340,103502487,95408521,89656928,85969737,80653661]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  exact transfer_rows (insertEdge1) checked

private def insertGroup2 : List Step := [⟨116595554,[0,0,0,0,37001787,943718400],[239923126,394678892,541146080,684925868,815819085,944242688]⟩,⟨128423603,[0,0,0,0,37001787,943718400],[207873104,368346729,523102495,669569683,813349471,944242688]⟩,⟨130893217,[0,0,0,0,37001787,943718400],[169420641,338766321,499239946,653995712,800462900,944242688]⟩,⟨143779788,[0,0,0,0,37001787,943718400],[131459159,313200429,482546109,643019734,797775500,944242688]⟩,⟨146467188,[0,0,0,0,37001787,943718400],[89738116,277926347,459667617,629013297,789486922,944242688]⟩,⟨154755766,[0,0,0,0,37001787,943718400],[53018598,244493882,432682113,614423383,783769063,944242688]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi2 : List ℕ := [53018598,244493882,432682113,614423383,783769063,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C0 : rankPair (rankAfter insertState1 insertGroup2.reverse 0) = insertState2R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C1 : rankPair (rankAfter insertState1 insertGroup2.reverse 1) = insertState2R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C2 : rankPair (rankAfter insertState1 insertGroup2.reverse 2) = insertState2R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C3 : rankPair (rankAfter insertState1 insertGroup2.reverse 3) = insertState2R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C4 : rankPair (rankAfter insertState1 insertGroup2.reverse 4) = insertState2R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C5 : rankPair (rankAfter insertState1 insertGroup2.reverse 5) = insertState2R5 := by decide +kernel
private def insertState2 : Saved := [insertState2R0,insertState2R1,insertState2R2,insertState2R3,insertState2R4,insertState2R5]
private theorem insertEdge2 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState2) k = row (unpack (run insertState1 insertGroup2)) k := by
  have point : row (unpack insertState2) k = rankAfter insertState1 insertGroup2.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState2R0.1,insertState2R0.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C0.symm).trans (unpack_pair _)
    · change (⟨insertState2R1.1,insertState2R1.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C1.symm).trans (unpack_pair _)
    · change (⟨insertState2R2.1,insertState2R2.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C2.symm).trans (unpack_pair _)
    · change (⟨insertState2R3.1,insertState2R3.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C3.symm).trans (unpack_pair _)
    · change (⟨insertState2R4.1,insertState2R4.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C4.symm).trans (unpack_pair _)
    · change (⟨insertState2R5.1,insertState2R5.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState1 insertGroup2 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood2 : Exact (referenceRun selectedRef [154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]) insertLo2 insertHi2 insertState2 := by
  have fit : fits insertLo1 insertHi1 insertGroup2=true := by decide +kernel
  have checked := run_exact insertGroup2 selectedRef [107737340,103502487,95408521,89656928,85969737,80653661] insertLo1 insertHi1 insertState1 fit insertGood1
  exact transfer_rows (insertEdge2) checked

private def insertGroup3 : List Step := [⟨160473625,[0,0,0,0,37001787,943718400],[15313840,213492223,404967507,593155738,774897008,944242688]⟩,⟨169345680,[0,0,0,0,37001787,943718400],[0,184659520,382837903,574313187,762501418,944242688]⟩,⟨181741270,[0,0,0,0,37001787,943718400],[0,147054238,366400790,564579173,756054457,944242688]⟩,⟨188188231,[0,0,0,0,37001787,943718400],[0,100871075,335242469,554589021,752767404,944242688]⟩,⟨191475284,[0,0,0,0,37001787,943718400],[0,50179490,292346359,526717753,746064305,944242688]⟩,⟨198178383,[0,0,0,0,37001787,943718400],[0,0,248357873,490524742,724896136,944242688]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi3 : List ℕ := [0,0,248357873,490524742,724896136,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C0 : rankPair (rankAfter insertState2 insertGroup3.reverse 0) = insertState3R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C1 : rankPair (rankAfter insertState2 insertGroup3.reverse 1) = insertState3R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C2 : rankPair (rankAfter insertState2 insertGroup3.reverse 2) = insertState3R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C3 : rankPair (rankAfter insertState2 insertGroup3.reverse 3) = insertState3R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C4 : rankPair (rankAfter insertState2 insertGroup3.reverse 4) = insertState3R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C5 : rankPair (rankAfter insertState2 insertGroup3.reverse 5) = insertState3R5 := by decide +kernel
private def insertState3 : Saved := [insertState3R0,insertState3R1,insertState3R2,insertState3R3,insertState3R4,insertState3R5]
private theorem insertEdge3 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState3) k = row (unpack (run insertState2 insertGroup3)) k := by
  have point : row (unpack insertState3) k = rankAfter insertState2 insertGroup3.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState3R0.1,insertState3R0.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C0.symm).trans (unpack_pair _)
    · change (⟨insertState3R1.1,insertState3R1.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C1.symm).trans (unpack_pair _)
    · change (⟨insertState3R2.1,insertState3R2.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C2.symm).trans (unpack_pair _)
    · change (⟨insertState3R3.1,insertState3R3.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C3.symm).trans (unpack_pair _)
    · change (⟨insertState3R4.1,insertState3R4.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C4.symm).trans (unpack_pair _)
    · change (⟨insertState3R5.1,insertState3R5.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState2 insertGroup3 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood3 : Exact (referenceRun selectedRef [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]) insertLo3 insertHi3 insertState3 := by
  have fit : fits insertLo2 insertHi2 insertGroup3=true := by decide +kernel
  have checked := run_exact insertGroup3 selectedRef [154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] insertLo2 insertHi2 insertState2 fit insertGood2
  exact transfer_rows (insertEdge3) checked

private def insertGroup4 : List Step := [⟨219346552,[0,0,0,0,37001787,943718400],[0,0,209364850,467704425,709871294,944242688]⟩,⟨234371394,[0,0,0,0,37001787,943718400],[0,0,177013102,443736244,702075819,944242688]⟩,⟨242166869,[0,0,0,0,37001787,943718400],[0,0,139500952,419179971,685903113,944242688]⟩,⟨258339575,[0,0,0,0,37001787,943718400],[0,0,90839625,397840527,677519546,944242688]⟩,⟨266723142,[0,0,0,0,37001787,943718400],[0,0,45820626,357562767,664563669,944242688]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi4 : List ℕ := [0,0,45820626,357562767,664563669,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C0 : rankPair (rankAfter insertState3 insertGroup4.reverse 0) = insertState4R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C1 : rankPair (rankAfter insertState3 insertGroup4.reverse 1) = insertState4R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C2 : rankPair (rankAfter insertState3 insertGroup4.reverse 2) = insertState4R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C3 : rankPair (rankAfter insertState3 insertGroup4.reverse 3) = insertState4R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C4 : rankPair (rankAfter insertState3 insertGroup4.reverse 4) = insertState4R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C5 : rankPair (rankAfter insertState3 insertGroup4.reverse 5) = insertState4R5 := by decide +kernel
private def insertState4 : Saved := [insertState4R0,insertState4R1,insertState4R2,insertState4R3,insertState4R4,insertState4R5]
private theorem insertEdge4 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState4) k = row (unpack (run insertState3 insertGroup4)) k := by
  have point : row (unpack insertState4) k = rankAfter insertState3 insertGroup4.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState4R0.1,insertState4R0.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C0.symm).trans (unpack_pair _)
    · change (⟨insertState4R1.1,insertState4R1.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C1.symm).trans (unpack_pair _)
    · change (⟨insertState4R2.1,insertState4R2.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C2.symm).trans (unpack_pair _)
    · change (⟨insertState4R3.1,insertState4R3.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C3.symm).trans (unpack_pair _)
    · change (⟨insertState4R4.1,insertState4R4.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C4.symm).trans (unpack_pair _)
    · change (⟨insertState4R5.1,insertState4R5.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState3 insertGroup4 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood4 : Exact (referenceRun selectedRef [266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]) insertLo4 insertHi4 insertState4 := by
  have fit : fits insertLo3 insertHi3 insertGroup4=true := by decide +kernel
  have checked := run_exact insertGroup4 selectedRef [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] insertLo3 insertHi3 insertState3 fit insertGood3
  exact transfer_rows (insertEdge4) checked

private def insertGroup5 : List Step := [⟨279679019,[0,0,0,0,37001787,943718400],[0,0,0,325499645,637241786,944242688]⟩,⟨307000902,[0,0,0,0,37001787,943718400],[0,0,0,275574848,632500547,944242688]⟩,⟨311742141,[0,0,0,0,37001787,943718400],[0,0,0,214291882,587316989,944242688]⟩,⟨356925699,[0,0,0,0,37001787,943718400],[0,0,0,170157406,571217581,944242688]⟩,⟨373025107,[0,0,0,0,37001787,943718400],[0,0,0,124560234,543182513,944242688]⟩,⟨401060175,[0,0,0,0,37001787,943718400],[0,0,0,88865471,525620409,944242688]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi5 : List ℕ := [0,0,0,88865471,525620409,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C0 : rankPair (rankAfter insertState4 insertGroup5.reverse 0) = insertState5R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C1 : rankPair (rankAfter insertState4 insertGroup5.reverse 1) = insertState5R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C2 : rankPair (rankAfter insertState4 insertGroup5.reverse 2) = insertState5R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C3 : rankPair (rankAfter insertState4 insertGroup5.reverse 3) = insertState5R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C4 : rankPair (rankAfter insertState4 insertGroup5.reverse 4) = insertState5R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C5 : rankPair (rankAfter insertState4 insertGroup5.reverse 5) = insertState5R5 := by decide +kernel
private def insertState5 : Saved := [insertState5R0,insertState5R1,insertState5R2,insertState5R3,insertState5R4,insertState5R5]
private theorem insertEdge5 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState5) k = row (unpack (run insertState4 insertGroup5)) k := by
  have point : row (unpack insertState5) k = rankAfter insertState4 insertGroup5.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState5R0.1,insertState5R0.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C0.symm).trans (unpack_pair _)
    · change (⟨insertState5R1.1,insertState5R1.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C1.symm).trans (unpack_pair _)
    · change (⟨insertState5R2.1,insertState5R2.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C2.symm).trans (unpack_pair _)
    · change (⟨insertState5R3.1,insertState5R3.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C3.symm).trans (unpack_pair _)
    · change (⟨insertState5R4.1,insertState5R4.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C4.symm).trans (unpack_pair _)
    · change (⟨insertState5R5.1,insertState5R5.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState4 insertGroup5 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood5 : Exact (referenceRun selectedRef [401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]) insertLo5 insertHi5 insertState5 := by
  have fit : fits insertLo4 insertHi4 insertGroup5=true := by decide +kernel
  have checked := run_exact insertGroup5 selectedRef [266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] insertLo4 insertHi4 insertState4 fit insertGood4
  exact transfer_rows (insertEdge5) checked

private def insertGroup6 : List Step := [⟨418622279,[0,0,0,0,37001787,943718400],[0,0,0,64559693,507487750,944242688]⟩,⟨436754938,[0,0,0,0,37001787,943718400],[0,0,0,39474135,501314631,944242688]⟩,⟨442928057,[0,0,0,0,37001787,943718400],[0,0,0,0,482402192,944242688]⟩,⟨461840496,[0,0,0,0,37001787,943718400],[0,0,0,0,449543539,944242688]⟩,⟨494699149,[0,0,0,0,37001787,943718400],[0,0,0,0,429005108,944242688]⟩,⟨515237580,[0,0,0,0,37001787,943718400],[0,0,0,0,407833698,944242688]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi6 : List ℕ := [0,0,0,0,407833698,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C0 : rankPair (rankAfter insertState5 insertGroup6.reverse 0) = insertState6R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C1 : rankPair (rankAfter insertState5 insertGroup6.reverse 1) = insertState6R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C2 : rankPair (rankAfter insertState5 insertGroup6.reverse 2) = insertState6R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C3 : rankPair (rankAfter insertState5 insertGroup6.reverse 3) = insertState6R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C4 : rankPair (rankAfter insertState5 insertGroup6.reverse 4) = insertState6R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C5 : rankPair (rankAfter insertState5 insertGroup6.reverse 5) = insertState6R5 := by decide +kernel
private def insertState6 : Saved := [insertState6R0,insertState6R1,insertState6R2,insertState6R3,insertState6R4,insertState6R5]
private theorem insertEdge6 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState6) k = row (unpack (run insertState5 insertGroup6)) k := by
  have point : row (unpack insertState6) k = rankAfter insertState5 insertGroup6.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState6R0.1,insertState6R0.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C0.symm).trans (unpack_pair _)
    · change (⟨insertState6R1.1,insertState6R1.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C1.symm).trans (unpack_pair _)
    · change (⟨insertState6R2.1,insertState6R2.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C2.symm).trans (unpack_pair _)
    · change (⟨insertState6R3.1,insertState6R3.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C3.symm).trans (unpack_pair _)
    · change (⟨insertState6R4.1,insertState6R4.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C4.symm).trans (unpack_pair _)
    · change (⟨insertState6R5.1,insertState6R5.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState5 insertGroup6 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood6 : Exact (referenceRun selectedRef [515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]) insertLo6 insertHi6 insertState6 := by
  have fit : fits insertLo5 insertHi5 insertGroup6=true := by decide +kernel
  have checked := run_exact insertGroup6 selectedRef [401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] insertLo5 insertHi5 insertState5 fit insertGood5
  exact transfer_rows (insertEdge6) checked

private def insertGroup7 : List Step := [⟨536408990,[0,0,0,0,37001787,943718400],[0,0,0,0,400633678,944242688]⟩,⟨543609010,[0,0,0,0,37001787,943718400],[0,0,0,0,378598248,944242688]⟩,⟨565644440,[0,0,0,0,37001787,943718400],[0,0,0,0,355899599,944242688]⟩,⟨588343089,[0,0,0,0,37001787,943718400],[0,0,0,0,340392210,944242688]⟩,⟨603850478,[0,0,0,0,37001787,943718400],[0,0,0,0,332524555,944242688]⟩,⟨611718133,[0,0,0,0,37001787,943718400],[0,0,0,0,283691930,944242688]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,37001787,943718400]
private def insertHi7 : List ℕ := [0,0,0,0,283691930,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7 : Saved := eval% run insertState6 insertGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge7 : run insertState6 insertGroup7 = insertState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood7 : Exact (referenceRun selectedRef [611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]) insertLo7 insertHi7 insertState7 := by
  have fit : fits insertLo6 insertHi6 insertGroup7=true := by decide +kernel
  have checked := run_exact insertGroup7 selectedRef [515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] insertLo6 insertHi6 insertState6 fit insertGood6
  rw [insertEdge7] at checked
  exact checked

private def insertGroup8 : List Step := [⟨660550758,[0,0,0,0,37001787,943718400],[0,0,0,0,240812704,944242688]⟩,⟨703429984,[0,0,0,0,37001787,943718400],[0,0,0,0,231992373,944242688]⟩,⟨712250315,[0,0,0,0,37001787,943718400],[0,0,0,0,214103126,944242688]⟩,⟨730139562,[0,0,0,0,37001787,943718400],[0,0,0,0,186640041,944242688]⟩,⟨757602647,[0,0,0,0,37001787,943718400],[0,0,0,0,158409409,944242688]⟩,⟨785833279,[0,0,0,0,37001787,943718400],[0,0,0,0,148826187,944242688]⟩,⟨795416501,[0,0,0,0,37001787,943718400],[0,0,0,0,89473192,944242688]⟩,⟨854769496,[0,0,0,0,37001787,943718400],[0,0,0,0,68969887,944242688]⟩,⟨875272801,[0,0,0,0,37001787,943718400],[0,0,0,0,37526075,944242688]⟩,⟨906716613,[0,0,0,0,0,943718400],[0,0,0,0,0,944242688]⟩]
private def insertLo8 : List ℕ := [0,0,0,0,0,943718400]
private def insertHi8 : List ℕ := [0,0,0,0,0,944242688]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState8 : Saved := eval% run insertState7 insertGroup8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge8 : run insertState7 insertGroup8 = insertState8 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood8 : Exact (referenceRun selectedRef [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]) insertLo8 insertHi8 insertState8 := by
  have fit : fits insertLo7 insertHi7 insertGroup8=true := by decide +kernel
  have checked := run_exact insertGroup8 selectedRef [611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] insertLo7 insertHi7 insertState7 fit insertGood7
  rw [insertEdge8] at checked
  exact checked

private abbrev terminal : Window := row (unpack insertState8) 5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def mask_exact : FourthExchange.GlobalLow.slice terminal.bits terminal.offset 943718400 524288 = modelMask :=
  by decide +kernel

theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = R86RankSplit.branch 944242687 2 lowWeights highWeights (943718400+i) := by
  rw [←mask_exact, FourthExchange.GlobalLow.bit_slice _ _ _ _ _ inside]
  have clipped := insertGood8 5 (by decide) (943718400+i) (by change 943718400+i≤944242687; omega)
    (by change 943718400≤943718400+i; omega) (by change 943718400+i<944242688; omega)
  have lowOrder : [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] = lowWeights := by decide +kernel
  have highOrder : [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] = highWeights := by decide +kernel
  simpa only [expanded,terminal,selectedRef,shared_reference,lowOrder,highOrder,R86RankSplit.branch]
    using clipped

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro i inside
  exact HighBand.result i inside
