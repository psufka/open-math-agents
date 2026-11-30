import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

private def localWeights : List ℕ := [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

namespace R87RankSplit
open FourthQuotientCount

private def mergeRows (x y : List ℕ) : List ℕ :=
  (List.range 7).map (fun k => lookup x k ||| lookup y k)

private def keepRow (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range 7).map (fun j => if j = k then lookup xs k else 0)

private def ref (cap : ℕ) (seed : List ℕ) : List ℕ → List ℕ
  | [] => seed
  | w::ws => FourthQuotientCount.advance 6 cap w (ref cap seed ws)

private theorem ref_append (cap : ℕ) (seed xs ys : List ℕ) :
    ref cap seed (xs++ys) = ref cap (ref cap seed ys) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem ref_limited (cap : ℕ) (ws : List ℕ) :
    ref cap [1] ws = FourthPaged.limited 6 cap ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [ref,FourthPaged.limited,ih]

private theorem advanced (cap w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (FourthQuotientCount.advance 6 cap w rows) k =
      FourthQuotientCount.newCell cap w rows k := by
  simp [FourthQuotientCount.advance,lookup,List.getElem?_range (show k<7 by omega)]

private theorem merged (x y : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (mergeRows x y) k = (lookup x k ||| lookup y k) := by
  simp [mergeRows,lookup,List.getElem?_range (show k<7 by omega)]

private theorem kept (rows : List ℕ) (k j : ℕ) (hj : j≤6) :
    lookup (keepRow rows k) j = if j=k then lookup rows k else 0 := by
  simp [keepRow,lookup,List.getElem?_range (show j<7 by omega)]

private theorem ref_congr (cap : ℕ) (left right ws : List ℕ)
    (same : ∀ k≤6, lookup left k = lookup right k) :
    ∀ k≤6, lookup (ref cap left ws) k = lookup (ref cap right ws) k := by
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
    ∀ k≤6, ∀ q≤cap,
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
    (mergeRows (keepRow rows 3) (mergeRows (keepRow rows 4) (mergeRows (keepRow rows 5) (keepRow rows 6))))))

private theorem projected_eq (rows : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (projected rows) k = lookup rows k := by
  unfold projected
  simp only [merged _ _ _ hk,kept _ _ _ hk]
  interval_cases k <;> simp

private def branch (cap k : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (keepRow (ref cap [1] lo) k) hi) 6).testBit q

private theorem split (cap : ℕ) (lo hi : List ℕ) (q : ℕ) (bound : q≤cap) :
    (lookup (ref cap [1] (hi++lo)) 6).testBit q =
      (branch cap 0 lo hi q || branch cap 1 lo hi q || branch cap 2 lo hi q ||
        branch cap 3 lo hi q || branch cap 4 lo hi q || branch cap 5 lo hi q || branch cap 6 lo hi q) := by
  rw [ref_append]
  have agree := ref_congr cap (projected (ref cap [1] lo)) (ref cap [1] lo) hi
    (projected_eq _) 6 (by decide)
  rw [← agree]
  simp only [projected,ref_merge _ _ _ _ 6 (by decide) q bound,branch] <;> ac_rfl

end R87RankSplit
namespace HighBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount
open FourthExchange FourthExchange.Numeric

private abbrev rank : ℕ := 4
private abbrev ceiling : ℕ := 1023934463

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

private def lowWeights : List ℕ := [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]
private def modelMask : ℕ := 0x52dc2b2601fe9aa39143fb31c09f45ba338268c73251b618721bf3f90a4e402574a18bdf5c140bbbaf7e2d73b81e4470e2df3e25e54e8c77b67d98b9e4c721e0bc76ec547663a73324bc56c22ffa29d0e65981dd47063cd2485111fec64ec6d1411e34aaf6ed92b1b15a50af507411f4cd3bd47db0d65bae6ed73d67b07cc165adca03fe312f0013c598e33205077fd0ade2ef720403ef5da5e811503cc7defb673c4ca8c0d43e230051965c76e8c93b0ccb24d08bba4624b70120b53b857c10f405ed76fc9a638a0f8ebe5bbec9a6518702da4b9161a920162974b7f3b969b23f53921ba864cdcc22bff9a32c87b7ac8b54e0b6e087843cbd39ce986603194f4def04d5ff89e2d6d62e837448067993447fe9017388ba413b9c8edf07e1f3454aef5a651dec9ba6f270e832f3cef2aa36a772e8928e8ba2e1cc96e587ffdfd14e0c04de7892a0ff16107623f79e70441652ccddee7f05368a0269875a338c3884a97c82f1c7da55e4e092ea9f0ce60ad3d7b2a5382ae448c90cc0a8664139454cf3661c23f0319558ec27cbbfe29d6fe2f754174938f4798e19f09b403f2049964c2c70f218898355d0c69354ae8ec2c090a7103bff9826b6446f29bd1f619705202ee72cb200ddfdcf7b0a21d7258d8464573b23ce73cdf0e698b8af226b3ff39b9fc126d4d93be598058816ee1729c0aaeec10c127c920f52f31729e36579dab4e383c47e3be19e19a2b273649b2e5137e2032430efcf16fd18461889e6e6562cf574e277c931901480ca342fcc0d59621eb8a607be5bea1c7ec9f396f9b3453326a8e69cb1b76379d6f29e9304c9c404fb87a6a1085c5f24d3bb1108dbc0bf85acd48579e6106f89635914e532a82f2290ed79ac49b21c745712039a6dcd2fc11463c3f974389ba008857c4eb0e6d0724f01c0887f5c8d84b481bd1acca377d0b64af92e1a7ed47a1a34ed0ade7d9baf9630c9665b031dc56aedbf890809a86663a723e7594b4e3580bdf2bef60377cd156c8ae347d5b54ce94c7d8f295d85466f3e45ba2a7811c15e1954fe862965781ae959678ef1c6adf8ead976b17747e93fcf3f0d76d9ae4294b018c9882573546188740ad13849f34958ac887d8b36cb7cc9042a73ba96eef3a63d340f33261e433ee3c076e37511aee2ae2c12c750177b3753b8a5511721f6d0712bc952bcdaa33fe00933f6b38938f0d926d4757bac406e583305e7c5f9fd2aa228b49ca1525f1c2606be26e0e9358593e4de32ecf827ec5276dcddb2cb056ce2fa76c0440dd9c703e916a9ca9ceaf9c9ce2b65839b52e86fccb97d036ebe8e8fb96f7871086adaf9b987d7a45bd6d2639e74862b17b9272ed0934607d56cdf04316e514d50685e3fffd3aeb5fa4b499b968466502a8070c0e72ea861fb98a8a5abf6bfe27ea588358935444d39f173226d09978ba674e394c7f4718f19738dc3a4f4e15ac569fd6331a1527b8742b67df396dd47d5374f3afca40cd3f94332772d4b7572e9f6655054d95a6306f214cc1f8ccde47d9320fc9b6e0a7c661939cac3c339e9c015ea19da0ae1cf79e62c1325bb46e413cfb69f317de77f7b6364d598ee7ffb48734174b20ced9f0fcab661467b0188009c070054c9d54cf072edf42394f23e79b464c0e9925014fcdc327537627971d77fc4bebbd5d857cfeba1a04d9286c537d7f88404ed1260d2aee91eba72735d3783a493c5789dfef4cc2c5194ae8e72cb9237d57f35227b1e6ec7aae1ba91df0dd288721713faf575736d795c64dc664b37bfb8db868ca494b10cd2cd106f8fb8f9934a2bf8f619f11ee34258aed5655c6b56339cdc024b495708fbc3e997fa6f8d2ea6f03dce35ead1f73e4b1bef8625165781afdfecdd93ee5982713bc873e130e9a66c6d7bde483f8fd35ec994cedbb164e11299628f5412fd545bc36dbe268baeec4bab5109f6f28f33e29db3dc7b6c7d0b0becc513c912708b5b4372e3ba59c7d4c63c99b177eadb52f9a88e78ed76dabe4d9e88bbced82cb0930ea6d63a248ceff937f47ea904deda85db92922d9c5fdc3657149f3669f170cdfb61ce3264092bcd273739d77c05dd424b3d90953b77632bc0fb6448712275b9369e30720f2dae98e3efc14d31b29c51e02703f5c7ec3be325cf69cbb05fb796fd39d84e050623125cb8c09a41197ed23f894a41d1ba4e670e7c9927d8af95bf7aa6e5a7f8a3b04b180a4d41bf5c595b26ef1fad1a379cd34a1c03cacdb5b8b3a7b88b01ef8370c99a5fce7243c0362efea7249ab1adb9a65c57689949dc1653267f7648c2c07fdd960e9b4e43ca8f531d2ed1236ae7afc8ee1140b97bfcd1af29751e978b8f52ee53b99886f9338c21ee1f463852c750498ce12785e9ba1666e1c099335ccb2e35d37de8d356d2a23fdc1ae4cc76391a8fe65f015192dac9b2c7fc310305a36ece768ccdfe651ed1fd387d6cff777c43ce3fd66783b2fd8b72ee3d6539938db5c7ebb1d244e327c7b94bd89d276f365df4e0e67ebc084328f52ef91f6911db50c6417b0c4b5759e51789d328fcc261b623a4d08749d120c5d67c3c5070bb7ae3bdcb866b150cd9160494300e5d38d93a319a15caa4ef5cd00c9ba1ecb52971cb9254f50bca728dacaa3f09cb1471f281fab3724568d60b7c7e0baaa2e306d3ca4ef7fc0f6c91c599666e334e707b38fab4685835c7f64133ab20d6764d854f8a0bfe038ff735d45f45b4f160bf7e0e6f82a73a25cdad65133a61a8d674c7664badfed4bd18bb320ccf13ef1487417326c98290f104d3a77066c835611e2bdc01962aaf4de3a31d6eff461dbe808a604e6687f5db311f021bdd545825bee21a374575e5a2ae9ed09961c45ec93e21e0398045ea4f1fa090efb2418bb8a8c877e77b651d80d568eacc7f970e149f40fd7294414576bff579e2b463d738444c6462212e5fcfebe5153fc7835b86f6471155996767a92198e384ecd326c1565ecff37618ab658db6c6649580da1fae821be333f05d31f15174afef7d29c310468069e53ec79559e6516ffdd1c471695ffa9b37c586466f7f47c1e62da77719e1aca3bd23d317d2c4a2c3223340d9ca67b3151785f5cfd82708f2c008a3aff3c20db47ed109737c2e66dd36e43da2d6a993c89633ed962d43fa521cae66a0fa0b53ff6cda3763ea37ed97566cbafe90d34943b76e7a1f6e1d7d072012b16457d27eeb13ae97761a3cd920d9fee6da83ecc9e2ac6952dd4fa5c3f95c5bf34d8835bfb65e5475c65c9bbe3604a61c08a0cc6cfcebf4964817450f3ad5287a58b4f76ebbcd76d4c5778fe8dd161b33616f1d45df13ce33fba4b0fa61990e92d12547783e7d243f303614b8afb95f0a259730f6bfb5d31f7ffda6a4c914212399a7fa72c5f8754e692ead6f698d3c2843661941fb7d1d662fa9ea06d67af69a5312b0ed1b49cf7f64abb3c199330016922d2b4045e620d57416fada4fe84785b2270c8102e6b77cc8a16e4b373d1806fe110f61c0606fe94134ebbd23f0be8d27c541c6644b2ef474a25d921d1cb2ef3c0138d3c3d8ede0211e3609f4395afb4f8d508e7906ccc9bdc925f3e9baf52d326e445abdc6a65e73eedb9ecabaca461e3b4eb9a63dddc6dbbf38cc53a4ba37a1cea675c8e6d4d9ee7783f3f7d134cbf6a0d22ce0d3826a938c595f7915856309f77a14b193a5f66ecb14496e5822af3754bf335586c6f2cb1a797679e3705b82a9c5f27ed8b16a0a3531b1bf67e7bc72a763c95df6e52e4898066a1bde7e53344d52745d497f29799ef69b34de0f59547eeddeadee787a740be599465a7129394824498b7b89336586f65f38fe4c8b6bbe7f5a62f53eed162cf7d6be6142021f565dc3ee239a954ebde3496f1b28f6413a2e79578c5b8762b69bacda60e2077737e6161c619cf9b825e12267f708e3fa7260be5694cc9efb2b68c7f13b1ed34ed9b274e3d66fd69f4d7ee24f21c6d87bc67991601b28be457a3e1922225dc592e323b89b2ee3c720909d658923c980e5e810e8ff322cc71c2da220c8f77aefc8468d92ac48e30c416ed4c6ddae50036074f5a8b26b391e8813d8afd9b4bdc6c9f2f277c9e0855df717ab041da31ab11df2aaf0c0b4370837b028b2d1a3dcd28b4678c09a455a67843aa24cfe1479b022fb9782bb15351013dc7e8024d91b6984fa2875318710218dbfbe598f46f13758b8bf5cdb614fcb3f7ef06a99bc7f0556248b6ae3920c41fc7e50b6e0c5afd11e0fc08f72c1d7add159a04c50daddd109bc2633c373e8986390235e68e74e0c93badb87e90613bdbb76c5ba76d2609204c66e433c7cb992e268cbbb1e249803cbf5c91bcd736f874aa397f8c591601ab0aecd8d6bf1d72ce624e2aa34ce406e4c3261f785c670232e1be4b9f74843a5e454fc6dc8231cbfafc5f125394544e23ab17e89dd5914ffbb83588eb877e330c671c08e53ee10a22499eee87305609af0c1d3619b1366edb37c00365c866f41a0b74f9c66d923e7f0ca20f993689e8d6cfa12ff12ff9ee9ac1cc2143dcac1e110aaf7475aa663a9b1eff466a091171cc99355012cf0018bae113bb8c39ce76807013fc11325c3223fd7976671fc8cf507488b92f29460cc3864327f9c8972e4c135d0c140600a659c188920617a335ba4cb206b52988519623b364498a0cd8da63d5b160abb1e41dc9dc84ca2c777eefd04122bf2ff71f8a7c8393e19767ff756933e4cd1bf986f3b47836fe50b671e5924bde465a382ad0f39ad8a3ceb14cd8c32e77b4a9ca1ae7ea09234df1a9cfd6d9d79d2efb309f9b12de546c06be189424c81521af3c509632305cc7886466de531539c676d2baa2c81ac6bbf24159e1fcaa816c8320e88c2e03e6678733ebc8270d1ab645f33d19b6564c4753312742dde771b31ef1349f0b2739a18f342c2b364163ecb3555952a2995d264d9e55b644455de62cab9e6ec668f798bbeef944b832699b69165d37649a308487f96c99455552c5438618c5fa4a2b36d4c01cba41e710f338ff7351799f0cbf664d6b5afd09e88911f3f1a4085abb1ed99d95c27c511716a4bf8539da55220d998fb3bf31f48aa2c4ac73c46cce2d9b7c71900e9b81b4d1f86f7ef2731ebb0ca8f62c47c0b90c3eabd61199b17f6ff7f8d9a2285b5671123aca34c76c32419c06bc6f261826b447e64eb491acde690fd33380dd9ca8e37f49ddc88a14a3f519be2d36b4f3316dd5f861132d5eb86138ab02f9d7ce426e6fb3396bc923e4b06cba9ece64f76919b148b3bcbbdf7c9359beba203934d36f4107e2ab2ec23b66be21b15c854e5aa42b9adf2cf366a19b78ee30d56a37eaf0624cbd2528ce27e93525c492f1c7e7681bd4ec93d6f5f75081ae60671373d4a406dcc57c4b9138ba4b5853345df474c275e30ba824fbfe698b97dca92390b632cda2cc66cfc85f26e3be75b7d3bd4cdd638eb52d536e1d150444f23ac39b08b6ba757e336abd478eee1069a932799a3809508f48e964513fd8b0ae68b61271bc544b5f72988f26cf76615125388bda43923389105f0f730121a089e93a57e6007cca586539e089dffc0ee26f51e62bf2cdfbf7240d1c4f03221ea3a3637e966a073ad1aef4aaf1047fe6dc3d26fe49566eb31edbac34826f71b9ff2c5f87ce9236e7cc5acf0770c3b1cfa5ebef18548f87c6f3353c50c54cc3cbb999f82e98d62dbf86408797d75b38dc3de5a293bf8bd266c264a9a959c77b31cf9a4d9fe9469139e9e74668dd08038e7142d36419e8c50ae39e121986bb3ae5fe35aab9262b3debb8479c5ea2357220b94e23995b7622832f1b433dabc375cf1791f42bc36d7e3e274d81c62ce923584b5945d76ddd19cc4fbeccad72eeb50e5b933f50ae4be9376ffd375a9c92dc7b9b5de37743ef3b64cba48530fdf8c71df10ed4f8ee6d96f6f63f7f591b0401337be35fc68f778bd414cab004c9326d78ff307997f4db8e704372a4197546b21714e718079f8acf904c8e66853a225e156ed9726431906587b21f9182d8426dbab08e1461b752279f923d48b876cf7102a42283dbd708a72650d5036bb8a6d5a13f59319612560c27502ccf36e14f7ad959aadec6e6de7cbcefc6659bbbe21e4ef428a6df71accb5643b557b8232666df9ced25f13e99acf8d34d51feecd0a40f2ba3aff04c8638bfddb3c099bf5d1e11fb9aa2551362bca98cdaf576c0c24bfbe2f7023fc884efef6221001b08e50251864afacf7bea11609838ac0541bcc5966c4206afcf6d5b38a799b16c127a13af13eddd4ff87e718f8db2fff0cd8ab6bb879601f13bd5d864c67fa49dfb24d172f9f9da6e0fd60d9d755797601dd39e88976ccd261bf2766e6166c951f79a06ec3943d4d3a38a82541b1595fe5458ffb050f37619d34b29f12fedb956650fc6fc8f2438bddc29ef749878afb030a2f28ffd100cff9248184df48b906c82344f37f91c41dcd4e7e53ba039eb991ad67d9778cada5e0bf0b559bb2e3f6280ecafd879a5a8ba16836dbfed1f2a740e6c016760c5b0649938617f8c3a2db6439b2df104421163767917ce198e7d4b2b590eaca959335ba373e9ad0bdbaad371857ccfee4fcc79f918328cd85b1966deb50c91db269ddc75cf1269b18cc60ae309db80664fe8778564891066093d980dc308c36718035c651432573c110c6f664c0b94d6948c830f98d4fb549f6f9240acd36c27bbda88d4f6003659fc9cf63c34883dc4b847c9ab0f8ad886b179e8c01c62e74cf41dd0cb1ceb2c81b304d176e33df1f4895a4ca262b894f866a020ed76a8eeeb6e530f6edea6d6c3ebb53a368d4f6706f1cc50c73fed226c9054f1c81bb1b89be43575b59154b5b228b7ac9cd8211443e29cabc6323384d1a0c2d3f643995504f84244e3f891d7d1a4967cd1c260f7788d191a1e1372316204d6acbbcbbee4cc65c05d19f0cb9469e53d015d33c7346f186edf3a811461f73de7b7ea3785c315d787a48ff8afad2e8134b2ad38636a2e8ca988ada4b15a9b92699162f4c02edfdc27799a91fbac6169f3ecf96e44e20a3d723068ba59412277cdf648506508f86a74400f598b52d338d6b6806ec82622f5ceaddafae0c83bf1abe84faa1e3fbf1c9ab458e97474de206544614abdc43fe72c439f7d8fba76a5bd4ac7e7597948798fe46546e5cfb4ddd74378a3639f66f672c10999cc7fb73e1fb4ed6623e52233eeac624bf28cf8f7a816363afc9170afe234dbb50cac4437a714959c7ec33569cf91c45ba3c9faa0582a1869bbfdcd1065cd2bce49f9ecfa88496813eabf179d3343093c28694aacd78f758970b6af76c2db6281731f08f26addb754c4b403fd02e5889455e7ec96f701f70068cbc059d26acc24770dd98e912231318bf15f9f41ba8dde07f53927e1d87faee664dd991aff94329d7c6e312930fee9818b86f94b8abb1d746315a79e7dfa68c35cdd3f7cef76b79d23d9992d987ae721d40479035ebe5c983a40f733d509505ebfb7ca2c986fd26ec7b066f8aff159feabf2b6e853532fcb4cfc1911cf30ca4da3ca19bfbdd817645f3dd98434ebce7fec33e62fa36cae4c53bbf540fb5ac588ff14b2e209f175b70e1cced04fba658db95d81271e11a22adffc7ee3b0c48af8ad23ca9d38db9d7b9c6ba3ec92a2625b3b415a3445316a7b641fa1879f8f34698229e5e87eb736095b64fed19a6ed074e37422a8f2d03faaaf85a62d2bd35f4bcd57e27a0b3a4ee2fa8a0931b84625d945b6ba5e287c1b29d9b5e65ee28d3bfe0ceb2040e79f659a6b5630aad0720dd3230b9795d824e56e3bf7d892ae89a096873b65d92145b031c7d037cd384e29ae6361f6bf8f72cc02817605e249083ab97d1eb3e63bca9afd9c7ec335199e7b345b8420b90d49d636570bead8dbe1b25ea3f9e0cbe3af40a3078e2c60921b42efb8ceb54205711655ef3d099ef4e7f7f611abc5d965a681b445bf36ec1b78acb8aa6fb21c9aa3fc43c77cb3f6edc05b8b83a6679a2e7c3434552f2f6b9448bb68de3f7018d3b399fc4e4314f98566cf80e0d378ee8c2620d89609e9b2427a52c18da86d967070936d4ad10cb0647cf774c7b13be1fb79c5a0e9a8e7acc83b5b9505e09134e21b936d23a10b713a32de1c8a74d9c44d099a798117e9aa4df0fa0f789d72cfbe61831dc97c65779bf74d925e2b523aafd229a85c1bb25c44fe52aafb8bfa5a396d99204fa5483abd8bb9f74ced5f9e68098ddc234ab5939c3ff77b9118d3074cd36841ecf06f98ec881ead9b6e5f6bb361d74ffb13e3bc1e06d9471a301f91798a92579944176b7973b78c396cd977eeb4a6a3e71efb123dddde57df1576b1b2ee25fa11addf0fea3b431fdfcbd45f10eaf4ea2bf253838a08629151602f2f5c519e44d6801c9968bb40e39c782620340d958d10f97e60999fd60b2ed7befc98d7e6b393b2f13e46f6729d84179d3c475c9dc5f1ce70d18389ce96e9d3b49b13ac0ef2bdd9418d1b8e34a9b7c6c9c7037025ab9001cb834bc32599888e49970ecc54a0c9a4370d47f9e4f63a1bb5f4752b5aa2798ae8c4fb6fee1418409f088144a60f5b6813f00fc0f39270044dd01ec39f5b839b68da1e44c1728e85e7303df01df47cf43b265fda3debe3498550a1fa16c8a2885fdae15435cc9015eca79198f17c05ff78dab098baed6719afdc921aa9e203dc9a4159907ddf39ea6f216571ac65da30f3c3ae4bda446b1907882d8acc727896bdfb6a32443570cd0a653aa5ed282ffc7d2740827aa8f6374b536ee62e4f754290cd6149b3711fcce505eb76c397d8404c36c5bc67dc6dc2bbf9596b5e5979cebdcfe6c7c4f4b3508b0aa6aa52cf34824d99220cb27e601962e09e419d4de0f5a286c80639daf4dde8a405f34215b22ca4a472a12534db6ec2a1219e3e406e06ecc4acaf11c74f8b3c5afe7921fb26c8b04749cb0cc2724c48ea719366d04e685e87e80353c793ca118dbffb6122c5b06ea9f407bb1021d84cdbf424939d1266252c7e61ea65ebcc879ebba75d439e3ac0eb37502b4d77e31d2106fc1f30f2c304469365c465931e033e9f3affeb4c133b71751364fd17849ca574ab85c49635984b1803456e1ee3a41b764debfb808966c5096e463d03dc4ac449a32c35925cbdab5e1f750f3460890d8fb22e4c871639a121549c13cdbb259471500b9b2e885e4981e0dd8e55873833bae2fa52875a49c6189e2dfea41edf25843e756a99aeb225027d2b9889c57cde3cc6c9bb27d3734cfb3e05e7f319094adca956b650209baa3a5f0a31d9782f067ac9971aabe207fba74c89be54678c7b9e67e9b2e19790cee7417adf5e5bc0601b82f985f2dcc09e8a133bbf0e2a65c602e614e2467930162707ffa1bc4bf4e8ca7807e2d4c9e7ab90b524d876e6bfa124de17eeba72bf28dbac502bc791cfd70f334c76430022e7766185e90a9b625e0b4598683478af72c8fcecdee2aa6e355dc2d745e28d8d9f72ebb9869132c0b09361858c6fd303b66572793525c09b555b8b56218a008737e669b9cd417fc8929d5925be4582601b8d91a662673b548932df887adcb2293aeb127d82056f1b773af2c3bb9fd971d2fb47bf4652b9a5aa55abcd6f186e00e006f17333c35e0a0d1e64fde3c708638e93ce8f82d2a2a2b3e5f360be77cff165c8fab6c4ad15ed77d3845f301c6ccc96e67cc3ac75c31dc11f3dc24a07a4bfe3c8a6c3eb937c9d84c41672ec9643b2ea069e3698d54a1da570559a66f61083284206710154110734422cf48b410c9044f53e279be7ae32e4c983feacae1860142f8f36f5671a08bba4e9e238c91e71ce8fc339bfcda06ee2cd9a18c7def966bf515c468ab3448924de988e775a126d18751520d588904e5c378d915e388304e5ab35ce3a25f60bfc3df78e812d2bdc4a2e33742e916d70a8a7642707f7a771af99be20603cb744594d6c0eb165e066dc9e2e3f3d3486bc640137e519d698e2774dd97ddf0a216ba8ea4ed0ef471872449254c5a1291aaf6278238f74bcd1b578372fcc4f26f514455b900b1af2a792070534c44ee3b82f2b41c4a4dcc8f96acd827cbb8178463ce09379cd31e59c398aba5674555f2bd4ed263f37c4532c891673f2c3a45fd0d4336161a4b04f5907391068517b3a001225b7a7da3623d41bd3db33413a210f25e71da35401a7dc25daae4efe7d7da75180fae5e943718bf9d3e70bc6b71abdb65efa4cfe8768d2f6dec92ce2957beffe690855a621220955056f4d7664366ca85c82749774750b36a69b1585c9a688aa0874065230ee49c35d6b5ef4c799c13b9646f8528ed39869fffa3eb82addb5fddd57ff41e2bf318e1efd366bb72d818bfa6bc164f1fc998038c6fb267b9837c303acc2f342c96938bb875cedca7f967340dbf21634de2eab2cf9e53c8a0f66ab006b91e4c139429d87102f36fc8304f519c9193163e970d4a05722b50ee3e08ab11b71cdf8e0e875671d355ee22c68af6848e2fc877cbb85f9055972cda094cde347fb9b168b711e18b1cd99921d53e293c8b4e6dfb1af9dcb09fb22b82bfc99867e772afc8958c3832c188a5c4ad3b649ae59d2afffe97ac7d527683bf41a5d52cfa66babcfe292c210532c8a138439213d0392a38a640bca6060dc7748fbc59343481b8568fa26795473db0464c9c66fa826adb2e734de6a649936d8b37910337ccbe7e4928c5409b0a43094518e6a1d512269a1f4c9a26bc77ef21922c13841ff250140d36efa44fa2c5ae9ac3ff7026c3c33c4306f22a90e3ecbaee59c75b1b8a27413bc1883051f12cccb0ccfd674d791e36da1a5c05310921746b765719c5f8573ce209394858ba24faf75a99429ca308fd85b47d426dbbfcde8cac8a52dfb5a70f502541eead82f4141e3ca880656562a3909124e85634f419b56bfa3099111e076790b9113c9224ec430b8afcafd51935034f955f0256db609fa0e5cc12360ca133f4321659c7e39c3e54346bc816695ebb4adeaffc330a3c820c656b6c87d3120e30d3fd9fced1c6485259d28c3a803377cc542e3582209b8a6806d1f2103fb39f35046739bdbd041b2da892b6a93a6f568366ec90d61b91bcc294540e720bb849dd290c65b2add1ff9b54b819860267d3137f18d34e6c8c9562049ed2db6194281a4c753aa111718ed37bfc93ccf9aa41450b360f866f57b70f5cc51fd4917b33f4408ea76eb3551c940002f392d59e5346edc1d89644fb2b4e90cc0442374ebe49ca3d7a9712441b969e27da1825efc7e1b6ffba8797fc0ad837c4396822e620b892d0c89201db4d84d4577898c43aa3e563d5d9bb540a9b3fc421fc9dc435ad5b05d90121b3c0dd1c36c532611aebce58e87ca5828987ecdffc73d5eacfdcf63c31d76ae92737934cd497e31f19c52d0bc54780393f2ffe07fdf796abb84bdb5ea964996be96e9c4dd53ab415bdb71cc4c4127f3b305c59467981f0d1a2509bdb4fbae6ac292ac3732fad3181bf9b70c80445af883e4dba4e55fe6984c51b2ca605156e7825c5eb9164e1c5a9e2af530d35cf026a7801c5eac5259986fd87c8e3ae54e49e1b6c37e51cef081ee25c5bb3cb0a634f0672c3d24c500aa72b3d38aa1545a921bd04e33433ac1b2e0fd5261adb3651cbf30b9d3f1a01abe12b8ed5a4b16cb377b4a1cca6ca9c7fdf3c5f979d3ddd747cd7c3492dfa7652372e1ce04c2066c1570fee216f4908f98f1c6771b6fe02ab6ec27ae59a09e6b3c0dc3b757b511470296c83e68dbc71860fa551c1cf79c2cfd0b0f1d71c258114cb6a2b843be7b1d6121f08e8ba3bdf08359a97af8abfac77e1648b52ad872a40b110ddb865d3afd97f136c495eb8cfaef1e119551370b9d04e5553f7314a3c8764c8b88a8c29be5dd2c8df6f5c62c2eaae06c9fe6cbe3e74b9c263d84255c3ce98742215b363c1985680c32a1bb05e0709b5192e0f933041f002bc63429dfe49fb0a2976b1849843437f658804ce2fd35e99536ec099975dea24cc3dd1a3d2aefc24d9af449377b57a49846144d552ea0f6d737f6c7d8728bd94ef9873f3ea5981182e68577fd16b07e79bab0b4ab00ef26e21a504e6fa0d84b68ddf27c13814e9a1be8b030cb8e6f24c3857cb7efe14dcb7fb996a322d7fa42439de855947ed1e8458ff0359b1784100e4f63c690de48e80dac979e933e432d058350f8eee8d10ba5bf73e97a27f7afecfb23cf3be490a625de5864cf067cb32db942f79928e433f49a4f06075901198b65c676240f8bb687522cfb82b1fe96621830cb87770ab127000249a9ef1b92dced1f73ef3945d315023c0c0aa11f7921f2534fadcf5164d9b847ce71ddc9bf3d6c2f551417ac414452b167a9f51ae7ca393100df861b0ed4f4bd9a67907a39c82549c6d6f05e179e8461c731d9290e1e0fbceb0faf55936bc136fe6c6d266013ced0ea49ca80549b66ad262d0976d430816c52a75c8b443557b2a9f40ed83647eacd0a3b8761d394d81225d1811f49f4ac816776a9ba697b7403d9298cddb439fba680bda55ba16fc624f7d6f51342da5cd678317bdc96cf73755ed9e87ce8b3925ed374ed9302bd142de98e15ca58441dec1b333fac8f0ccbbc9c9848b2ff7045b0c88fe28b58075c2947fc13c4bfcbac7d05670cfc4d45f72e83262b530343e07dbcffa35a430d1f9560030b1e2a349c876c1e09231c6545ca371eb3e6bbbb3bd5b354ca18e7722264dfa62ce4c18396126aca3bcb11f61a51a779537c8be600db7bf48d60cc3b781d2ffce3e206c33350230c3c3bb5ddca4eca365d9496e4f963a29966d6aadb619924f8346b931b1e09d72dfa36be1877e5bdfe8532c928e61ff73a6863d47f97f47ba179de52cc79f76cd27d5c75b24a5826a2639a5df1c4d9c347fac6d92f18fe887cc98a661cb385cf580cbbbff3b6add2760a8534ed98f79551a31bb30434abd055b09a4fd16c5b104d89ea1a352477de26d5de4188bbc18bbbdc70a3d4636ab75394cbce2c57f2788cab3d3ad739518f40ba2bf99670c002e29da3723926ef3e4d4d5318ac0b4fd1faa75c620650f60af3835f69d2f1cd72ec23f3c3f482e5227413449dd2ac2496b44dfaac1843a8b3cf2c799201938ec85f206588f0db376a87c613598568db0cdbd347e57263cc392e09e6579be17047d2eee06c4f356ebcf2e693b66c95cf3f1fa66d92f5df36339cb84fb576fabf20afe0e6758e64db80777ed2d9c9bb0531fe09b29f06134183baeec9712fb2a644edd2f4b33dd715686841657b35cf273335f1163db61f00bf32da9c1a49569dd3a400551b71ad8ccd103885d8a49cd14ed7725ba24349c224db17e74c0622fc19cec581243ff05842c942896340507c97976b5a47a4d167a3cb1ad0c464de1f41b48e0d7f73b69fc85362cc82adba8fb21eca229f82dfb7510c0bf27edd0572a931ba9d18c511221afa164dd327e3ba55f69060e6f515b969c6717abcdd2e939e20fe90c13e0767f9aa6f166e30179dccb866477671f49e81b9bbc0b71fe4a992fb31f5b694c7cfa79e1db514cf9c19f138c4aab6d9530cac013de806805d9c450d1c038970a6544e90be479dca32d807985605a7fa37842dc6e467e5b97f080828fbaaf15582adabb1e794314a7dd4cad002b9fd7b6da964c82c274f31c4739f5aa9c6b4af4ca5d03489d4c1ca73b2383f89e982e1bb1e8eeb54c71132eb9afd6f43eccbae1e9b3416ff3cc5106dda3372f9e2143b17692b20f93e217f18694865e63bab8cb7dbebe71f38786d4330a3c1968ff52266f25dfeeaed7846147602fa4f79660973d4efbe5ef0afe5def4ca7521584e24e9d240f370e908f26f69d28fb24f14459e14946c413f5cc0424fcdfdad18241aef85919f20389c7187616fad0845d7270db52f4bb72cd1c2457f7ecf977952b946ccb71173cceef3393e86484c812caa35b3c5f0461f5a19f1b5ccc1f6712f481806f61d03a08c86cc37d908383b8291bc3a08e4f9db9c68d30d142c2b8e388c9374c491268d81cb71325cbf013557f4c7bab38f18b18252cd61f6d178b45c9e0c4b4f5a4dfb50b828e68175364fbe54c13f1dd0efc6796798ba2e9ed79313a6b4c56ee812648b31878550341f320772d3189e6eb5ac28c116111a868c101265575c4cfc2930933c18204d0c7b3ee5a66ea1022f527e69540af615e09971162db5ac8d056ea3905d9fb84406e6dbb080838c1ec8d448b324fb3c0c980e829837a11cdd0ae7882191ba9922e807cc2ba8900e39edac983360d7426d9365aca2637ebf270929fc92e238c23c6bbd7019942a8e63847ab34d7807929390f4bea6f0145c5fb69c361e66407c7d3bf8815b6faf1d2ac0330dbd27826ba6dcd91ccd7e006f93b35da666314830b21e5ad98c4736bdc67754583904902d84ad3738f18e455541a927d40c3a4f3d3b7081133e68aea1c0046e7a61ea0e55ac070d9f478407d2634e1388936703754918863cc1130a83184d53514b3d269038727b366c997660439d6b0fa44f1baaca738cedb5a7f1cd5bf91c64ce81b87d969ebf649a92ec47655ccbd87ece5c270af2cdbdccaba118313dd5c270e6a775782a6f4559a519225f87f502c5067897394ab49f39a16ffb320d6866d1cb0938004e9d17390d250e03c37ed7d2ec933f6c9cb3c1d17d49a60199074ef12641bf8c8abb743ebce6bc63d437725fd8250992a6d937a6f45e6f66d2d43ff97ac397f3cb617ad874917851fac72958b61fb36a2494b001daa5c3f7ab503277f8b0f1d290b19e9ced96b00d6d6656fd8204c6287af75fb498422437f3f0a7db3aef2d48503bd5ec8fba840d147ba272b9084fa4f42afb6555bbb0f71a04ee8f40d0ee0cbb8551116091c9d611fba21a65dcd4b32e11b67f7852defa7c45f343ecbfb2e2236c986787144c7d23324cab640fbb2ead740f1dbe08fcef49de20b4e91bef9ce2c8694c2dca3497cd5dd05883b41d5ce967f4720b003baefef659f302ebd954ef8e314b16dc51433cc4be76c74249b34d6f3bf419b3478ce6f37a9ab0bbd4e992c51138398c71fe9b801cf0af3d3236aad06459fe319b2864f9776cbf05c84d26e588519d23e40aa32e48a20383b5f9d6bb67be375d9144bce25771531797b56ddb8832b9572ff57789f3de2f0d1b8bba5cb80e02c8405e0667ee36f8480758ae90fcdbb04917559be7a99dab12d9fa180e3f479ea7ccba23d503e2dddb255a1c7e21ebacc90507d91dfbe3df46fb0778f16c196c68f52f6994e2c33b63a5ba203c62ee01b27ba7c997365dccd84e0972d91a8f74dcc704382ceb7f139d00f59a02065d241c93476cc20ad59e79cde3c6459184e67eca2189943a9db3917085f2eb08818550c01dfbaf2b7196c71b144034a319b76265ba2073e709c69ded07324db4649b3cdc538e568b1750fa9d65c0b03502ec9e2bdd629738328d8d93c365961646f175d5b0fec1644a3c9395a7e0455a5be019d0500b6b1957b80052355bf0ef92609c0923d5bb6fd9a78bd9555a9eb2cdf725c51387fba5374f8670b4ee1717d012e07d0e1d8bd99d1b372309d30f7cade169ce82c631dcb9fc661193888fbe5d806cd143fbe5f02ac8e8ad119f0c928691ba1871ea638f075944b7e75aa8938fe42ae57e4d36cadcbba66dfbc498e6bf60846c1d2b431271be30d8c5eabf50b38ea0d6b8331e3bda314f13cd480da66520a4f8475ceb08265b0f07a3e5cd0537d203f6499273b13175e22eeeb327ec6fc33061381b446003214398f55b0e87ff90c8ddfa0a6193649b20cb1988c73aa439f7df415b02f116ff5f94cd976208f8f2c9f3569aeebfd846474fb63f3efd9f1c61a989cb2992d013e124472a748b7150e4fd80dfce5501cc5366e8c56f0b5769457f2482b19c4d93b4cb967c553e6e593a6fde6f31ff92f6d5e614aeedd1c45648e4e60b661ef60ea4139c9cd8359636898dfc8b42651a3d46bda0e7bb1f245726ecb93f8e40e95e73a5c5160676df39a139409b22635f7aa4586e50e3249f0ce8660b775999db84f4aef1cc8ef6e4f23409a7bd613cf15d9dffd63d4bd9e4cc9f27ebcf24e3d81caf34731d730ee93406c9344dcfe7d3e57ffc9de3f993ed7995f62ba6748b7ed6665823eb4f0cf80c0d57c9540469c292710ba5deeb756a57c64def8e971219aede664e1c59ad5709a227d00d4eb37e4aee4f27c82e730770cc9b4efdc7789ed02eca24e66a172ff078049613d0c928fab64aba01fd2e40cc092513e2ee16e505c72934cb4ef19816cebfe1dda264197763f797265edefc9f6fb93d64ce002f38f17c49761985344b9d1307dc18cef7a46fb7ec9085fc89297917608d126fc261b36107dedb260a96b5d4ffb6379ee48032465c9b0cdbc63022292b98f076d0122cf2fe05b53c8fde49e46a4b1a493b704a243647d3309ccf73689b9c9147d4e1181181b22442701db9cd46f406d0cf04c3b44974478ef8c0449237bfe6107c8974ad747cc3f96770b204eb144ad210c10f23c5b39ba00d49424f165124ee29daca997d4fda7ee96b46d8dfced96e2b7d01da0537b603cb5913db19bc47318e086b27c127dcdb1e5fa871c2d1e6e775d3108112f88230898dc71f01261e92adb23742f9e04dba64c8345fd5e9863de3373a84d0a774668b389cbc423b137800647431366fdb674dc438593b460cb623dde18c8bf4de8a0e3388ae28b5770ec4074c7938e9b707a07fb586319e29f64028e43c43bcf733e9f3f4d9b02f5660f02f3927b1e65db02ebca70f58beedf2bfefde934684d65db1655d4288d71063f974f683be4888ff4815b6d9c7b9199492e928e4f90cb479623ccf3cde0629661cf349f44d44039590e39cf1d7f47164b886700c96b1ddd06437caac1acc625300c5c06385819ce8bbc1dd32ade0bb7edf92488b40d140e109f24bc3398fe5ca334132cb0fecc3200cb25cae95f786b12dd3cb04f023fa5f12f58333af9a472cb315d7b930677c22c1926cdd30eef15328aba3fb377cc4acb46e0b468e50ff79d9bf719b6434266432fa930927811b5a1b8cb52ce8bcee7c5012fc4ffac758d2c6d1ef093696dfd33362b2e2cd5dcc7c5134dc366583681a52bf65fa645fcac2c8bfc1cd5b4df71f00522ec29609d032611ecbb8bd43f671ac7cc634bda81489d864817004a3bb45502a315114ea973ce86b10fc164e0f631ddbfa06f117c33b5db4fb0238a12cbaef89e506ecdbe365072b9898e46633df0b46780fa72c041be71a531331f24df347f99225b78c70cfc2479be35b16b49fb0de1082668c98009ecdf6e963ebb4a5da669774b1902d26c95b2b108ce351bb175c91e2294b17f37fd8d304b0b21aa5aff6c89aad3d07e4d0c26af178eaf85e2c92352df00ef4700cda08544f36c1da21acd16717131218c2d523465bfcbe6e911d3910793832e355b065c00729bfd3bbd968c61bdb9f08b5f0c05a1aea090637d3666e399505b01ff9a116147d226daf08fd8e89c9166e9ab2e517e22dc2082d5c0c21a4e054ebe3a81de7d89a3f0f1ba41fc7431af30db4d9dd926a5db6dc05fe35b13ab30c2d551c97edb2066e03a031c65bcf7cf58408a900278cc78d84b74ecb366ce79b17ca374d3a4ded461afa97faf5eee0377c19aff8acb990ded494bd42cfc2ad5c9bb7c11a33e58d0ff627cabbc0dc2ba56dc7bdd38344cb7934fa39c67b6e0a90ca78eb3695d7c5994bdac501ce5b8335f6713a81f65bc1244d81e600f4e9bde2c3ffb43986d23aab100d37e15ebbc496c65c6b297094e689d8bfa80a649d3247bc9306c22761d3e583a37c3df2b40597279172287de25ee37583be64833a2b25ef7750ab4ab18fbcd9b69d87286f9b82659ae61b361d817438e2f04db336d9b15bc5d2e59daf6062620aff3647117f5d233cd2f3692d5c1f63242d945aff3721c138298823502cfa06d5ff3fd379eb49ac3e90fb5a3c40eab64ff97668d7eb5b03938944aa5133431c1eda49021313b3da9220471feb2292441be7c77e96d2ab25c84d68ca27c0ad4150de5e0cb3a8956d70c5732fe318bc9c77420adfe808741830947dcb1a4932e1da13ecbe223935565ed104215a316ff6680a73cf34afd4efef3db47486b054af11a3de8e263fc518c0bb5eb571a69ad1656847fdb03c6fefc4f1c771cd0a31934992d0efd6616303e61dfbebb5c91045cd7e63f1409813e76fb7e51100690ac0552368deb26e9e31d5f6842eaa364296fd06bf39608b70997bc4204bcc5aa7e9dae151b2906fb0cc1ef8a7bfd6eef1eee0c46c5bc71ac01c965dbb043c832c578bb49d9ce131f44071a728606f59601b12c187ea70252b4307b3e6beb54c19e03e9aeea08334669030ddbcd8dcf97720feade34e79532dd892f6cca204e9b1d61ddc3ceb90ed81b5cff17b8e9887933a6529dbceeba779e928cb7e25f9b77b9993e4147596d8f25aa13ee1596df29773010c5ddfb65070bed00fe9420654a4b1ce077b26db816e205c6120131fb84c5b72db50f243bb2684d8184367a061888ac602e6d3701a75d26c4b0659f696641d33f11f33f9556c150a50ba46efab40ba83692538343e64cf128e9976be398385876f53afb5cb2d33d2d9ae908bbe2ea936618aec2e0b86ac91698b63db322cb2f9266338649c5d645d88c42ca2d4e32e5fc984e88efe691c04a4e4fe3e9630f234819abaf00c246a5673f8cca310a23491b39d123eca3f97e11471547c8f8d6a823d1769af9f889bc04e9fd85da1ac703837d2ccdbb80625cc82449d5ed8df19504795318ff4ff2628fa7a928ce261516d51203dc8c85777b269dc45af36279231353d0189f824fedcef1519156dbacd9d3429aa9308abf698035fcb296ded980f5c46e1fa2bdcd1ccead3468dc5fd6e9b46a9aaeda4fc31b3bdb8d6b5a18d480c1a67f6757db1976d730e555f3c0a0e6e17b0761a7be68525e302decd49736f9d80909e703fd3de18866413b7bfe0be44b1f5d5905c1276e6f08c35d30686e51495ed41e52741b8074b3ee27de98144baf8bbdb3ccdde6695678e9ddc41d647e49325695452f11f60e85f0afef76bd9d6d653b761364fc1b816ecb058e91c255c23f96e665042659bbc835e6065add67e85da7017b5abfe2f93bb7544790df33a356c16d96c01e88b24880de40412b40a33ef5b9799e168468bff63c2d5df70c65b99cdd887f2176bf117ec08b9266b34ee3367065aee25f247731703400c844cb3cf39247ce74062f994e1c37f05dbc36ea35f46274fe255bec976c0d2b1dc0feb2d1f56f4e6c9b1352b990c42983069b86bcd23b518cf88289754cb6bf79c63c3337cccb8c482e2f8d1377303a07d4b32c5a526fb5249f81bcc602bd48b3ddd0c5a4ad22c0c886b3bd7e919fa4ad726f935468834ffea23095be69e7896f796c5f71f7b57ed6a9cbdc793f58d72468142380350278ae87494efd4fda7c72705f9f5525ce274ceb3ef4152bed009fc3b7613daa0201672863bc49e06cfbaf7bad936d227e09b933f59d467c9f64e894d9347bc0298a87fd64ca1fb866e6310bd134b66d13f8b36f59e42cf9e5717f13d38f68cd9dca0464fed9324dc1e127c09715d08f4063c1d84dfbe60b509316804e747d48f23d8e8a1a701041ca64913600338542d3e141dfae669e00b493f0d97f685bf0730dfe65d1f60c90bc35270d517e2dc2264e163a2c3d63fe74e5bb0fd0cee615fb262dc42e0f41ac0351d701471cdc1929b537495abc8c3b612dbd2ec9867f1680d946a6668ea0f95fc4acab6318f7bad7cf253aeae49a61ee5b51af21dc3363247b295c8ef8c550598595a280b0249d8f8e52332a1b34fff224690fb18873f4b32238abc07d9a32b99afce2687c059e9ddf7ccb338c782c1cf0be45321cf5ee338a29d858ee6c15473be8a825933a0b885a953ef685304b63c25417bdb2cbec65dbab0b9dd22cf872431515da7036c8b627ec5ac7086b159be6453bf45489f7cbf272c98ad68ce2ad791a48ddeae9ec12a033415c9bb719aac4cb1f984ffeeee07cfdaaffc8feaeaab1c353b3e4eb32d1b8519fcdc57a000a0bf7b051789dc78cfd73a54102d616d2030bbf8d88af605341f28f14283764f087d60cf37c8b9700943034052cc4586e26f2917e3b4159b676de6ed9afe55c30634fb5afdb40f9ddeb75e5a2ed8976c5ff4ad9730de8ff84031038fe1275d354c778d04de67e99ff44d12e53f5bc68c7474924d6b130a5cd96d9ef43c86bce6e30e10e027acf299989d2a7da05591a0e4e8f9375b9478fddc7760bcccc86f4b3b8d1a679dfa56f18361de2623733fd41e2d459fc5886d3644d33c271cf9d8716586700be19624793f01625e4d997c4d94094e6aedeba01c46e9cc7b9e459a604dfa08feb01561a7f49096f14081e6bb484c809a6bf49b087a0d5b6e4fe25028de6bb97a6fd46865f8a5fbb3c54d97bedf83f9a111659ce8c9f190a0d76560bf4ce17311a9297ee8b21cf9a3fe4dbe1b9718e8cab15c7a4b4af24f59b3dfe1d6008096c554699fcee0fae35c0842f633075cedb43f9a2a4f03b2d97d4f4b720d7bee10d63666869c5f75a68c0a9c36060fd3605e08aaaa835adc02a0eb1722dae05475bf6d933e403ff2cdbbceb9326301f0cf51b242f74609d84d533bb1b0a50cf44fb2ad8e7dcdee748f7827ba74bf70a934b46acb3ccb4a35adb27643da57f18bef1b47839fec5dbe00d59fba899aee1d622a29255fab3609b21ac8d95b79bf67b974811613909b9e2318a5a1032062335728081c1a1f3bdd1a40965fe1bd0be03d2efcb2241e6dec4bd3380a33d0da760670f6edffeacdea7380df8870f0000958e594c61c4784862b43d225bea7b4c5b767c274459d32d89bb7cc6426c11e9cc94825d80c85da21a1d7e34959b66b19683de5868cee66582f8fe97f15eb1629173ccf5d41372f4a0ff33cb3d19193dee7450e03bd5dce38b77838c87047f3597b724616c480dc82052a0da27a49d2a8dba67ff85a818c61c9731a986fe439cd70231d3c4c3e285c674b2b6c1f31a3b8f03af1760ac91cd7a506101bc9cd2dc37207cecc863a3275468e30f3431908fac53174236530a9f24edefa018040aaab177b32fc58567a5bb8dcdcfa6613b82f1ff8eddae6cb5bc48aa17685596c7d5ed9de9ee45d867a2322e3c33c3b0260ce91aaad3aaed1f62eca1a41b25e98b027cbb2327ad3e57943dce7ad8f144d335db3c8d26e9327a22b4a44399cbb9f8cd30759d994704912e39367996d2cfe379c2b3e35c83d22e9aaebc97c5fb794d12d764caf619830ea8e34d40de82467ea9758bbcfce4d11bcb2b7c9a65b30855a67f98a20ffb0f6eff864992f8d0bd72cca99209590e3df36fe7980d4a6452b51a1d9804b012aa9bb700e042d0ad4bea423f6714244e4676b2e20e8b1cc0ce7e45d954ce3f355a10df496650b39be10a36d049268faee25c05b63b94d190e606b5bdcd1527d3164d4e3468b8cb884a610d2752a1d83d58a2600b511e70bf48db8726cb12ca3853089d6ec8444e35a275ca86fdbf200aeb7aa711e73bb62e9da1967333199317c1fe69e9be82d4a7513d9159df50f483c45b8065d7cedf1cd596d22afd53dd28d739e73f16ceb4e35b5b4efda2ee33ad71d3c4579f24aa589ba257828ab25add86693e42d0df7ae6177ec8534630e1541ca043da7e8053f875ec668834c5ac3b26e428658dacc8c167ac1d8011d35e7ef394492649cb4619a0348dd620f876881c7f55bbb5b34b7b651be8b2367a2e7257aae6a5cace35f316e2866da83a38b8eb0796773e1a4d4dcd5671bbf4cd8e42be3155aceb68e83301169de52a05af9511ec1e9d045715a7a6e6e7353b04248ab07b0fb4dfb5ed56b25969f98d46a643b8adbff932c8ff775ce1193c63829f72268335b4df284ed9b78c6a9ad01397f9aa85e1fb69111baeeb73184ac212cafe6434b6e15fc74c8e93109b90f18571da1102a8b44f23499705e7796b8be32026c6b2479431c1f966e4140f79ff621a867093248a8d614f9142de01ee3b9239a593a7c72272a825d71e474de2d98f61bcbc0b4ece2d4ceb6c4d9cd44ca92791db4eb1fe28d1adc08d07473b45d0e1d4eda5e8c355c4e626e61ca9da45eb6eb3121c8f6c509f4b8248959f6b4c9a8edca5703423701a86ff1379dbc172ef3b3119b5dac8f73a0b0f0df205fa043ada3bf6dc7375b8c39e6f8e64d904b9acb8f7327788eb5063563dfe4e18c265f5d7291526701b1322554ed86dd2485964e29f395b18465d623c7983c8f0af5fed42a9e665efeaf125fad45ce2ea3587aea2ef3dc0628ddeac063e5a902bdef93b6892f95086673654f6f196f6f3739d538b76c27a8b9c4e84ddf7583e8e5cb425df9db4d8b465832213bc456c72665921fd2183776737939fbecbb8670bfbe52c2329ceda68ae44710f468f07cfbbe03e8f332cc727cbb3e90aa4b76f75fd8eff0138626c9907c31f7079a83c99b27eca12ec09ea38b79a6df2680a2f03e99ce6bd26cbb98ccedbc6fcab25fdf0f88bf4342df94ec9410cebc50f83b76031950d2ff7186bd4f9eece4b6f73dbbff1483ea17ba0e3b8beb1329ddb2e61df274697444f0f227aa0e87de31fe97ecc857c0163bbdd9cb6fdf140000339209520f92cdd84d0cc11b6afa3fea37e2fe7164bf76bf7d8b9e7aa17ddb3b0798e44d34690f7e67ebc629b1d59cfae3713b2de632719f73c38b81797decd86b3864c7b21b913dba79f65ac048a97263b31988cbe1fa84be7f27e14be47cdba46ce2f8f97288c96e50e250d2f366017d26cf330aa53c2287cbf10b53549ab1fe477cab9336770c290fc6672db56cec02b82937ec8cb6c114f8e9fdc507f32c09b01d82550fdcbc67fa2bb1bbf6dd6cc2dba7d8298aed7ff6f2dba052a8641d78b978f35db37b93065d25fff2b08bcd9c4624359fd959df927bdcb188216fa3bdc1a6e44fd6fcf39becdc4ef53f856d9af1b725341897f45b72e791768db6b0b139c3c170ea19270ef45c68fff801ffb0f96571affe103b36c4324bbbc50c0889fd95b1ff8eb2b7ddb364ebda55baaf6e7a04ccbdee3006dd7cc02d82a081c07e49e877c35a4ed96b091cacbe6a4ff135fdf1543a1e303f99f1de53e2fa505a7c57b2dfbf6b0649648b5546b866a0be8b508b61c18730c2414b22f2ec9fb31ad1eaeff06edbd8488ff5d7fcd27e8366481717f05f29ce16e1cda1c7ad2d0b45c14dd006d9cbf165eb337ff1eee4ebc6f5418c9cb6de111ca586746cc063df905ddcdf3a618e5d015674c840c05c638473d09b0dbc912a708b90cbffa4ca14f6e1d864f5fb045256e6e216fade6e85946f2f164ac967d7db2122cde972ad730bbb696a368f591eb9136819f31a639ef08d37a0d12389e5dfc59332579440e7b5265f294ef2330735d74cf911ad7bb8f576e1acf6ee1df3ec17e11ff912889a737bb85dfceb24a18caccc3686c397bdc72af9b3639d50f399342f08760d51a17f69be4bc446c95287b69ccbd90ee49a687dd5705cc1232c067f17217727f2ee416dfbdb98e6f625c2ab4d90662651232bd957f0be712e9deecffd6a09cf73d6e2228f9847d2ece7d61df6ba0a15e34a3635cdcbc7399faefd51fda6d99f2add6efe76e9c16e63f337499e0e8b30c572f3b97ec4d8826e4fcb5c4e5728dd14ca01b90c99914cf09d21d596f9913ef49564a68abdd64f1e5c86f8e9d687225c089937d0ff0e9b9772f21edb8a246affb5f0b6c258d76c7370f65bf01e63365ff2fdca2c27dc2de76d2296751f6e89c1b15a67af8be647e3ccb8f78e529ff3a2dfc7da7203ffbd93d8ed9fcf1bd526c0d33cb79d70c55eeeb75e8786bc54f7028bbff663d660d1a14dcce4da5d3944fc0af9171280a0ceff397ec99607187b3e842e3d8db5596e774ebd61f579e9b9849c166e7585781fd86cbe32ef86b64e7c7a89bddc9c2516749f6768ee451933681fc7e7d3927e03fee25238c3225687b20e10e70559a74ef583725a16fd187c9d1a84bc47fd898466b625a7bdb3cced5cb977872e9da33fb630b9d5ecffb86989e858926235bd7e4b747497f06fc449ceba67cbf80d8a2c7dee36158f3e6f9bc489027354f3f6b5f66a33df187d90998c57da5645a92346f9d267dbd779a752499b6c4deb099f97a3396764726f2984f6cbee7bd13ec7f039b11d0f80a52cf6af23cdbec430a3a8cb920ee1e623130f4081aad74d62c85be7ec476f35bcf86f556c439f4e8654c51ee5cd636f303199fb3e4c783668e361ee3661d60108deb435b7a62d5ba2466d7f9098af024582bbd3b9ee8e29a90bfe0e4ec6aef23b37881f6e6a33847d20340f9d68df986f8d7497da8e6cd0a050912c539e51fb1f051c7ae200107e2396a09637bde6f7759ab75acb04cf269e314df8c134ed3e64588e6cedabe299868f85374bf0b2c18846e25fa35cb98ce90fe6d81e685f165f8732a9cbfd10426f35926ad62b0dbbae81924f03fe07cb4fe523e350ef4235d369d34cedc7b0613e357e01e09ffa9fbc0aaef25d648555f8cb744c30c28a1bb355c3065c92766eb73cd8fa2e2b3609a59448ac0a73404ad614e01cb3ca90e3ccf9031fb56c27df73c9f2c0da39a2427148aa12c0fff8429af2cdfaf49dc0d621f176d00316d4de7c30196ca456d715ffa27b8efd05e273a4d1a65d6f15fe9bd0a495a3252af0eed374f390ea945963a7bacc0aae456ff77aae0cc99e0a98b42e6cecaff7a299eb46c7b99c00dcfc413c35e813a2de56548380bcafc2e793304a07cb3df1aee9cb856316ff71b6f0e151d79f57fa7a4284f34cc9e2f0a3b8fdce15a7ab774911b2b8441c53265dfe3c8d9d33a493b46f57e599aaed91dfb9acef1db94eb9995d5cbd4e2c4f4a7194ed35a34dbeb6882460bda6df59f46e570d1b5d3cadb2aff59e439503759192cad6ece5e26b858d30ea126f0d0c8e3d4fefcb8666317e3f857bc9d82f933aaf7ece92cda77af34cc8ec4f24552b9129c838c1f3129b355f78cb4720a710771099fe99ba426307b0c78af6d56bd2fc61acb3ed5f3364c4fa53497fcbd124ce375bf8c6e2ecb78a93b7f866ec719cbd8eb56d1831ce49c30e775a0dafacf70a3441b2681dadca9337df89667dbb63dd9d696584658ffbad38446c64bbc7f27d9bf8611abf0a94f0c1b95e5dd9bb75b5385fb9e36aa81d4e376ebbfa5bf3caeae63aad8e269f2e6f8f9fa499c942331e01804fc22e50cba3472ebbc079db6d5ae713efef219c58ce422b1829c42c714be33c55112caf9174081066def9481d477aeb863981b4674bb2cfbf2a6bf42c79f1de48a98dca33580f0ad66a3d6c5a4fefe64e3e19a28e2adf022b1ca077ba63670de64ede96a9903d697812cf134648a567e9be693794c0456eee2b25c6ba3e84304f88c29cc15f7e9dff23b072e49ceea3a4a2581c17fbb47417699d0f584299203e64ce9440e3721aa557aeb9ca19201b77c516422f471f34a36d11eb2cd2e5d73a27dcf8ef3b145e179b95db05e89935e268b76e131d986a6297455803ee4f4a613e450b58f9204b973cd3467b73c6a881b0993ee09268ee33e31f711a541ee4739f5a878aeec3925fbcb388f11bd533e1bf17b2429f77d817c3b15d556dda69f16e8398218b604418328558fc0cacf4a0979ee5e310dd09f44ca72a9c33cad1d6b3cd76afc1b6e0972a2cf724dc67285e831aefdfb753b39cbf3240643c08fb8af02a89d7bc4fe02ac43760e4a8403abeb8d4d4556124d581fd56017b1d31ce96eca7797f54cf9c99ee716985e4592b04be36bc79c27cfb0c493222dbbe5f86008a75ffc9c2c4fdd37e4014449cd61a7400b6dde4fc7b86e342f4ef916c67bed55e31020e23dcfaae80b70c799e06ed137607bb66217abc81b6608034471fb2ed922497fd2eebda82c5a2583f4ec6a6f06501e5cd93cf3d6f96a55b65af566fc93fe630a73519c8f98fa3f899a2061451d2b69f31d01eb86c83a60cfcae6b6c15c9cc6e87b34f9571c390271b67c99d1b94ee153ac91efcc7c5efc8d8eceb6665e5d789ee6847382a951fc611ebe0dd9224af00d3b07427b1f65af1a8412b265f152df726c534eb86ddc5099aeabb2dd0f143ba2774edf38cff76ff15a52c62e3b8c9969629d86b3a66a221409fd14c2dbe64d523fcd825a3093edd4a2e52f9df7845b8c36e082107f8d966cc60bd86015878087cc9c569f88c60085a6be46f82254ec14f85fc3158e31cfbce6271b4e69278787b45a5395ec4df7771b57bed6e4ece0d4a1b23e3fd86f98d8e7102dad5e9fefc53e67f2c5d2e1e35e63469a367625f2700d3ed48ab7d74ef482dc6418039dd03e55ec35c19be06fee75ebf8820df638693e5e0636753647dd29e0fa1851590ff2dd365bfa11c308356b81e9dd46ee93b03b17da0f812e410d0ed4dc63abe366d9470dd0e6ef8bd2e73641bded66cfb361d8212dac7abc739e7e2076d15ac2bbd74e7f56ccc22ca1cef29406809a82e694ffe585d44adb473dbf869545337f3eedbe8dc29bb348f48f397995fac2f88f13767518dd9a609fdd332dbb34f99c229cb35839327c5ac1cc0f82bf8c309da4c0a9101732f4bf9d3344f945fa0136694a2dddbd8fde45a614e74c0fa0fbc944e6fc760db8e4a9e90759e37cc02fd0e2d034da5a5333e9af89b6024142b97cdde570e6cb2d45bb654130434adb47bc03319b6ee1cf80cb9043cfb7d531a29ec9f446172cb1bb7644b6b7729a25ecd665f9f789977f7bb23c547ee8c471652b6c1da9e42e853cc51eebcf1893981b47f8f24f5fced0ffeabed03a7595fa9c65e8fdab0d63f6695f3c4786e6d8fb42ce2fee67b72877da779f62f3b2964ebe291eb2efa2c541b17f1936f6b25bb3ed95e31bb343c2340c5b2aaf47fc87a0784798269c93ce3be394cad71e941f4909c98a57403df8d83d67e9f7bedc9dd417aa5d4fba64fb7fae7c1e4efcc7056f129cb72eac986587be6a67e45e1364cfd0b7e399738d986e8e620eeca2844b13d7432d8305f12f59fc5c364503aa4e4ebc8fa67d38bd359bdce62dbbad134e5263d334e1b5cc3bf31eddbfad617edbb3bf099f4e0914262e3743b4fb9a1bc35bafea51ae9c4fe6e9f600a9c0efbd119db438acd662a0b82d77c8c1ce1a4fbef46eb9cb1819262c97722f0e6cdeb067d9fcd859a99afbc9e9e5316bc39ab7066edcdb3495058103c6f00b9df59434cd1082dee62e597e0de19a90c4b6270e5342b006a9770a98e26c57a94f33bc47c2f88a384f12d5d369723858c0f5f07ef93327c58745ff21d5797f3f43285c1e3d413f3989b603c5b28d7dcc70da23609f18c0cee6e4426e8ff7ed1bb5bfd3097cc33412b3518e1602c87f059ed7e86117d1bef25d3643efc1bc5f1147bbbe9c06fab213fd45aa653e2f8f0a8a4691bf93e2268d66d3e1ac3355c543331bee955c41d1eac5f9d5ab2864c59ace5aebd228cdecdf86fe12b7128afb8079a61b927c81061b53b60cf0b4bdb137c8e568687ba7d394db73d19481d651df4ebb184f1daec652e54e5adbe8273a319938d4316297db420855dc179df8dbc42ef874d91567ebdae2785f346e834c6d33acdb324716230f21f60756bc7167afd68d7feb10ddaff51a5187bf4f5e77d669848c0ba6c43e37e74e454df7eb38759461c11fc1c6dfa6286645b1b0b97684774cb17ee76937ffcf2ccc3efa0a9951c5d7f229b8006596acc591c39084c5db3f7e1116386565692ad84ede68c8bb74c9f38e535e65a78861f925e7d5a67c6244fccb5c533ec19b39b3f8f1c2fe5e998bfa9ffa68bbf728f23de39786f6366498232636798d78f6338a641816662bf8d278aa64b03850f1962fcc5420bff6dfb754085f8d7ca3d92186dd899ef55372c79deaf637a459bbdc778fbb3710c0dc1747af299a51bc7e33bd638ad8110eb13ef5c11a87cb3484494647ed3e5fbb1cef6daef835f41c539c95182559ea4e83104b1049d5af2fc5328fbb6f30aff7bca71cc93321652ee59b114608f57e6eee56dbe963fa0b75a1522659ecbd1621d1fb48263e548b2bf292cbcde68a41d20caa2692d40d679026df9875d99dca9932a6d8c99cf7a010973056133b87ed6d5c3265a29791e17fef859187d8a4ddb4b81988c2f38b3583964e4522ce1b4bdc33cc8b389bdea70f7706749c2488a6f71b110ddb8e04d9605409ca701970cdbe6cfc736f783b8cd8ae858725ea9804a97174034aca46e7b0b52e8fdc8a03bc37f5c9c5c8715199f2cac0a363f4587b27862f2bfe04fa7487e319216769bf3c1b01cab1e2f38387a838173751e27bca11ed30800630c08dfa1961216d41aea12d9477f06fc97bb96f8e043ce7e45767f1796c2739fcfdb6ccd5f5f6a8d828db9bdb3a2e6f5f05ec53080aa78ca880c8516434ff0af9403a6d30e24b899d997010f1a510fb7862e7b80f206dad32cd5b8badf7847d73366fb32841531c8cc86f9a3405ba9cc09d72c04564441643b990851daa7852ac9b07ec15b775059ba85cca2657e301d70ac57f3df592d0c61be18f54fa2ad23e39a7cd6ed72aeb764157279c328f7cbfd6e515eb8b9c8c9bfb63cf048f72e8036d7a08f24687c88ba8958c39e940932fe3f33ef79a409efa3c4640934ae856a7a6a9a05621ea7b9b3ce91c68173613a4fbd0fe32cdd914fad7463798594d1375b8f393380f8da31753b88ee0ce75c0bd66cda6075e9300698c7de343ed26f8879b779cb9db51fea4bbd74d3864fb40d0ed87879633ac598a5201b5742f2c04e6f0d058d7cdb0ac586a8e1436a56b5261934e06a6e3dc94d85962e25ad435ac86b6937ac388e5dfc3235abf08b92ef1be33215f37c0897149178f336f6575ca9d5a8c69551987cee5c737d6e8f2b24d5c8f8d6456cc02331027cda2a6908801c88c6d219c039855891d5348bb4991836978d5d14d32ec2ea1cc095e71534b1aa6e6c32f3283948fbca0436fabfc57036da17872c638aea66617c9d120e48e43a0a1646a31fde3c871f5ba721e7f7dff39eedb0a2b1cd2c9117abd1a3e4d6327db01ea87ea0fcb06daf172ec1f3fc09d47ce22663989be1bb1790a18e106ed57d9968bf416283258688e2cdb6ff1518c91b6e38b09c548e059387058eea4d50f629d3eb3ac0d0fc8575c3c6ea6f334e2d6614a3f5aadbf1ef4f39fa5bc75c470d5f1bc41886427aed1fca06ec1f71af10cac2527697a76244215b2ecc5f5dc64f13e8b26e6cdea6438a6e8f9ebe17641b8c346c552f1731f458deeaccbdb5d2554cb90a163556afb606c4dd5cdff178435571c3de3a5bf4e0f1d691c608ddd541d63d14994148aaa3e0dbd68581fd8dd87858c0630bb78378cfc63f6f04fd54a4f01bc31da14d06eab970dfb17cd982161bf2da823947e803cb9d6d0c938ee1d1a2ea0277b970a706fb847396a8d31219e7b4780ee0f36f403dd62c7b1998fb83e68701665ff4928fed0780aa8dd0248113cab4f4e5ad3a75bb86c832a43527199fe66c12c8ee8ef7bda16592280ff6e426b25fd556acf4ef87273d5ed4d7f0ff67bccd221d3ef2fb80b60b7961c9f5488c674f3f3e4de8014eb128cc95228babe11ca358b5eeb012d0602471cb6b79dd322d1be59cd3047a35b0e45e618d44e5ba7cc023239d5f994d85bc75e190845e66dcb160299a40d6b648b73cd1f7674f1a758c20ec1508a0d54284f730d18073c06a956afd07a32ea56917551394e13788efb2a2ddb54490fa0dc5c4ee49b56c2ee2c9027e89d9a439b78659a0cf4712e18b704c53b64f28e54dc733ef7438f0dcacfb2a20f9dc9e114315446f17cc641334e98ddd6e125c133a7a2fcf025bd625de2cf2a032a4b3e24d35cd37058c142261d398fa93c2a2b7fb8feb4cafb78b79df11eb371f10bdc759666216834f414532b319227677296811a0beccb3a2d8f41cfd7631e518a0b0a25f3b7ffcd6ce64613ca584ddcaa762b811cd9cee52fd28f0aae4e74bf1be71b0d523799bd29c51143a631dcf8aa9c22a55ce1e843e3e48b20708ef566d807999202175b9c3911fa620d051b63c660f351fd8178768c132411013ef98a63c1f56dc35077db868473ae137a0444df246f112b8943c2753a3d9b9aec02b56e0de39211675b84bdb9e4449d2658bb08e022fc2e988448136d4de684f5f261b6685b121a04e1a2e13784932b044f9fbfd1a0689c44933de6ef5f7888f08cd7cf79c1becd8863d3fc8a789edb10f53a871868a7d7fe1a3adcb46cd0604bc8750ce31c88f94be2de23a83665f867e35e361cd8defc3213f99b5a8ee3747f3c5c4d045d16bf6d69ee63be329c17e4c021f97af16bf2a0275674c48b2475925a845244cb102c98900dd79e4e99ddaa5fc37fc32fb48c64c5b35b8e3f0512b0520bd7a49066a2a64c2e62c9f72fd5d4a1e0b9695c8c5efc1f1eb085e5ca49530aa2850c28fb76fda89bb6ced7bc83743845ad238ac19ce2eaffe717d1266cf4f9588a71d62d91d39741bce64d1a36b83e84a396258b1da2de39f379ebee738e00cbdcf9d82e94b36bff37055d962ccb060d69366f01de0f9ef0bbe1cf8cdad5df5f2b976afafc9a655f91760a01d9e32dadb4219be95ebc4cc7d3e927792dae6a88e30ef9866e631259c3f1608c1f063d3ffe3316bdc39c6f8a6c8a8b2527b1c798369cb1af6cfb56a11cc65dd7f1fe72900bf4197287badec76b5f5611616d4de54f9892dce82f507320a6de46eebce5ffd1fc6ea8d2c1c669825dfa61320dac4f573b5eba87a1efa6fb1387404a667d7f7908a66011556588b66ec772c9ecb7a41a0d177fcdd9d358b2139dac96edd67905196f64b237483a5e499d02aabbcb9a4527952d90115a11a6dc7d24580e84ed20645a04edbf64f711f304f97a018536c1de271522c6ca96ef10ffa0b9c3fcc25c5de9a4da0c7b41a33c96aac7f2262dc82654b539a68b23e98a4feee7600442774b71ddc4f45d70e532b9a5d31e187251904b3e71bc3716eefb5439f954aa3ca6a818c5c06b7336dd51fb93734751b134d5268397314f0526c7f370bf3cc405231a958f758240cb32b245d86480b3523a6312c5b66ad00be891790d3263e914ac77a23c50366c9b720d865e1d7f1e4ab74ff9be6f3653be3795fe3731b29672df728e519420e9a6f3b59bc8bae5ebf5e94ab3dc489705ad37452b541d85385cb6e6bb799d11ffed573e19a47cbaa215ab9b48ed72e5fab2dc8b83dfa5727fdcfb5d4ae7a9a2963397b4b9fbbd536e43c99b8853e2fc32a71bebfd74ca35db5871ccf489bf6a4f681e81ee0bb75d4f2740643c0c17566de02a0fd8b47c366cd8c7780f9b6547183c149607b5632abba4219f20ea4cfcedb3e38c38163592942bbe0cd5b937d33adaa264423a1d5875a6f89f6cf5008c0866efc0768ce188a2f9c8e4ae3ef9338a8b0fe34f5508f597b85eba296bc09638ff3efa8c044fcea3ec19ef68ff666153b7830e28ad475399f0803a07cc3fe65ccab4ea97441857e630b146c0b2a0f0d651f11e846a31ed28e52a758629a3f8abe4ba9f729b85e916fb66d7a87b0c7e869bee6b6a66ef64160c9f4c4eb66ebd60db7dd7eace14bb06be273df99ed2b518a7d7b11c2455386cbe548c2bc7951b5248a24cbfec3a4f9cdd3476cda2479fb72331960d5bee5a330fef5a74c377a84fcb989a9b1f9d74e3e704e8b06d6fa6348ce50e99f5f8ef137ac520cb3a6b4f10e8bce0c472a13c90dc65a934c99eca9cf5d2fdfb4fce6ee07dc2e86e37a996208981e68ae225dd97096fcc6d093b4f5d63527248bad6756cc33abc1858402d00dd1c8aa05d07625e61322cb32f7c7b1ce15a371933e7a3ee4e31933cbb36ec17fdb257d65f4e7bcbee4d804572b9998f91ef383ea8c07fe6ef8052d887e1615aab9aa2dea4fecfac1f8f90ef1de6c5d07f280ad2e537ec8e02c27c0aecb997d97d8ac1e6cf2ba7b1cb3de4800e2d9da33cd8bec3f2ab25bf0a4911504cdb8bd7614b71945d41f8b78a3bb35946978758c9ae53e3a971e36bc18461ec972f5934a84d219df8c65bfba2fd907eef3bf66d3a9c2a2274ef20ac4214caa76c9059e6123f6b358ea5a35a36cd3bc3a72e0acb3b5857e5ec479d7f3a3d3f38e2cd5d85922306f1f847eb249907c7f0de48d9236978116a75c03e777cdb4b5583675bf9a4debb2391438d5ddefa5c3648fe2cd9de98689824deb30ff84a7e53b968fdb9999b742ad29f00332fb9b21d93de40d030d1fe4d8939532f03a219834cd3527c53be5c827c35949f9dda9462f7089247595ef54cfc29d356a038bb4f13f4168392eda6e32749a249bf569423453497e6f61355d768ea7a77263f105881fa51f312c1e630f33d24f3dc4c2a473a9200ecf6b112df54928c7fb268cc70b62cb3e9a3e075d36f76e995b683782b9e67cbbf0798b1509b5ed86d31f5ddf2c4b6ae8e710ddbca16f36e0d9f35fe9ab361f345e5cd0f188b461a9b4dcbeaa6b9d34730651efabc3c6f7ec1117cca7ee19e5be8787ecf33c2b8afcd77c67d87997590a4175b5795bee453b228d49c4083c4b1b249595b7319b3f0719272d3e77a9cac39db37899149f0f2bb68676de978aaa07384cc26f12be19530d42d2234912d6d826c52a0326dbc366533a748c68d573e09a5af50cce56db3f70ab344571b7f685dba4f77ac5571e1eb27397a21dc27ec7b27a99904c55e4bc1ec61ab62cd11f61e5b7e31940e819e7f03b2258d1f16dd8b7fae04794b257c19aaa92d675710565cd3bcd9e628a11421a32138b244f8e5005d26eba966dca721ab4b5aced72219488cf9ace1555a844304018f52bb38f3ccbde9a8c69c52c9beebb1e72aff45366fddbb0ff1065bfbdd4166a8693f20de3fe4bdd14c1d054ecfa81bf3427de336cb1477c8fbffe5538ef39ec3bbe452dbbcef3373cd64ea1dcb3c0bac1de5b127a35ea41a70b3a9ec84de70d86671f349691aaed75bb859a44423e6ed93ba4d10e4fb9ad846dc4f9d21aade3668dda2e23aa2d02788e99828ec6ce2b9bc4d6327689b3e4dc37452b3fbd8b904f0afe97a1b39df4315a96ccd2e2b4a71dd1910574aaa1bfd14197064ed183d7531cef8f3a69a9a6dda6aa742fdedfaeed9010cc2e7dac7846178f063a731808de2cc27e750e7413d9e2c9e28dc09c62876b7a92605b326b0f10b74bd36713f6995de950c18ca713668b36ebbd2b46d3a7f17c2f5caa46656f74dd1c161d23fe5ce73e7b3218c79f469683701846d6f4c3594f1f79183d82d1d780e6e40db68bb399777f25e38b0dfe7dc7b5ad439b4e1cf32c81dae342ee7193e057847ecaa99ce9d5775b87f859807dc42c3b902586e5db48b3a21ae175e20e5c9d9879f5ea17f815a2da6f84936177ef9f6500e07e78127afbbd73ee5d220efbacaf0094b78055a5fa46c0701f3de76c49b7e57bbf41ecf3b7b8618c6446d1dbf898de0d4a3ef4588a91b53a0d10f45d6e08789b7c4f85c923b1891d6c8df246f59ccc6371978747659082d13affa0dde061a268a901f8ea6aa71274e58f5417ad7e48f0bcc16e3188789de6b6413d6f5de8bec03bc8da365e4f1328c17bff7134a5a1071267496bba28450c81269b96ecc4d5b395b3f98ca91a6cd3fdf9d6489fd3cf4cd94ed9643da0be0c42506f1224ac0a6b74132a42a0ccb325e83bfd279352883b8ddcdb7a592525bee7ab46426b91e68bf1771e3bcaf963d80b7c79bf3e8577f3d45f47cff70174cee841a62a37ae92f6fa6d1bc0c812e6b5abde0b8457db7ee997fa9b676e88e45ed0a18cd357dfc106611754ad25dc9e0652991d7e7045a631bb6afa7ac6f0242d6fd6189738f1466347177d557acda266dd57dc6b1eac050f0bc7dce27e7ec993ef5fb7e61c02ed6d8ac917f1fdd866ffbb751378aead703ef037d59382daf678f9dd857ea7ce1fc6a4f55215992618c3f047138d1fb1ee809ea6ba1fd56272619bdecabd674e19e4d0870c635359c941b4327cc137ac98eb2ad1b3fc5c7f751b1ea0df0de057e46bcc8f6c9382d9c63ad47c49acb2219f631a3b8bcccb3dd28f7992a48ffcb3bfd3609fb84d9d63f2f5f5ca337271bfcb5d79a685976449ee3449922c9aae445373fb1d0703e2b693e7a8860746639671c9dacd1cc92c3c945c63265b52e885227a21adc7a2f05aa9f199ce3d755bd1841d05d82705dcad7fe71111f3b6c9c3b5033259d03803f2769c23d6a57c3ba21c639b018c1e4aa9482e4547789102342f8012c398c92c6221a162ef3496c94269fc0602c3df6bbb28d3f143badac588a4959229179d588f697c8bbd8366b03e49b70e2e546a8115e9bd584234e0ebf3be322bae5b40c7a26e272924be1a71f8d8810ea52e820f21b136e3c6972d27aa8ea5e7491eb7753952a2b793113c6071158a3865cd83f0b7bd6cdb7edb9654be21f0da821e3ba57ea0a310bb34403ee4c81db8915ac79bc6579b952823e22e1ee2cb9048c2f2cc594c0d693e51d316cac833f5ba6dfa218618bb178962c4ea200c99d6dc8de3c111ed9fabb753ba0fa31061ebb6db8a68e53ffb134e983a5aedc57ef8876a6f89bf733a859ae31bb57a4eff64c1b1cfef574ddf291a38e6dcf365ee9f9e48b374c92f86ad3f4560b000c02a487b3d6a9d0cd116699b312c35abfa89620f812481984ca0f4e69c1c4b15226eadf470b16e5fd6300f13b61e066e1b829c1f8f65863b8000d935eb56d89240c0671ad38124d830efce713549d244f3e4a30f0c36e42bd80ed6592c7da2fb2b16e741660d3905da8f21b38b0d4616c097a29f7a1234d67efb0908061d3e9b9910dd2304e947905508689138d6a47eaf056419a45c30f401e3565ee188e2e276481e65fa324118deca63643d7a6e7be0690e70b288f54f41a50fd9be34900d5db121dcc0644e3b8c584268f3a9b0c7acc68b7043b4f087a3f7af930a9247fa791fe596ec64ba80faabde4e61509a13e98e6974801d5cdc0d9f738e991f79233525a13fc5f6e44b3ce3cf12ac811309589a1d61121978e9c8b8d7d93a2d794271f18222cf364b775299997908e7a519b29ccf4e71b92fddedf7973702bdaba9de11fc58ffa8eb597519d7d85a5eca70a58887a6e1372843c741396fca592eddb2dc31bafca98e3d3752398c6041fa74d9150f34f67cf31b3f9175c98ecbc2dfe4d0b7e37903bc26974977d6598d795ae3c65526f6d17b57b04245e377f5576ccac0678a4f858c66e6874cb44792c78732d9e362545f03543e239b2e4fc93284fff0ac31932029da8f066ceb9452d2e227ab707df8695073d9d8a6ce6005f1bd1ff36275c385f3c0e2ef05bea49b0e7c39348c3428431406d050a82242ceffd7725fb279b36ce139c186d46b8f779c716c04c230883d8c4bb9101d2501d9b73c9216d28775e5aba9d430e601d03413fb6c930e85097fc5e023e03b77c86145a10e927d9668d38888c61046756149706c404b0ee14a218974e1b285f492239621c48994fe1b96721a50cf82ac9dbef5fdd97610331dd99e22ef285592c0e97ca61af5a405504871a5b280b0e4a2259111f70c79bf0ab40acb45bd6615e65f0c4d77f7adae852f677c37f44d86f2b5fd62c81c66cd216ea4a42e957c71ef15e2096251336416b8c43b2b1cc0ba6e875801f2a64fae31e1190e79bb3878d0e0d7bf4e4635590aae81c3e21bec5d7f6e521813c884670777450d21c666b1a5b98e623e00624f694e7a7287f18789572c617f0cf299a9d87e64b934da72d11493442b24c4a771b89cf06ec021df84a7086c2f381ab0c918cfd575f4bdb03c33281aa34c534b7802a8848e6ce9cb540ca166bbb33c915eced91e421ed8eade2748099c90245871b14a06342b923c042965ab7265a09357996f49df5d608815ec5ea8b983336230501ba867c744268030ed936f19fce87acfc96b36e49a65d7cf90effdc241700f0b80317d5425e7f491ee87a21298de1bdd922e0b700015e9666478348dd9685ce3679a5f0fc29e66d0710cd2d6ca31b48911ec7cf7150815ecaeb64f99b48e1847bb39bedad3226b2636f8c443a93bd5bfd48afccd9d83b51aa34521452416b67fc3264993969174e4d192c4963451343dc4c2e008377fbce58caf033c9ff69c9b186ba940edf4cea12995d19de8fb5448b819e604f77e3a661bf45853caf9c2188dba7c7db06e86a0c79f936ce96e4037b9a40728ed7a619329ca6d813e5a13e94d7831e159c4df75c0f25d38cd4c633730f3b868de902636628a184e30e5ad110d68af841942e5ed4832d63549fdae303802ce91245e21988420d449900501795ed1c202034e88d42ee5a09a99a824f2a6659bccf5cd9d408ff05f2166d623dc5c9234db045a735fa1bce1097e0e5ae9c9bb03dc7c8afdaf2a128af85692a519841fe0eb734bc26ba376f07622d89ae62427defbe54c66de6ddbacd0b47e4f38730c137b8a73dd6c9ee5e49621880cc858b12313d296b84f530c9f40e46fdc0c493a5cbe7a36512668d26f818771d8de64602d721c38de079571cb762403e947acb2cd407201311328f704251f8c974e49bd60749196b8d9cda37d5d195bfdc33395deacf0309f1cea4e8255c64b0bd5098c84bb31c03f04fd714f189409b3a47f8a32159646427239dfdeea1bf312f486f457b35db320dbb27152249e92720822cc4db7b7f8a166ddb1a5c9838ea84b6dd92040c248a4c45c1e30e74ab272bcef5d42b244d00ff8b25ad5ca864411c1c1c64eb6c23ad97c49823f95f0d70df18f72b0c9909e86d4736b9a35a82fc3553b98bdaad03bc94bcffee68f33caba40e06667812accb44c03ff0df97da4d8ef5514c0d813ac4609154ee73e578b3a4bb2741f7dd9dbdb4884f6e01d2c0edbb7bb92a2d93a6a65b03c0b872c1d384b9c74c43c7311036db82660723ea99734e986204b1da2634966d0b798eb650c3fb678bc75f8bf96fe5c92cf83df5fc5d80e5f75ed1a9390c44ed0da0ecf1d92072bf17c7788615ca04085a6c673a158bfec782225a92869c786141b76255874223a3874ba36852730e0b967cc32479ee24e68b072a3c6da937ce7b25f4fbe4799af082fd76bc97ab9031f154c01161ff96dc62c73207950d8555a241e30c6453106c1ae48823278bec0e31f30490e20d713cfc32b074fdc0dc6f0c848d241935eb4e14e481314fd39608bc5404e25ec8ad41f82e757f225e14a40f12cfb3a75cb1a6d833ecf764584121bf9cd04d50fd9cdb0c4c87b3e739c0d36003106dca1d716db70c1d1d1c62022f4b786fccf28d6dd10a754d498507c55f2ecbdde01b3b6f1ad675cea0cc5a1d3d195148944dfd3e8dd16f16a46ee39b4ae4f4617e8be0dbb7c41231b98d222aa32cf39a4a855d651abec001278756bf60ccb26f4f759c952d5fada71fcdbb7fc623f3842b4ef2d72a75b669a6fa7e013c82dc69483403219d46723e442fac9ca6c1330394fc84dc25f0f3bd0406584a8bbe782e5b2ff198da7ace72e487e1d414d77a7b3fa8aa42c59732d589e38edb150ce4a64fc71a2000d5fa605f30c30b306f59761ad241ddac2cf7bd909ad6c4ba316dd9834edf00d569686785b3d9d03fc4aa9de9929fbe5623fe3eaa99b8e411e79c090621f416334d8c847e346a1ad79a6ed67e0df52ffa13a62f560cb86e9066b2e2bd8e2a794174a9fe4ec1b81b0c4e6ca577c82b0c80e53a83108d9015dfa3213fbfe09ccdffd190be46ea71b39d85ca648834108e2b4421024c219cb8971a46537bdd327196b2e80fe577f46e6dc19fc6d826c5b2efac32064892f09ed6683371e18ecdc438206f308fa0ef0a309f4c931fe191b0f8fd3975fb8409274f634620b370b06a227725a712e89e4fbc58e2886ec60bf11a54df1e13535f3c1dccc8ff50189b1ae6957fdfa597ceb527f93b4d8f666b6b5f4a5fc9698ae61f4c82299335ffa459b764c9bb336816c65c736a5abf22bbb61d1f7d38b471b20fe4ac920e3eabfc8c9e79ca2ed8123986da75cddf84deeeaa1393d4d58c7fbce3cfa0722ef62e9b4a98766b14869adb3e74fa7a20f6d4c8b81608f89458a2796c55b3cff16a3bd39e977424818e1b457ce6cb12c9ba955dbf6a615ae0298ee1f74d49ca909fd71cc831cf146d36297dd8b12de3f0a6817be6c5733fbd229b45965ccbe6e585732f5d240b900e92764ee41e3853b65b9f02641d47ecb0d04fab6d8582fe994876de459d2e7d4469af2cb741f87fc16ac561bc483f7647bd35ce7da7ead375bfe2547b5a378f990d083b4db346ec4b4f5dd369a4ca107810e4db234e3b303c9a9ac4f27cd9c028c319a381b24938a20bf386f18860ee857154747aa43b2c41d0bdc78e5e2012e3b56a9733afa26104767f61139751dee2979af948ac9ea279cdd9f4ccaa6123a22c875962e2f875d4e2c41b8384fb257dc392a99603c6b0a099b238894ea363146d87ffc1a66f8f9fc6ec34d3310e4d38a62fc9b86d95a332b043ced32591661c92d7c73074e19f6819b769ea37f099433801c16c7f9669cbb389fafacd522f7bb72d911a31171954bb06eb26aa3e72fe67162cdb147ac2dc47c28b95b77fd96289bc6cc2f120c32c24cbaad2352ff40fb834c7871bcab48e0b39f79858cb1a160f724dd09246d1cf81d31ccff22dbffbe2ba85e6d2eacc02eff3a12258db45f491bea3378b79361f9909ff4fa62111baccfca1b51a7d89eedf876e4aa9bfe7fe476ab43bd878391937d59e66c87fa3b0df60cd846b93f3fed9f83b7f9a6d4a7f6bb7194db9e59a37d1ab475c67a050b9be58ce75e1e43f82b14ff1ff7b3d3ef45a17e1a960de74a2ab9bcc88b3dc8be6aa2171668e3e4b111c4b7486b8b857e11c2ef21e55ddf27434c8262f44e873161bad3896b2010c7f691ded693076f9fec2f64270af2fc926e4bf83748f9aca1ed4a541cc6daa3d33260ec1bb73df2a4ad305e8f2c539dc42cd1033f8befc1180c4898649527068ca4ec8d6061414219e4345a9134890e40145406d8e22df19638593fd19e23c7b9815e4dd0fde36c3bc27ccb3c4bf52f62c26c36a604a9944ccc311da79d02cf311ab2208b12ec320aa0b1a0b95c31608e25a4baad1d2da4853a58701a38f680719f684438c2cf5375a81041709662b614d51b6646146685b98ac1b6a491900e6f5b0c1b50db646b41f147619ab7fafe4b3804e4de59e1bb644c238519131ce9a464c76d31180c4433bc8e728d31c93d711bb4f944364aa4f8b51ac27739910e0c4136f6878eb18162d99027e5964982324bb15e57402671dc9c8e7af114d3442c82ec018b74cc98eb10e0ea8caf0262e06866c9e386d8f149f55266e42ae319a12eb5875f89cf6cd636cd956ec8d56ccf37571c6382fbf77d9f45f95b13a187becd7ece40610c2c2f74e5265b3a3c5471939ef8615ce5417b5ab4887474b0449ee8aa64763c37a05c2e6061772aeb9ea7d038739cb7d6782071d64b84cc0fd34a24de91e3c151d1cba654731749f15fdc5f670050e9ff31a46919c438b94be53a238b128adbf7d1391737455de19073b474529820cc6ce6beb4849b95b8f7222832a03d1e3a7b2d7af87c2653959c915bc2c56f899b0ccc1f5d0e348cd9b61e0b0603999e6be660912811ede323c1e7c9459619d219dd197a7be752ba7ce86bc17ec94e5f477e0d5180ec5ded513ac5b9ecc2e10e40875ce99ff1de1174cfb265d7d7730efe1fb27187be5e4c2f765f338798c5eaf496d9478deddff39b185956562f554004e26e61c5bd519125cb45319dbce461764de30d9c0ec6799da84db2f5375b5e2c4d3cbac331943a60cb52681346836c46d883b8ecc2e4e750aa9c1c80237b89b2ac5ceb35793e15cac9e0062ce25c69b8370df880fd4f5264512281e65b6133d4455c748376dc911ef0d44e0495292c2948795b6e680fa607887bcb5fdf48224683cd49f58399334c3cc6cb718539ba52e83374bdb4e5d1d62c68c65d9ab7c7d5f2a5396e08b42ff5c76e2383b8a191fcfef2a906af7d1441b7ea7c0158ad763d188fa98646a778956b4c6e047a6bf5cf4ee0079115c0fa0c4a7a99314cd42aeecbaa9dc9d2423e84ee8fa73a374cfbac2c3725e5dbb40f645204a9ec156465b703802084a4cf75081134815841363fcc0b86ba8b14c88fab40ee678d612606d73b55beccd1dd8e1129a92feab2a31fa9f7ec43d378db200d335426e9379edb1e1ab86838bc4995a4b5be61f522237c6beef87e0da381a2a50ef54770b80c6b706b3e58b74c8aac6ef230dd2d65ca356194acf772408e7084778ced9881b4cfb986c610bc142149f336cbfabd485d654b5f8489f36f3ba7bbd95ce083fa57b240c9f32f9739ecc8c28f136f1a89e2e05569ed082d15e30ea17f7f839e77a71e6bf3c2cd1d29183d6c5ba93935a5dd895cffe254daf2c7b0490c0b8e6dda9e518501e42d11f0232ce40fc1ce29864bb2b58a328a3b6e4820569cecd259772df8eb60ab4265be0bfc084250b6cc90e608ac21f1c33d4ecd34a1706229fe64993726f187f1c12c29883ff9ee72444f4448920ca5c279975b27b6a6cf6ca8859020d1cf964ec72f9e19fc0ef66123343c4ddc998e2d9b8e19a27c315fd75914c8e114c8a57b765b375df195c72af97243d74c84a6b0421290deadc02f5ba47ac51ec2917287dcfe48321337c134e51f2ea70aa41c2b245bb1f59bfe10133838f9768b22d8bd5724b903ab5988cb73b47d9b2dcb54e4bf338438204f53741835ccb7ec748a770fe9754f5301b2cdc76c566d8918ffce8172d024d5fc231767bc46d59cc11369b45ef34f7f723af6be63543cb5565e4a7f9ed9baacd56eb133047bdd70ef6661d2778a79c6b1f3343de22973f279cf9f47fa4c25f249a3570c3b9b22727eff3014959d475b8d37159fc41ff72fb1221da6521dea75e5b8cf99f839f80decfd66f95180b4ac72f512717c80161cf2a80a2f2e07a96d9031e6bc6fc8b96efce560980054b339e01f310f703d0de07c966d7b55f6dcab385f9669d035e6ce396c5117f9f5404d04996f49e0c9d9e4f6f39100532ddffe29b45de0ca0589962609372a792d42c7ae2ad61db8b13fd7ba31cd67c938e22473d739e20ed7cae3df5c5e59126b9b8e52628ee70b268b04ec851057a8f9caaa334cd14c24ada37cdb148b7e1ce497d4b40026913cdf931c477317ecb0fe547014f97b5bcb42f7963fe29fd6501b601840ea55d3bbb92e7f1176bdb89742fa5ea2641188efac58ac58111cf86b4606f94609a26473431b4ec51ea374e98858ac3303179be7e30a4a3392c8d9dee387079f2a7e5fc06b0c304799d4b7636b4191a067309b34f3054bb339b2cff4783c32597bca26f6e1518f099f6683d67774325fecb65b9c4c5922477e176e1292084d6c2a8f760eb76d793839bc6141f13c9596dccb120be2b4a6c8aac69b93be76c4b4f973798c7de434ea8d98eed8d31cb4de14c1ea10a38abd3e23b8b4655263dc577c0abb9f385f058c903a325cdf7b71eccbcac1c691ee9b689612751d7fac4ad04c5b8278df5ac9b2709518825ab3e3dc9feab9b6df9a7b9a9f632f11c4e4be6f96c4bac11e71b99e73c15ad67186cc92effadb5eeb027cd1a88f0f629d154d3c31f209d05b36edfaca9b03172c9ebcc00f1e949957edd7a44115e973a29fef0635208bcc55e61ffbbf1ad79cc616a1e036e0dc7ac7ecb7d099504a5f249544eee5b27048b02cd0b5315dbf6dc5b2a1aaff969be26c737cdb16e6c35f2757348cfe60e7ebf385ea64bc33dbb29dc4079a51d3096675fb1639657884872174fc7f2c9fe0e484b8ed80635e81561f373c0d4d3af085928896409ccad156e226933a6ac14eca61b3fd984fcb331f7ce98a61a704bba428cca7a3a9c6f9034f3dbb31c995c4b23473bb7ecb662700915771b968a3a338d7856a1da5168d82a17bb519a969a068b22b7566d6a5cb24e18e81af0db714b12ee3c77657b8f49cbe7b86d44eccbe6cdde3e4e897cbfebaf578469d6447fe20f23b88ac4274a18b2c67aa34de308d48d5afd196e0efbf74fa4388f0a6bb39221a2ed0338f7dcbff5191110753780d224fda5bd9e82767e94770cac0dccd6235b76869256eb122b116cb54cb65c83323c5e4d744360de72cf1df732b9f24c930988f50f7339578530b6d6760b5272c49cee5433c25221f0d0d0facd94cdab656933f69cd91dc8973957178e481445bfd56ec32891cbb0ebdb6ccea2a4c2bc1e997281d48ec14796ad92f06a25b704bc5f1c97ed174a5d85552f7f889e704abef2c5b6ed2c6b44d2ec56f39de871e76c88a1a1aa7164dab62c86e2a19e6adc0b26c2325d326114d6f36acf02f5bf7254311386f4a60fa20d38dc247390691ad2b1713eb939ccb8ec0305b739b1c6e79365573e2449707c0bf66e91f27f9953458c668cbf219cfe6cedaeb6cb44ffabb17a0d75ef9c6dd6e1b3c8e71e1bd4f1e41c4dbfb7adf7c5dae5753dfbf9ffce4437599bd5b58e324d1bfa07d26267b3ac68c73673b421895dfe84c34334b09f459e2a9bf0bc375e9d1a395eb59d6d639d85db6a211a74bbe8ea65421d971449e04732879ace11e5c077c4b96e7929ae38bf64cb3eed3932f68eb74c3cedf84d4f3e536cd28658903e59a191c5beff0355480cbb2e79e7583208c4736aa11a4b596684274ebf57996fc32f2bb46fe635f7f9d3cca10bf7653ad00b2df11bd0debae3deddf7537606fa47b5f1154b382ec0984399d6c7d8bf8db9ee02f106e19b7ad9efe2d151beddd02dc985f1318cc4da34e9b90e097e601e130e6186de726ce541b2c6a46698a2e5600f1ea39345c0257537c8e87bccfcbeceb9858c5a3e75504e997ae093b23b9456264b678af087a7e3bad351a96d7ad76ed3b8df8fbd45767c7ff64fe4ac37bd48fd5b875d399dc79f7d7db8509d307a34f61fa7b4287306b3f469a562e3ad3ce4394687906edd77bc1b9ad59795e5d26b9cb9e4be08cdd3a8bcad1ed1826c532750847c59d61ac09cb24cbfc737c982433aea5ff5f70cb24e7db3d4bbfe0f6db3e798d64dbfebb06dd4e9471cf47a5e1638c40d3c4d302e50e1ac0bc2c7a154bbadd7fffd17cdbcc94a2d24f952b2b13b20606ececaf1ecde0c82d59da55925520f48b90df0f6e9c745e46d509f1185cca9964183a4c81495d938c588604173a21dbfce17d7a560f68cc10347cca07c9798fd319fde982900b031cbb063f133e9383e3ccdc66d12b8a4fe685d73281cb8f641a1fc1b06ed1db491892b4510c2bb4b696b5ee4f306bc832c7ecbf36b12dadbcf6d7000ae59f464f96c982fe9e61aa6c9576d7cb7e2fb20b9d7257457cc1a20f4dccf762b5c1e7538038c2a95283fa8744dfcdc4f4d6938a89cb911e28b120cf3c14bc1619f4ef344b167799a856851e6d736828f93f97b06cdeb2642f39b4fa9c4024fd7c8d2dea9662eebd4299612cb8abae88c6ad66b6073829e39a77bc7665d831f8fbaaf8de245a6360c420a76bd4ff29b1df836ab784d28dbe11864337d487528e1b7873e63b8db575ea261884f1b0ab9834f63c93fb0e713d8472b8fc1249f473fdb53f7ed5876ba865ffdfeb419d745b718e1c5644e13e36d926c9879061aa40df1363db261a8769881bb623cb754b1373d5d96421c3effece6de5ba7e9811c5b6e11613c00c8ba84b3ea5e7eaf70a76d49b8c247a0908ff1c22eac3ef65a975ab4b73eeb9ebe10fa23fd17606523d699bf2dc9e78193a67138ce4f3476d9f478c6575bb5ce0ed17e37d77fca8b269f73d519ed6c5cb032e514a5de6e5538bc08bb8d89fa0cd79420c928a5dfb5f81c77317044996f2e771e3b778e2a8358f3d2e38467a74b7aa49a2642937fc5d7c4e8f77af1fa4c208b77931c71877f7f9f220bf27611d81189d31dd05c5c1f44fcbce7e503e69cd0fe9365a93907f1c629adcc5dc27f438dbf4fd07f7673ad509e54598f3cf5814c5bc70ddda1fdc17437f7d724d774fd3e971c41d7de93f633852977b0529f304daea39575baa9f3a86967d5dd3cc728a648b4855867cb37bafd97867ed331eca3637b48ff4c798f15e54ed13c149e078ad134d35fc06e6b89a0a5d333f208d384cf8af96355db89e86c60461fb2cf559e1721bbd0cd1ee30613c85ca64c0be2198d6c6a2f7ad7f4f88f9b07f9d3bcc076d5b5138a1e65cd902acde30ee3c2f6593f9308651c2bbbcf50f7a1674fa0e770636558dcac6926698fe2749e02eeb4b2cc41bc7123acb3ba64cd94ee65bfa8903bcf6f67c8ff2a6923351c9dcd8db66dd77949730c995cd7d18927833386ea93d8cf0a26b306bdee9a6e8da779ba610d700daca2545f4f1ab599e1792760b6687c274e5dc3faff6e786210b105e49b3ceb86e53b446751434e19ba067a3e14ea9dc21f12edbe27f8f19764db912eaa74cf5156f7aa576170aed1b5d1cb22a9ba22cc78f3a432855f627f6f043dce9843c3daff38b4dac02273af06fb9ae1827ce3b722c530c5f1116a79b62417b42c9f5db78abfc60ae7e990acc861c4d98b28a11c5627131e1c69c83496ad00e367cd6f877aa1ccfbcfbb055037c93907d2bb0ba95784b5524fbea1544d33611afc0de2425bcb2da8fc24601b2d4913c59ae3689d8469f204bc6b6065d2e78e2877165a8136aeabd73decae1bfd3a7eb45b05158f7447eac6738dc31c7080f2435b391787fb4c89b419c43dc393a9dd39e9cc2342b94588fbf73991c01eaae40778ed4aceeefe236bb1cdb10f4255dd64f27f63f0121e99077979273a66b2f4880e7f2d4e95a6e73913991366e19d3ad7bb61ec72629f51c1a03327e30669967e08dcb7c1d0008961ad527a8cebc409f65814767b5709ea8682ffcca89a909d257d35ba9a5b0fe6173dea2cd662a523d364197659a5f3c1ef887c274e1b3b8cff66e38b5d539656433a46935fc0b84a1cdf9fe62738700fb8d8a7f74b7d2752331f7b7e52a93656f7f6ee3aa646065efd2f9e9b0ce1dfa9d2fe08653927c9744bb0aa16519b9dc97ef78088c698bb9c136639cd8efeeb6f8972b2b9eca791e3993266fa33d07d6d2bc524695a9dcebb251445130e925831c15fe8b915d729e93a0fcd7dfc690ea6d16ec46b93e0ef20c629e23d21fcecf0a21ce24dcb26e698e44c37748a530890d2b4586bbccb0e84dfc793584cae464232f2cd17e431e91442816b539bced922ad9ce5a1a4723ee47ce517a22e579d08186c3bc396f272bf17ee4bbafec95e0b0d91c62e1f7508643bef017abe7d4d66e333b0f0bc7fce5224818445c80ba2e03949b947a37883a876ae4b133371a65ca5527407b38675c6fb41bf4ccd7e49d75752056588b2c8f3d61c2d606f638ee786397fac939193fff9073c110bfa620e49be14c21def6c17ce3eb1d95718fa9f6c46f3e2d970cd99a366092910b85874121b52ce20cc9ab2db53ca0cfcaf57a808ebb7c38c7c8b10c7fff1c7912306be326b55ce82d6740e630b98d6e129606cea5edbd1ae55184cd6dd1f195c1e9cce16972838413587f75c2981a7e8626edba48c9096d5907e291432e602471c214d502008d2075c07d5d18314291e22506d34d9c8544af4cd972840e6406cd94c87f5cb089d7c4b2219b136cb0d7a3f866f9973765b82097f9a00eb77531f9d621f51c0a167f045dc31942daad4346b0609586ba0ef46d3721f5c0de8b7368b79242d2e41f8140cd8832c1b1bba969c2d8aba9bc462c95f462585f531bfbe6304dc9d34578c60d387ccc9976f11a4d4cafaf884f509a94cac50eddc658ca7b71c7bea4ff512fa3bf61d64ff5b027dcb8075e722c11b28057e4e3d65cd3aded87fa2096b447a9463ac14a74f326239f00c8ee7a211ccceb97fcd7e6bbc9b6e52a6659b0a6a47192edb140910e0c8738e2d8a4863d402d144f4af22283b64c90dcd62979cd3abc8934381bcf26ec26fc57049c25589c316c8dfa9a38ef9cf17b46d225fb847d4dff665c3ba59b2e29c8a7012152e643f1eee8fe2b73dcb106bbd1ee36e719c0f36854bdcedcc8a4df526cb78d796065e68fb2ec184998b17613ea57c466f9b414e69d5f8c5ba593258758ab1df92318d3c3b39514df5652b9445a0b9ca7c0cf44dc1ac5f0bb564c4b4c3edeb30cc4779307cf734d22edf452efcdbece99b3742ddd84c0a05ab09dae35737eab931ca50c3d5627ceee4c3f6e19b0ee51a207b1422c90574a1b5890e9b16938619afbe6d26a287b2677cc4171b9277ef93484aa03478b2c965b48cb45cb02794a16384973e620f9ceec3b05960c9bb2a693302b014b8c180d432947756f824d1704b25bda486a2299a7cd8056b3c323cf1b764b164b69bbb76dabf8f987ebc62296b968e09ed8c3236f78ef6959874d367663fe2a2adde9fa7b495c333e5b96290300cc970e6f36f2cf7fdfff9371c9ae8dd61ee7e6d1ce09476d38c29b4092e2aa6480906d96488c93b6043a6ff2631863c921733bc08a24fc94f68f7c38917439a58d6d85deb64332393dfc43289f511b6fc12e95f705ecf6e534544ebf80047fd00d83381cc7fcf239acec107659340f38c63e5bd583e3284ddec5b75be19ed5c425f59cd9be0cc79763306eae2623095be6fc3a836819f9b906c55bf08a39e6f507f50e3828e18f777723058ec63abba4a0df44fba1ca54dce0cbf8451622c9086631b0b34dfb0d62b638d85be4862abf0386cc7bd150180cce216db338bd9594dfb4f8d2902c66d465b9bee1ed16283aebc89d619f14283903fe63a92c0a1adf10e546bf0e8cbc6cb45308dd0640ce4de35258846ce03ea095393d4773cf74851a4d6138a1706717606694e39dcf4f728517e4ae4ff79121e0a9ec96009dcb85611b2eb34f31e19876fcf48158d51cd58b79bb394c2f236e337458bdee1d209e83c465c03cc12459d45b43acb98cbb461ca1063c81dc4a153ec739f209022d888116cbe745e78d07d50199f770c3818058f769b5c43549336b0930e952eda2718c0099bcd27cf0d2b14fdd601a3e41df3fc370316c5142f1336d7b1bfa5d11bd9c1a0e40f223f112109d62c79f37d949e11c30077aeee6f0e6a8bb644bf6e6c7058b2888b9d3e6de89c2b58f9c61bf209c3ea61c13087f8facb30220e348fdd377ef1cdf9e7c8c91f29b755a0a3680e1cc25dfb776184e9f67736af7eb4845258f4f774812bfc8f39fbcad22ff74799f70d2ac929510f809da0ca209e8faec3f0738b299258c3f04aa3bcef61981291138b9b7ef9bb6ad91ac86bb7e19a89de91013596505d84ed8fbd7ab1877406360be4b7ece5396865d7eb56e6b51ccc6d624dbb6690c4ec1492e498fe4ce73f0f8231c892169b632db88ab6d9264bd98f7e7e6cf4d127fc0a4f1ac95c07d4f2e3e69784136c0a35c9f309f12426f030c1d8bcd9c235a010646c70d699b3a80c6b1f4956075267ff3ef3a42f565f1320031454839a47d9580b675c95ef92b5212cf126129abfc9cb60e8d91798f2c1732e968de2ad3f10f3889075c573d63032f0f2eecfd369dabe57371843185ece37ec9d904cd78e30d1127e3f218f35e416ecedabaf947e86a4f3676e26fcc224c7e421557d88b64799bbd7f662b33a6f3b5804b726565bcf10cf3d171e6997a1dd33e30f88d2b9836d930ed4e867d5487b413945841c032eab67148689fe467aee60e791f89bcd461a73498393a7fbb657b8e8e12827d5130dbb19f8d94c7825687d8ee48900b57e823e98300e22461c1f96cc127a59ba4ce5d955ceb7999b84680bf24b1320e6465f4bb35398e68453b4e935b484956b6eb8c52f75e61c414cdba6fc26c0e21f8fd590b689228dabf2b4d3eb78a4e3d7b9198ebf0e4b2f6f1f90aa6fc7dba7acaaa4f17962e795d1cedda427b12ced7214590d74bd76b79c376c492728f5c59f04fdaed0fbcbacdc5b39a5c38f0e9106e555a22092efeb21a4d9326c19bf7d53d6a5a11e414bfc411845fe23be0934c66196a0978848ac42ea00e61dfc465f9190d0c22caaf6e9995bd6f1ba34b70db8439f3b821d1e3e2b2b014e4de6453b6a2b0fdc01a5d261aa79df66ae75598c7ec638e378950a35871e7451bedff40e93531eb9bb1eb1f6c52f76ca74a0ed2feeac5c98ac12185fa7739734e9601d2532c219a22c496622c29c21b72ef334dad541e4de376510f00cc578fc99122d456d0a9e5790ffe62872f9434e41b6224d0be98c1679527ffc9e130a9fce758fe83e107ff7d80d6dfbe7915749f6a5ed738be30c3ccc33e1a9be1edfc78719de1986f6298d045939c2cc70413c2a2a97c748b9b5e2e62431ba099d70d5e4eb2df9376c7a7483912736a8b249760451370ac08b0188125a3232e44aee26506e3babdc31458d00decdfaf733b965e8ed466987a0839c5ee9d73d5530cd9467ac670c25d2e6519a85a60eefa9f2461ae5ca66343e71cbeb8420f334790ee8cf4570f7161cb78e7b60b41193ff503c11c71c07dda6a09f0694a307398a96dccf61257057df9060d961c2f99c8cf522c9ce08c79ee6fb13544a2b3c00ffaa05b942da2188a0c2425f8ebdb209ff0254b674c04519c8f621db570c9c777c71d2f9c5bc43683003bbe42b730669852771163021bdea36568625698f856c7940de8aeefde05591f0efc0d0132ab1ce997743f940225d24eb9a76499ab9ccb0f633552cc70773dd7a498f78e39a8749e64f45b248b48c7c7f13c11f34ac8f6d1531a7de466a2fb50de82ce6c0b5e1996383572e2b9329790161b768d8d0360db1237cbd4cb0aa10a81f05b136547f4bc80bc6aa122c144512ca0eb8192aedd220f69df38c61edacb40d12db21ae2229a850c9aef138c9b4d9aade330d76dc02694d5a2214290c76ca0c9b08158a255615eed457423e0d3d47ece8b06403b458170cad3d4186d3569e36c96fa16cd7834d992d9cb3ca7993a8483764aef905b7f7cb7d366cb903a47c271f1557e3f65e63f638cff5eab3f07b316b1d83473a722cc56a2027bea3ca26c174338e2206fa076c110041d9f1ebd8a499136123600ef63297d03f8f89fe756e37419a78bcd0c213c484cdac28e7381587590d006fbac14f1e9f22c39608daa651f4d3a58b465cb33ef4275d41fcfdc21ac1557a1e5aeb1d70cfe087c9b8b906d7cce01b7cc73740b722add036cb1bf27e9d166a90218d1b726d75103b0f6cdf4ae50b97cdcf384d12a15a1eee7db1018bfeb5ceeeb445dad4e84667f4adf286dc191f680565d896b39593c68db2827a3514166f438332139cb4ebb8a0cd1bc5d276d0ba01b28324ddbb120b4036b5383c192859a2b2310ba14dfc4221162b8cd46495120fc3789ba8a906c53fc4ad660c221948d3b64b2cd9ef2d77abe2781a802037c60e31e447176cb7fb33a57077b6f4d6b22fb9fa2ce8919df2c3a5fbf8c47e6a3d3655709d88062835e72ce90b679178ee1d1944d30e05310684d951e3ab2043bf45e8b7685cbace5ac02d87e04c8876abd0e40cf26e542bc41a4e09af255dd67edc3d220c9ef87fbbb99db037fbd5077b5ba87c5753335af3bbac4fa278952dcc163dcfa337bbaa4c1df615e38a44ea50bb90bacd3cf55a72619e6f63318553d10275be0cbd94a01cb57688d2b88ccea798b8c5a946f9f309ccb1ee8c67ac7f8cded79e39182f64596775503978d0b4f335407114756902ddb7466cb64438e61c928ef0b77e139af7bd173a9eb01f8afacf790009ec8cc3722e955b054e1be0b8c3de13f0b153706a88a92934ee8b5d571f6218b10bd1c6974b1da0dc9722ec91d59932e99a1fbcc3f027ba32571ea655f27d5dba40806ef8aab61981378a11e6d200592a224c53824ccfb6638a3349ebc768e4a8f8c2eef0bdf1b9352f8e9009916c2d66443767cec75e28c71a69b55035ace3edb3488b0659782929c770cd5700dc7125f4a1213b52adf02ad5c17d4b9830cb15c718cc469d3f0c728e3882642596b8cf153e1a095ee82286df7f1bdb9cc0a9632d34e5aca736108609d0565b63786d0008dc5778bbfb4225ead7c13ae5c30470739977fc3c9f9a2494f64cc3905f570de5b57207198b8cb11492e794b1a480bf13f523d854b3e41b73668986a8d31f35c4e6fe1a3499b8870a5124a832a4d02be1250a71df3a563e819c8a4eb086afd07ba9af61a759328d4d4150babeb80fc0b42667ef65f540a47278c798c07c7a4a29b10c53ea26e9d90d8f5c776da10f362f945947bcdb946044b2fd10c6edc52bbbb51052c633e10fc3943a613669cc3fc6f93f8b7587c88b537292744ea47683517e603e6de4d6f19dcac69cefdf1862cc79f17fdb20b3b6dca7e189ccf25f2a64ef748caaa716ddabfdfb1c81a48613ad6ab4339eb6934486244c353e97aca5e8c1a306f0c4e166d8715ddc4731118b490f3ad5cab3b40da328d1511dcb9944c668a9b3cb58e5d001eaee78aeb8e25f6c3a32c282ed1f0b6665e6449b7ee92316e77e3ac05866ac70129c7a64f33305a1ddb822a0d093f90d226d0d37796bec4ccb948c570f4c99238dd3da170674df8f72dd8067972bee2993ae6b0431ca47c667e58c39490bb4c71d9598ebf7aab659b754ddf8d479d7240f22bb1346663e92c4419d7cc26d80ebacd91c42da336248adbc8b867491746b0bdc5556f34932d2958a247b5b61c83b23c409c48b069e3263109e6c2f47514b7ad299d1b3136a0c5bcc9a3f02f848df2a32c318aea89ae752b8e1d9866cef86bdcfbf0bd2f68913f319720639351af9ea21ce32e39e4419497499c9eaed61ac19d65ec65e3de3784bd36ad7e2c1c9cb13eb293b8e2e809e460b0864d6b2af260a2113d3a5ea7598c93b827b62d9fb0008bb85ed42b8d39a73d14037f0d2c1d0274b710cb3662df1176fda27e52c33d5e5ae733508729f38d612cf30308733ee0760fe97f906d2e7d5abc4ee8a65219f4cdaaee29c39bec18ad5231c2800f4c7b97b4c144c6cfd2251e66bd0ae2f77cf479646ca3376b043ac0180b2f18ed0a38c47cd378a2c06030605dd0a80fe9eec7c2ed81c9334a046dde62eb2b2b087b4ed44f81c00efcdb866b1815c532d6192132bdf7386e6252ea3fb9961815b2489c2f4b6a09ead8c638533a4e59f27cf37784f4cf43b06a78521987f86699565916f5ae3709319d55eae762585a2f077c07baab88a845800a1fa09d60dd2022ca48cc37e3dad35899b7243d92ddc5f26c9b318b89dd8476bf09f62c82c4e03013f03ef2c516698bd11c62431f03807a1760bcc0bc46514c0c5f46d9fe2709b677875c61aeeccc1afa8dbede9fc328a0a6d6830079f02d66e866be3f76d402d1c456dcf386d1bf2d9790ef5c632a0333cc0ba7889be688083ece37029a24a0dff35a3176eaa9306d1f78cfb3aec61b0d09f76cc1fe19f334db9a72849eed4874a75f2fb7ae1ae5b3baffccc86e15f7993feee667d7b11bd1ccedcd3147ec958e3b5661b96d8cff8e70db36ddc7f883762ec9775653d299d9d68a73c77998305d18c5bf15957182d8bd23288a637f03d7ddbe3deca706591599d16eb3bfb8f53d37dfbb629751df8ce0e55ee9f34b4c7d2f36ff9eedf2364faa9f94571658f912e3ae4cd21626d07d0adb920b2983cfa36f57b665bbb237f877cfd98564170b78ebe36d1f7f89d0f01e5f6a435e8ccfac67357c6fdaa2e8fc158d3686eda261b8087e13f0f3bebebd0f6e8931f8d0f14ce3a48db704a08678e1b9d4d836f03a03295f7076042169ad63c6f2f7829168c8f524799a8c5237b25c0dd285bdcf22e6188614e3f67dfd34b1bbe3fb303f9bd6212e59096a0eca5e34773f819c16e9cfa54cb842f601efbf8796353bf3cd287ff21f62fd322c9b250d7db8c113b0d3eaabd931947465b2b59ea3725a56d17c9c9c06d2752e12c04ca216a0ead4f29a3ae93d68ce8e20633bb4f300629e43a83659c4f9c3989f6f954f6d6f83b9cfe78c8813ed0e4e29e146bba25d7296cc8f13e98da0a03a3c8db954743788cd505d25065b11808dfa61237d7e8c8610692fdef38fc3894acde3ccf892ab61fb2d8326180331711f614b336689b64e82d66ef8b818df0ea5e1840e9a04fa07662916fd2bd22da35cdf8a38577d6f60e04b04ac863a5dc8daffebc01d596c1207c7cf38e752f3ea1dd0e9645aaf13fccfc8f03ce9b74f7bde098717cdac75c461e099b2d9f9ff65c694e5c5fe46c11fc9bd45c576679b6aeee2a52dbb3caefe6613274dcd81fc3f1539daec4c01a027c8c4cc6dae5c8187596aa07684b09b3e7f2f72d40c95a8d396df3787a0ffa4703f67396ed77e13ca3e45f3c73b9fe612aeaa759df3c792e51e79e6d8d6f4c123d5d71ab0fe6a6d9f591dadd671f386da67e98e048196445e7156d36b6f006412c346499017ada6b1c53960ca1b641eefe818a57db31c5f90eda779ebaf159cd137ab756edcd166839e1dcb9fc0617d925c70e577e799f84a47d5a034ba6dc1e40f392f2c41c2232b3ff09a7c52d22b1e934f7bd832f9c9c93766e7e6209cba6f8ef1bd7884acd2b3ebef01d1cffb7209e0e9266e6fb8658340acd37741b9a5ce69340a10ac980204f7466907bca195200a9ff466d3e40d125f67e4398716459e25d76923f893f6f9563d19d0718e14f0504197ba431df91b15a30368a71dc9d3438e2ac33a71cd35f77aa32ad984fee354a5c8dacf9b30df61c4497716649e6d9af5c1cf827cbd758c333d90462affc6e9852541707e9553a3acfb2890b7836ecf77c420c99869fa04616cf104b8f66b13e6bcc1de4457b6c1c6ae04737f4e78292100c39b48d32b24ec3c78ba577ceafa2e919c198e75b6bfac821573bdb3ac59a3c1f9a363cd15c51f634b7174dbb5c63be25ec17708efa21fa25886d8e31ba2c959decb4b207ccefdc5aa442b23769ef076332a6d9cef7483bfa03b89f3147a919286f86259bd0c0ed298e699ea54845177606238ba24c3f6259d1c4a8a82211ecd053b7c7de52e992479a7700ba8e30d18658c264c8862fdf18f494344ceae753679e39a5606da76304f13fc97026bab670681ba0d9a66d7e06fd0e4fd53234dbb48dc20e32dc0e53ccc0c773b94c99e4fce3bc7bc7f5c759fbdf649785ca15201973a34ceb8ea0cd47b1af274932293d6787d86ec4c94e49970669ae99cdb7b82df05e406224e71a6a2924618200d3de6240334419b35a6d4e289d8c63c8140f37bb87fe2caf7772655faa4902cd205019ac449ba98cfdd5cda726b9a4d9cd4d61cbbcac71fa2f399b06f5a7536f311c58b0c0187f1c35ef90315ffbb57c9363462c7999ea4c0ab18f3d1dc8974e4a8315e92e305e92f4c9dd6e1d43b441fe629967610ebe46fcd59b92871b7f14f91e68988ebe07604c15f08fec6498523993a4e7e0362e063c4f78a9aae0e493de641a393d4131e39b708f14ce5da4be91ed3cb1672db639609ee4cfba2a9067e5ed51f0db82f47626f91ffcc6016d1e9cd269507234b364e3a4c303f0a51e38c6736439390d0b276023bb6d86680df07a889e589526cd84dd0def36459660c7875b4e63ea2ba779b783c6d03c6c76342d94cbe2f9e0cc725dd236fd4739984b04fabdbb8f340e536676bbbbc9a9c523087149b23e8b3c5e51bc27b3c2b0a9cedc5977ce33695ff46f736d5b8bb0e4fb355bfe02c50b2c0b3e4fb0372ab603f8c86689c8399fb0e66c76b41ab29cb66cd6e013419667e63bb193b9bebd67e167c7b2c63af9a701ccab47b379cd01e4b2f3a8436619e2de25eac168c471ec73993e9faf6cbb7cf9c8f1c3216c8e965799e09aad9e3acefe511b33fe0ed899af72da495ad206a5eb5d13d43603f0bfcd294e537e39557965e836519b7cd108ea5f198c48377d76a4a7d59465873264b9e25605873d49ad8306402c8d751240d6366599b5da75622ea1be31e53c2e10005fe1997af106e5c648e936218c18cc376583d2c05d709493fa1fddae6cc4b933f4e2fd5073cd12c96a83b82bbb007d26b7b2b3e121676f2f21418405b36b675494c5ce4b4f3b2df8016cb9e7d43016e4532fc9db1661a27c792b1f09f60c1f9410d976e893d6918e6dc80cc518c326cd87fac33635519845a9660deacca9ee0474be29cf920a5069055824be304699de6ca7ce3d9392d80e77670019cd4b9e59fa71cf4e417fbafc9e829ccaaf3a1ae04427b4f54a5dd0586c5ff954f0530ea88aa6064cd066d8f8f5c15de5ed33f96fd0e44f36ac52e24d95d622d8ba8d2fadccb896a8c468fb2d2f920052b6e34548841836463bf18f92f27cf052e331f5e5efd69ef18c9c9ef92df934d672eaf3b5e988e28597a239b679f55d357130c255b6f3bd75cc9e834e573cf200c87dbab48eed4fd0f72cb6a4206a1cd3bcef2969e7a03d5abf2dcf8d65f10904d9946e337c6b113cec906119349e09ca1ba520c1c40a67105d25197a98bd743a5dbcfc2633d294cf8d21ce31f1c03377e85a1fd2e60ad30a49977dc51ca7ce61c58ff2d85763286d0a4efa3495f896df286a1cbf4990ee1e6d79e1db70ee2fe13a69765fe37531f425df330bd466cf9ba68d36c1b056c54b67d8d634fca6d2b815a22e6aea9249049d4634d532e3803e66be2e57934d1a36f4782f20bd0a3b87334c9c6e8db9f639955cd7e8af069240d921c47ba3a119cef8a374fec244223c7427c45896c48c68efd8e5c0c5de09c3a03d593bcdbaedd8264eba58119ad668e6e0a828ec4f93268c78ec88fc8fb9659cb82f4787714d9d853fb24413a2240b502503b02d80f2ca2623e8982f6a719ba8660c676a413966e884719b334d8ae25917660b0f3f0d4241898ccee9175751b275832773e727209e22de22f09ad44c50ba78b9870406af5bf32447e86ce82a031bbd2cf13bc48375d502429c9966d9f16056dd09838a2ec372518116d849e2ca33dc1dc5523f0b31dba2c457e5992d564e5eedf387c9b8ce180b06c938d3c291c1913bce4f1b47f82760dc9371b2f4c70e2c70324d59b60d7a409333095756369b5bac0deed66686dc0382648b37880563c96b64b6e4cc2a22296b77540b0ef91a428b970e9e2340db245837dc2bbf1ab9a7570f6f25cc7a44977b62912b44c0b2ebc646a00d5964657218b6c6a4b110ff9c2c7f708bb8ff9c1a803d7a0fde866c06cf138a62f4357d1a0ccea8e15c43b76cf768e624fece93e68a32559857fa03240d0254f3036857a5a9ceb2ea30923c833e4290de19a9708525a75fb5e5a86f9fd988daa52c7cd2e7af1a751a43ee88b01e7b3c67313d2a9f38c02746aacde53fb445b7fc806b9e218378c8606f54323109a804c3f21534174b9ba7e7aa1e1732d65dc540eb843c9babbb0c78bd957389ea0a94a28093b3658b3ed9a7abc37f86ebdb63d9b48e7d82cd3736c5842ea61d2f0cc66fed852f2597579e2b43cf63dc5db22a33a4dae678b34048ddb0498ff5e3d9c5d419dd9d285c9aef95a3304c5627cea6e48b8caed8f4fd232eb5c36cd7e25c833a55d3184df97f9eb75e599a4d16c6c4161e81dae722160986b3177da23507b08e05890760289df3c35af307689e3d333759b70fc31a3326e9f2a8219429d51773ce26e967019047a2e9270493a7ebc32e54b121ce856f337f966d5847d16249fad084ba2519b2f09de556d339a0d9c7ec6502558e3423b3d92bb2efc6dab921fe6df106d1b3d4eabd631c2ccaf9a52ddc6601517e4474a3a7a1d1081947b57d48f17228ed94685836dd236b2cd308ed270c1b4c1b65e9e08ee3f74a7dcbf1811ad419ac26455a496d5fb601a1612750453da4365bc4cdc570755d71d493fdee3361face04fa0628a80ba89f1edd18a3cc9fe7d5611f4d8c0c55b21ddf49c7d8f2a0ba5c50cef231e9d86e8479933819613a5ea9ae9a82dc27f48fd18171acc0b90a0eb0c7ac4164e31309f4cb1e7959344e93fc2631fe48a6a5e3116ddeb8035f22d55614c4f92d3c00903d84312909e209a16db82699316f28cf046b7f0fd2a4b1303bf68ac5ffd2849cd58b49a431d968cfe6778f566651f71e9b9259a17f19edb46898c5c3e8c2bc19463ad028b3847c0c2370ac70dd3a7d0aeff5fcf34fd13624b69e52ade06a24f10d8d3d690b3d9320d3e244a70a7bc3190e85707e99480cff2f81ab04cc0d236409e88a2a0019d1960d826b9230d38d0cb6f62e15828ed80c48a3bd7a87d87b30415d0de7163b6779a19d72a62661360d856defff43587d8898a62c37415a636350a9ea5b94e41bf0a718c24da37729552141b7f6983f8a8df79738d378c9e25f62065bcb66490272d9b6dd86c1a8c1369c87acc00e27ebb5e48c31ec09a8ae28a434187734dca483b01bc85206f1a34fbc5fcd023f618ae1c6ee530f1bdc1de2dcd4643f98efcee332c73053ae244591f28fc9674dc724f49a3aef9aa3c83c5e79f354ab8e82181e5be837883bc78552c7ffcf04ef9609f6843d3723c6512eff864ede654dadfce1492431e87d34e00d83714eb8b459f113aaea06d8b5260f4cc4d4ba263df6fa91d4e1cc5f74d876c8f2a388d9dae6d6dde111fa02c0670e01d8b9e462718f9ff02ac3b351600d600e37eb3f2588762238b2f8bc252cf6ad5396a4edd37d9e59ec2ef166a003c8ce6531df494409f684cb427c9c9dbb86361baccee674d634f5025246a922dc78de48c439b893181907ea981926d9f04c3f2074c753bb83cd5d5a674e739bffb3847b84656ba1019de4bd32218f14fcca0052c3ae4c812e33ad69afd8eae910ae98f5cdcbaaed056c5f16c1f729bc4920fc1b773a71106992b4e2f805b07ee21b0b02bd66696bb560fbecc327411d46414a2344194201ebc21db576ca8c6e461d623bf90c0c9f38425e74a3baa2160c2690486ee7d6185c6cf33eb98614d6a83ce89f4a17d1829b4e1d2989faefadfd42d0cc7303aff274da36fcb53709eb667297216a1b2aff9265fb617c2f1616dd3467f1dea7562708d084ff709fd80a46a006549816cab63a4f9f040bd6dc2b8630df54e18da6923e6fa239271be008b2b717b499cdb921ac33cc8ba65858c239c934db2331e38822499c16a0238e916d8d1b0f44d70c753c12bf0ba95df19b18d09c59926dd08c219689fc0f96650dca5c1e1b991074e387f00820888952ddf21471b857ac6e4f6b3ea09c0449bad8edb1c0177b4aa7bd454585d32319cd08248db45a58fb055126d961ac61f2f4d6bc253c964278217843f658259cdb9727d4da6a09554cc7a6067095e852efc9dcbb6887072c04e4b0f58ef5c6498d95de8529cbf963f1d24e187649b18e09553359b7c9e12bf5ff36f49bc74dfe07e904a9744638f3a84186731184974441af35e95b59cebae72a75bb7c1adce77c933cdd0034220ea74e93e7aef3603adc0ef477aa123c9453128ddb83d66fc717a93455b855c0a5d28b460298e4f0e50f5a794f3312185bd0e06169bd28ea6d53ebb8e7ec1ac025e1a6678f70573b8bd485e69c47b59a96a98eb81313d8d5866e07958e1473debb025983ac8e4223eca84659fe687e1b388b077d8363d47cfc5b132f94b00f242e013b063da1b3311f6368de4304172f0524e653b275825575ef64b5e11d08734d9caacb6b9f3d5d28491a648016143d84c8d9375463c7338d38e9c96e1718dea3330712b30cb1ce950829349e0058f7f7b031d158d62c6bdb6b272e43c879983266d7d3248a1f064d2773bf3cee0b21bd33f40dfef771f733cd84e1c9b50d7158c5ffc782634e1f63d374b6e8cdbc6dbd39be2071da722231c6632a15edc39098028a9f20a3a58fdcf0e29cbd2678eb8e2f11640dbeecd7f5db41a068c337cbea3d58e0330437e98955c750b31bcb1796b6fe658364ea96079c728db6e3ed502b20f22cbd1b68f1b616d91246bbdf5de5327cc930e78c7e553c06aaf31c37b3584ccaa90d906787235e3584b639aadb1544a0f03c0a936bce17dbc75f82fcab58adcc602461ae46ecdae3c83a59bd06c46b42349bd826f08ae59db88198e79bb7bad9d614f39e6015fcc8a7b11a89f058f2fe1b94e03aa474c31f519964bfbd0709f42c5a2610f19b63e94558a83494dcba0d381401ad8ef5b8af891d708d28169d478c0df6dae37961e85aa72829826547186315b1b995266c40765157c4208b4eec3d0d8abac33e256ccf2abd227ddf90a9cc427499718312e09b22af83fb6edda62382e2a6da6166f9a12c7091f1a532559526cf10364e9b46616745e78752047771dbecf8085c78e308996a882f0af38311d091b70f3a3fe2fa1cc4b628b29eb86392c49a77e7147eb1bbe753e2345b067702b6d063614f2806d4305e793bf0db5fb9d767f30a23071ae10e66c81e337c23a625d30f809269c538afc31735d16387e043f44046678748bf0d9f403a0c93526895dab0657e6c78eaec0c086813847b97e4b49c4207fcf6e3d69d22a981313c35fe66b97f35ca6d60e47a49d027791d5328d4787b3e4fb8197961b22e936298e84f5cef2f7338492405313a29f12a227936633815fa9f8761597c509e14a7b5681c19a7d0a27ad2d5e4a595749237e34aa0f801051da2cc51602889a907c8331aabccc4762521fe0df77ca5f954e48e346f8d7906c6483df5678ba862d43567e33b21397e1123bfeac74c20003d8bb4504b092f2339cfc2ec1404a402a271cd3e922b30c7932e941b09b816cdec1c659c986791894c98f340826e170fd6cfec09243e035b7f6d818e0e0706ed2b408b573812dfdbca77ad8367abb2e6c5eabcd32e5bbf96737a3ac517e6bc2d62f9f62cf980789f4b12de8845b2610ed3cb4ac0fa23420def1f719e118cb5c2bcb569d5c7ce7896f693e8ba84e3428027c8d22f4d76d5309142993e83a66bc409a0745bc668aefc13473fdd574b116084b8cb75918c781a1da66c497e2fccef436384689983a474c72b9b06caa4d0c168b2e49846c9730b9fdd6f7d7f4489044466fbfd5b640a9f6733cd16a09605020d83c423d7feb5fbd96ea92e68e2dbe0895485187ac03345c41ae7ba97c692a439fe75e89c64413738a2804deb9664ef6df94d56d71f2b9608e09875080183c7538e21cc37f6bc379db6a78877d29be599bfa67c1235d59fccc6b3885a13ccc50a683e9e059937f548609f9fe6cc33c1945ff7bbd2ee1908c8b454559813ad1d0c176bf3cbea0b7c9c70b5b29b02e8e7258e99857b93703bc4b46e1b72433a228f1f544c962cdfee418d251712ecf527e992a4407cf0efb0b008e17c31e17be986c58ab17199d3a5c919edbbaa779df3f5c7ce8e932509a08dc9e33d5ef787007ff61df691330c2df6cad191a1dbe125dae9a941231ef35ccd665c528270a03c280aecc37187bc92dee9eb29ab20cc6f1967a6f5df15a685dba3e5eedcd9812df05589d236040aa844af023f16066356386d28ff4e386fb967c4f30f13232ef35f6dcc6ea1526af53de78daf657ae06e34b4431bf06ddc3f9e733bcdb3ef8b27095a867bbcafc9a823ac12c0fc926ed9b2fca92f798f0c42a8a2d050eed8d043d9f24ef04a01e258bc04d4c31ae8e975ae1e86846fb84497e80547370cbc66773c8c998abc0c2d79ff8c7ec791cd31142ce60e50b37c25ce7c0038cbbeb9141d83b03ecdf382a12734dc8f92c28f50e7994291f06653f7e5fef44e995651162a7157db1cd4defcf35dfbd159e39aef87104c967f4b77c65db80e313e5d43d8e19e27d33bb4b950971d3102ec1a51fb7f7f9136cf8df310b55fb8ea343ba60eda6cebb1abad8fc2f933c8ea6239a91c84b7144baeeefc9b259d34c480bad0793e205a12639d4d6b396c7e79f04dbc64a35008c7002f9c29648425a6d1d4e9b20c396ea7c314639e29bfbccb77aacd5b671fb10dc9e67e58a6dccc380e98f36b9c6500792bd3b30d6dade03959769c98e85f82ff88763ecf04cbf98dd86b5008ff4578f6c47a03b7396c61073299d7d2ec638adbb00d092d28eaf04df167193ae92c59eefe0355bb866ecba35a9b91efd4e21f759a1cd487439318e75c9464b1e1b603fa20a21a452e5c8600334bfa2e2cae1a370b12ccad66c8f112019666c93a03c2ae82cd224e9da64f85466c8792cbd47f48f1a3d87d44309e1cbb8628d49579f191ce6f421e7347eec6e82eae83df2b13d8a3c771e978b88fc23709d2f6393630009a44ed926ace81a53dc32abb861cc63e740dee79cae597920ed86fbcc056a1421bea3e735f31f5fdc26fb2f37e6efc058358ea978ee75fcfd2729719a53f7265c0cb42579f680fbbf64e38c321a945dd8c3279146e9f19df3c685cd58666b491a8a695d523689efb5d0e66157b1f7d9b64e3bc7b1699c1413e85bb4147f7435433681882cd71f35bc9484afbe28932d810e7e6215a607d6c5aef68d13307e9b7305a6ce8e5f1729a34d3825847788e9ef9c7332330b33e4df92e6d9ae4931fc74cf1452cab3892c6c95fca46ca36b7a4eff927366d220d11ad68dd12709332ca2b6ddc9e520152209968a8cc1ec7e07975e04dd956ced03edeea2260f788f30625e442a1c05064506c0c604c8052242c023174efd3d1de8cd1667a35975da10cd1aff17f06683c936e58ba8d6b7d3ca32a04973c011226a8e2a587afa0ab247ec9b1ffd8a269e047cd5296c1045d23761daa42c1ee76fd3c4060f2c556c73c94066ea6506d0740ec19e176a21d203f367132e8dd44c0a92a8853d2d81249794b0ecfa67cc16cdb8774c8a5bd4d73f42da7d3a2eddc182fe1d66fcb0ce35dfec2392670f1b05599906c587ccf1cdc12b9ce30c2bd0b2e03b2147f9cb4c3f34c0345d630e274db10e2f7742dd91498197de2530880e9d3eb3f78abe5ba68623441575ffe9efa222eb9c2e153afab8e558048a65ef364dab62ce1b0b1532dc2bbe75791480a525c9a144830a04ded1aff93776730ec941ca2d9b9ec311c159381359b129737f07fe73260a5cdb77044a63d799507c6fe05516e40e89efcd18e70da3db7821eccb9bc19f38cc2228ab9b32cf604e7f53fc5b1a3c8f441b937a678d66d5936b980b21713168df2e70f5713fb8b720cf4691f78f3de363d93c5d8a26c61ce39e5f62bd27a8ab4569c604f386f0c01e6609296fd8406cd1f24ab82ddde867e0015ed843095d5f3801b56de3b0f549500efb7206454cc1e2a2a8b328a285f4ba13ebba6c1f3da3b9c4c53fd2706b40abd660778034ca930ed8d6023d9699ad82e5bd6660e3e7d8133c892e85bf8215e332cd9cf498532f5be386bd3e899fbd79b71fd8df74e727619d5bc449e22d95ab48affd470bb24bf9678ff393fbb56cf3d67ab669a3a143259340dd954b35e7bdc8be69b37561cdd320d8aed9a8cd91654379132aada4c2b7a4bb28bf39c9fa52fa7822de16f41362c86f87bd139c99c062efa1f9853ad71626935a8e54462b4eb909d40431f0ff129a27f63e55357de5b163580770ad144fb304c9aef8e719737a13f72df7f4bb1e81a30e7913c10aa7664caa2259f98c23531707348bd0d21341e78cf6c65b7a78dfd835ef2591be6cc846c5402ab6593c4c13cbb0cd9debcf32057045ac8d36659f0de9826216b5709e42ed3888d1c64a07a24fc3ba28a3cce3623ad713610296472fff802726531730fb046770bcdedde7245b7fbc539a6189545bd676c7f9431934051b471cf6977bcd6541b326a8d1c1c811764d9a16ba0a75beb381c226c23d2ff8b384f1a40d3bce28c7126983b47c7a6605e2632f8a0a716f7b10dbd38ef2f48ae9f60576da46845fa6dae37c9adaf10bf559a5924796730cf53ec9dc0d2ffea8c27fa98f9f4d8a2eb5cba63591a0d8b96aca38354d37b446630f05c66fa6bec9cfa79d8de08ecbedf12368f9af716b05fbe0b4caf15d99076c69b264c9662c6453d39550251b852e05dc1de1fc7bf71dfb3d75d8706412aa006b184a88d691365597005fac52531ce16f2747139a7ceaeeafa397559eaae5a827a813cfbe05e0599938cb466353218c98ee1fe3da19f33fe354991f7e48512bf764078dc684da24d8b3d5540a5833df94cf4267cd01cbd6f22bd51aa9a0bc20c8b2f11bf28da388a993c6d326c9d320530dea4e77c918d8eea2ce546214b8fc4db4ae85bcb4aec810ead947ac44ef0b8b3ed354355b259a8a676ce1f705f38e044d2279db74a331f6349c6e4ea284efa30709d1ed22a6c914af98ed0d583317e9a7a5393ac10d77ecb1220b2b202ff166299cae2ff85dd37889b467137786d6bf7238b6a97f2c704f65ef11b7ab2178077a1ebae43ec4ba93985c827d57092a48d9b03836e9916fb47c1794db74fddf411c43a41dbef693f578b8de79c749254a79967f330ae7c7bc07b2e7df3bc386e67d152b2b226d39a689ce3ef38d5401505df2d5d26a62309c8e7887acde09b80a9ce6e9434f4cdd4ee79248d45644d212008b4269b76cd2bd8c75a2203bddf74e9d87deed03dc44dea2bdf09f2278212289cca0b8217c1fcc3df27d838b79d19cfb9f7f3336773e37e55bb07ddc36a4f342e59b70135b6948020a5db42719acadb73e75c2f2269be6d9417afcff06c196187b4160da466ab854b44ac92a0b2659ba398f1a61fcca8cbf73c91c18a0c2e9eb86eadb18c78a600c08038779f3d3d3f8281e03db3ac4746b817e4a8f9580bebf0d9f8e6d6fc567f487ce91c73431cf1bf74df54940d6cee78e37443181c24bae18b70c89f6adffaa7fa52e8e1733cbb28b03831ee91ee2836269942bdc7c828203295c0607e680ecdc14d0e6f0851bf3b6f17e69616fe61b20141782bb394c6e79c70bacdae6da43447cdf243e93fbc93a9c1c629599701ff80730b7bab4cf16fb1e05b1a3e2f6b34041987d2164c61f3e8538cea03507e4e7c4fb166152128ab763a29930fc92cc1ff04df21d144956b9ff6c613e01a13907dba29153a678d82c7a335f5030752e63cc19368ce96f12693c6d846ff7e2aaa6ab447e3f1edb34994612af8ec4c9927c1393b69ad5c543b117c04fcc02372815655cbe4b3c8ea4a0ce599718d59c48e9087f107364ec3b1e3c3f88cd6a5fc7f7dc0974e293e90da6dc6f906fa0a14e966e0f86f83f7d66fe331d638f3addba41af91d3dd20daf18e09a37d2342baa8d46c829af18cbd48785768a5e57816456327f58e4040cb6cf235146dc33e0dac0d88f15bc3164db86c9f70ccb9af66e3da688f36699725640fe6c4464c2fb61cd8917be71c4ab3f65c0923a098ecba363bb953b11f14f4137a1f3fcc4c136749a35a215f27483e40dc66eb5d6794f1df4820745fce89e1f19b99c4cc40fbdd801e0b872f5317251773f4a3e658d5074663e438dfdc0c7afc8420f1b5a868b283f89bab79e42f983ac3fc00999bca815ee7662e6af18cf4f31af8c2ecd3b23243f9c6c128c4bb7690f9cccbd04c7b3f7cd82562d31e3c1f3271526c892c7855dc7f59904e5860aabd192813e0f49181e20b1a7a3243b9a1da7f9dcc1196f8c33f859c9a1c0cec973428a7ed8d7342d2b92dce95767f11cc4522a85772f75d82cc881015e6e0b7d28e11362cfdcfaf3fb576fb045e80499d0399ab65042ba657e0465deb3ea9f6274372f599d1403b9e489b186ced0ee71b2c8d0363def6a47cf00ed9f6f94c1e9fdb66fdb949f807615bb5659e44d0b55c750e7e7ddbce1b16ced03f0ed33299db72655dbfd3bdd4c37f4674ecbfb90734d37ddbfe29a31069ed930e3c6689b6cf67c44cc3b3abe40be3feb1ad7d62203e4888b605c5b637f3adc63c002a0ca10db15fae15167599ec431b85990cf44fa2774b0c59c85ee599d1f13e26e02ee775274f6fba3cd71d540e5d05b635980499114fb9e1b17463687aa0f04d3226db72cddc2728378f369d62f93a75cd580fcc23a8bb0a085772215f9ceb900d52a38721528c1d373c9bc43ce623520e741490eab407c7c5a37dd326ddf52f0798643c9a6748674818032c3946e08f14992f2261637bbcc0067c2f3ccd367ddd34513f429e553ce28a7681e16e07ba2163786191679fa2a1d01ffc9cc65d29c62b4f481dff294a65207ca0b699430c29d29b4cdb3897b683ace514677659b4a8918461c8102296e6f4bbea0cf7ec1a8722398c6922f4f7811b892c724f3a0facf306d78fdfb33c2403e5a59ed8c9534671741f48c241603fc9b835adf6134632cedb60d8cf0f4907775b3bd4f33ceafcb3586b00b8540e21619c4cc22defae1a8c9724b10745b34c4aff7864b3de8d202b4a7d3f44f2e4765359fc94e73834401f3f4a3f874b8b44c8b6e795e04d8e648ffebe5d90ce3a8c8dc226c0d70705784dd81f960da78c91d386fb02788b3ccfe71ef4fb4f8af912edf6916a3e6cfab00f9922a9b6f62b13481b346e5348a90fa85ec57609bc0fa83d9f97365e7504c38e3ab6ff57d467e2840346f0ed2f459c65c5d5e3983b191927db37cf064fd5bb16c8c264798f631dcda499036d017dd4dc5860d2172ad88fcdae270ac696d2e7086a5668e39ee74a6e5fd924748b5719b71ce02239973d611670c79f52a85bf6eee3ed67c40344252e39b2fb88c312b126073b3d334518b88cc1e167e01e16dc50a7717ef7c9071c879c033d3572a64709b88c08b4553b924dc92ef7968dd67e22d83364f9e63423937e8934c884365397274ffc15c37b9b839d189f878bb1cccc19d4ffa18eb8e15a1c8031c794e60261af297ce44a421933a4d93455b3149d1876dc2367b169005e5b26d3245d8d3a6340ed4cc6f6f0b4b2e2072c8b25708f0e8d36702e3f20cdd4ca1f615d074a4ff46a07ac1511e62741b7895ef7de702e65a78afb3f30eb54ec1f216f1bd0dca2c4039b2f45b4a4f5b0a7b8d1c169d6076fec84fbb8731ba6b83060a5d1375f94b4c03e56c23423b06562da10c7374a50db3aeb206c392371a3eacf9f5c12e0deb3fb47f3989df36de06ab2812c4289c1230d2fac6d165d8db4d58ad09504e36fd8340f362c7db6905a37e10fa2f812270c27b999676623d5a89cb4f7636c7eb29fc3f76728230c2b6e01fb2141ce49f5266019c84e6dab2b0f08a3c234d90e70c9e944526117ecb44083da7993f8c80ef1ac884e09abbe178e3d814e4ec734679259ca4eb6ff1e2338224073c14d8b667f5a637d34ca0cd86a19584cf20a3fba3b41de64e9358cecfbd6f9321c8119638a38c381e2d494f79ef16d5f37acf28e99df6bccff3709133f7d9ece38aa0aa96eb34b6db1913e0bc0f30d684543ec62d3b76fdc37c8fd92a400d0d4e48cd8506dbe5771818c53c45c55794105e80c6d969a332d33c6f16d9fa0dc5bc5bd736d8a0f5d54249dde5444c67e6bb0fc89b916dd7f4c9967e44f17316b4ddc1a79be110e69f12f3fb2ddc53e41d390fe1d4719108cc9bf4a53dc51970ecd9723563472173bcc0efbd8f5bf6c313a9c990a32be2dc5cb4c8842a070aa023489913639db85661784c331337fecac5ac4b248d7548b172794a9c2ad928db7817cd3084593a68906af9a30e8c52eee53d2adb4c981eae9d5fbf959d660f0f901fece61a628f588da8d48fc9fb00f89ed2616372f5e3e607d21eaf9e18e13a09929ec59ce090b428b070602dc6bf1b24e541f8bd16668bb1cf5ff2de7527b9d31888fc767df60790a7a779db792f9fe8ace56e988a7d5bee23f1cb5ce92ec224e9961565ea764951c481e5c92cebadd780ad8b2a74bd8c5f226a9b91e8201c9af3aec9c7d6e5ae52ef9cf3ad69ebfb8648d5622fe545c99c2c45438e1c3b4ef33f90d0ac60f83bc1b400dd4b8539f46f1b80f81b277f42e27fe23e09d06dcc7516736295b936471f3a911f2d9c3524cd87dc3d33aed1b84c6f34440b314451e2cae38dd89f013c2699b20568055f412aed8cc460bf40fea3420a936033a62b84fa9b097983d84359653f780b764638612b592309f36eddfa68d28665c2924fe3610c7283e87b2ced73183f0e98f723419465bd08659519d25183bab376421a492692f7c05196c87bbb5a944449c676c774c5407c08e0e3a3b10cb3574af13b00d2c4659358681fa5ad232811c14c2ae835b2ac5b825f035075dc5ce4f39a38611d798e7ea9ddbbca44ee3d13c00fe56c3f331603bcef5a7b97b44d0c618ad894658247b2ef4eec90dccb52028f51dc5b9f650bc60da15c57f8beed98e74decc9e9b5010baf706b11ed4f737f99f00f8cc69aedff1ad65f23385b941f0741b2b01b0b98e20367aa2caeb7443a128d5cd614d706f1b4c4164e5be3f4c6d46592f31b59a247b843c4cb14c46eee7b0a424a9d6415f121cde345cf26354210eb9ce0f0b02a8473eeb0b624f05669cabcf1c3b24a94271af59f0661d6ecb7345a2e77fbbc0456629db3383b7af64547e20f76ace2b047a1c3e19be5f07609597da8f00b618957421cfc0d33c49d812469b3df0dd587e0780310ff88cd8499514291852bbe19ede9452216515a0d5d86ab2d131c77969bd5db5ec5e3ef47390dfc1e01e8853bef20fadf01f35becd1e0ed90eb8981bc0aaa71fd924eca0b6e23b3ba3a2e177d9ffa1ace211798d458d6985a6dda748d420c26b34d519c16e59c449c2d63aff37d15fe99afaef7387045a373fe313c197dfec72edd97fd05ded3d57739db2768fab7fdebb25e06477145eae892fe0ab0c2278b22fb1e55bd03699536cd07220ee722f929ac51c7c49ff8c5c7e0381a71ae244459161079f1e27918ed9b4ed82e281aa6963ac776bbac9a482aab66261e24e57266540f8acc90eebde71857bd2eab811b84330e7d63cb0b09398094c6d055c63a660d32c67283a6dd03adfb68d32c425a3beff8f32d0e177efd846943d719e974e989d578312dd063025e2e0c892cedabe3d6ca248bb2f60db449e7801ec41c4dc92a8bb242906988fc0687a1275d9b323f5e380dea6411f9d548360ea29c0b8591c5797da53b66ec63de54bf38af627783105ac3fdd735e68130bf63602efb455d906ef697f2f952e1da3ac7de019a6bf86894216b96efb35922585e6d1d66c7a3be098e2ac153608228c30890e519f4d8179ebf8b22dd83f6cb886396ef47012f4ccc2669c9c1b0d8b0c80bba9885566f877e378c6557a60df9f86f5f6169b71358b7616f8b7bdb05f44751fe307e16e6cd15ea380e8a68623dc98cfbcc205edb1b4cf84fc7a1f1d90f2cc498e18dc68e8dd2ec99bc5c07bfadfa14ed9c6d39920290ac98fb57dcb80e3cc8907c19b0d820f205c72c8d23c6b3f249d073c7cb934c990c8c3e485fb2148a664cab05141114af50214aba9ebdf2cef9d26cda0de00e617acd564637485ac3f84742e422b47e2e20add1b672604463f649b9041a616e3d2b1d80356f938f604ed5e0b353fa1b7606c07a59b8a489dc4749fc1cc8fea1cf5b41652edcbfeccc41f55766651b818dce7c34987f8bc8c4d4e98480caa6a9b2ad571611450e32cc441d80c1212e6ac99259633103ccd3c6ca73a43fae1b6155d90de13b02d99fb5293c71d46bac99a249f4f23aeb3b50aa4ec53f2fdec18df18272b15f11c9612c9e33df246e4c40f6d1fb2ca15231b2e4e4eb24f6fe699a27c6552bec8b9766b264a7c9338c87fb9d728855d42571a619970c005a4ae93955c1636289ab997bce645a31e72e2907a8fe8c7457f17736688b058119e0790dc67027ec73a4512ff11b007d9cded0a9f98bbc865c7020310a2d9207dcb33fcc1e8c273741ce04d7d223e97bb65a3e2683fd0e4c9865f46fbc287facd59323bc72dc829bc149459a5a4e1133521bde2943242d05434e76368cb8c6590d396b8aa88b306b1999d8b477d44b6650f20bd34976929647d969c57553fdb78698474e38e7f953da07ba4c980f665b5acadb18ae9827758f3c0f10600190edcd03b4fe03189da65d9b425b84174e10f3d93be889fd0dd317ce77a02a0367a884c455332cfbfae7fbca1ee4bddc886d234dc319d62db983e8d93140693ec9d92ce9b6f6bf0b1b21867df66e581eaeafea97ff9cf0d47827f12274738752251255db64fc29c89b51a51ba63c1b1cdd43747d52338ffa41b972df98af0f0756ea1bf8c81ae740aef3c9924835a9b346b6473a680d3791ecf63add305f980728331ba8d122c777c0d485c45c3b2c99e12c225326c51736c49c58fdcb0ee2c9fc22dcb18a61e7037627392fcb9c9402a33cd63c4f5660c60d178e35c1fe63ef79cafb6770fbe26c83307c8c345813360919cd152c34a2aa09ca6f579e6862d5e6aff9f599dfa6e9e42496b490cb30a905d34c6107a07889b99b5cf51351127d950c81db8bdcfe2434a82ab99a586cc74408547607a3641bd0a85867f8c6d0bf9657463ac39d07fce42ffd01b472811c33a918088a26fa17482ffe03fba0f19708dfd632c334d00e356cff762551dc30f23619947cf41b2d9c7bc43add87a6063d9bdeec514bf320255d2be31b814543c611913d8dde498f36e0d479e4fcd62a93dceccbf0333b988e90460b929e1bf00efa522ac91805cf224386eac80d2a73b3ebd9002cdf6cdd45a6555b7153d21fadab72a980f1ee7c644e06fa6f2bb1a01011aa78720fa2273ccbcd682d28311f910691e0fefe05701d1ecdd26ec32677bd3743d997c691a26981e45ff1209f3fccaaea264ba50c175ea0f7455bdc6bf789031700ff21b346f52a29c34812fa7fcc907fd3f3cd2c87c8f822299318c68fd2a204620ef2e94d507e3344c91b66ffa19194df71e851245027f8f36e5d3cc4b333b2e711eca5fb6ec6ec7dc3e92e938c50a962f692988c72225e73cfd800b9c89eeddb615f347f1b75445f7eee84de2ac71841d433b9ba957e6e3579873cac942bc15ac3e5e56a64d7c9d08f7e7476df990fe026c2eb50feda06de2f6dd8e9f4d59639d1b5d546e9af0fe1c9d4b8a07912fbcd89cf06e819a8e126612211de1bd3e6a34721d38a4fb032dda06f2a7d531977add237e525ce8698ebd9f9bbd727dde4e27f9b718cc498cbdd3feb9c6e603337dbfe4a5ec3e39396c9af64f613e69abecb25ac36199c2cc3f3dbb86fda61ee5df92cc89f1630df38fb6fe19f2d99c0a729d237df76c1e3f55feb38fed82bcf7751ea8f3c1e57f310a4f5c2c0cd8170bc326cb8b47bc9f42c9cf76924d6079444dcb70f9061efd5218a48b41b67fda509846c2347dcfa9f99a22d593748df16f3170dce9c2fee56749b366c60ac5548aaac87042538930c5b4693cb9b3fd283c24671aae4400ceb53d13fdea6947565d9eb82d7052e4f2809fa7685199b20bb2f0db52d7999464e7662bb1b3c131f3e98bd1dfc28ed687faa900611165eb8fe24cc17157195806a789a8755ed114c5a63dedbc46a633613bba9575e573630041b54603311fcdd2dfd593d3309ddaa820c9bbe19f429cf2ff29dca6fc039299cd38662a15cf15bac5939570fb95fa9f37593632aea0dd14c19cf0a0eae03aa16218d82c9f09bdd1ec251a75d4694ee2b9577dbd054b3407ffd7749d323d76e787013668f33f089a808b57ef8852e6e1e61fab54593c30a9b310afeff76faae4ab994bde1845de2ce10da3c236b69e9c24432324d221681b54951d64979265bdebcf39ce30813eb9e1f58fe6e6ddb9911a6b441b87b5158ffd5b209e8bbecff60c64804431ed2a895341e3202cad117a1db786f3ad3698ec55906e3b0ce72242ffd96f189e487e674d5077e99bff018d1acd3deb775f9cad2e3533fe55c0266d5546cabc678d5831f99e11b857609f83caec229d1d51a1e8cec8061a9500b8442434206a9432f1b824af116d04b31e1831ceecea27c939410e36665b250f49363c452af54d508f362e2c7145d9c6c97e13589d4c67362191797b84a6343bdb7d5de66fa93ac5ddbc4157034edf0ccf2e40191c231f3d71093b4e7ace9233f624a61ed347adc05d879a75c119a5c6194c1c9139c3822b355bdb9d7afcb8e564b86a827b28814e69dd4c93d670f8ed615d16d59ba7c992ac5ac240fd964045315e6d106f56071fa95e94e31ec9d9889c37e3435972c8e2459372aee35c6709225d385305a52ea8bb2cb88421e1fb0b5e45e51c601b7baf0d87349150acceb219b11ed5f56f5a33f181323c63a7341d3bfd5efa909d6cddf243118d9881582dc0a4f7d46eda77a61cd19d1462ce931a8ac716daa7049e09615f97799bb07970c64fd91cd7f3685bea4ad2579b89c22c9b0088cfa7c73ff4cd0ce6d27187edf848aa94edd71eb0ac3bf9064eda56d2380726c9fd3f9f58018de09ff222db7115eba7b4e24d5dc03ef1a61a1ba0c6cf37ce5486d4e6b3353ab49d85fceb12a90cf9cc8127dbff9044d79fe08a400d7fe500579c6d662cf70f0d447e547f37c108ce9cfb8f6bb2005bfe72e12cd28d7fd515db59930e6463a0016460c5570710da9fe5435979c5ba8af63783718f65761581a67f2efbe3ec31f3b8e6ac2dd6726b9263c12d37d750281e2644f288e8cb26f87e4caf34dc17e6c7f991e4d746a377fc5582e221b14f2c5b886e7623d31f721e97ad86e17e38c3f735961d8eb06a27b88b4ac298606188c0123c75b9731d1124c5cf7e9dccfa4ab0643a90cc89d42d59da480b14e551b3825cd4c8b76c2f3379570d34cd5c3706f44b3c2161ca1e61a85231cc164b4779f961cb10255c31ec9177ba9f3af819780f6663db1c456e71a479338c915e1083497a1b10c73a02ddbfc4d8477fa9514c852c75f21ffd13e9093aaff7b90c4f0a19bd4c45e662ce5bea4c050e9de0fde1cf62ca57125c1c66366718bbefcfea613f3651dba4e03a599f3b241fd30c10f7c4c70e74879beebe8aacf6625d372a7a7b06130ca82f21f491220d33ec15b1a6111a24d125398166de1ef769086d0cbfbf39a4cddbdc262350dd02ca2f8ea5d638df78b60db65fad9013c27e7bbf9ecf487f0dbf8f386a06ccc93cf9e0853790618cb06d00ec2f34d61ce826b18101e70685fe26fcb117ec99a93e773a44d1b78468bdce4956f1f585f34203e73facb6e7d99a6b006bcc44802595bc1df706f73e1a1fd6eea57080a85fbbc43652c19670e6e3c71bf89ad6e43d6d8fe3f289f07640b8e980368c5d32edcdaf4e51370a9254fc14a888a3ea1cbd0789840cd7cf37eb04f112cec57feec7613cd928c8b704ccb328c81b7ad862ed18a57978d2bcf3ac28c3ded3477b8b12f5f97dc69d0134e70eee63e1ec04706d7f57c1306828e630091b7cfc9d9d0d8186a74cec3b0a2885b5950b7cef0cc15ff32b385b4b5e6fa96619ebfc4af50ef0bbbccd67f70e1ae58de621930fb1b9fa56bb68ad977fd2352322930cfd4f8aab38699f76e73ef29e6b060e638d91f64be6eeb9c5380c3b4ccab20d18dd84392cfd39a9cae8436d23d0850f7e18d83bc218c9c1204b524f43aaf7201e33bb2f9cf9d97c859df02e38ad50d12a686ec99c0d49ee25e5ece51521cb7f5fba98855d36c4db35f862b76f573819d6b9691785d5dae8edb287b12c7fce729834252afd077f95688fc7550b37d2cbef0e90f7989bcc71ff84b95bb84314631f7db895a7edae413967d897567983346ce80c3df462ae90ab6f266828efc3e4b2f90773c663f5ea39e57ef609e5c89fcbf066547809ba75aa20e7d03256bc2fd8bf1c4b97e6df7fe69f00764ce354b2fc58877e948a00089b835df20f4de3e4f8244093404c0ce4ae9c67ec434a9fd72bc0926ce3a9edb86d663f3f9db3545fa6114721fc3db44e8f73404863cd99d73f9c1841607229bee19277d1b1c26bb85616bb94e2eefeae174187301b1e4594f84e877cb61ba91fc30cc74af6c8d5b9da63849b5128c9167617fd5f9a7209bb25e711c49ac21cab1a9bf9b61bbf5be38de609f2c54c47dcc903509bc9e9a822023e6efc7716453a5b0d91277f1725bf4eed57618bebce59a2caf823a569fe037339db195c3d3455495cc4a4c2eb1e8f985476ebb7dbba9dfa9daf7877986bf852ab35a9c8b8210b72a258b7de051f79338ed98e1c3d2b345bfaf515d1f6b1e6f9c17111b8fc4e3141f5b9ccfbd7d4d10ce0873afe7aaaa7b46ac7cd241ff4d9936868ef53d8fcbe583fd3da62c444c787730d983e30a658444995b7c6eb9c0064fcb536f9e9d4c487a3d191a4d8abecec862a5886015598c7bdfaeca3e79bba571401a291544ac6bf459a3b6b78705cb9645a92be3de6260fc6e9846d8519230caba5fbbc595a51c4f712f0be3d889653689ab439b26f162f4204ec43f2a779f8ed9c916d0b56059c6f2a2804d19f608d17f48a3ba76764b6e3f28ce2bb615d31c99c4b476f0db0912afb56785d5c1aa886a59937cdfdc9547b2cc02f5ec62a59eaf1ce3511dd613e1d94cb148fa10b26e71a78c498d307834c197d4a5058adf37291ad88c76323c03f667157f93d50859186450520d5316f9bb57670d97fe3362e6a1df4ec67fb977ef1e8cdfe6fa4fd2a90cd40b1112872b8671bb9450afb3ae4fd70c887ec8fffed8ba7c971f3196d74f763ad85697bb444e7d75515e82edb2d7db09e41c297419ce5cc6e74b5bf0c5c8adea32069499bccce3ac59c6ecc6fc7d81f44d92788e8f2fefcf64f7e0f1ff4dceebb6ed77558073ec09e266fb39dc5305b886f3cdb12e1512d61edfaed79f14d62c4b5f8bf735d614e560dae2d897b27c5b74eb0a64e1a9afd8b94cc165fd51a552c3fe49bb28c638c3af23e78911f6f7e35de13ab77466dda47bec7b24291acceaab701dd99bdeebef17acfe37a46c582ce3385cee2bcbc8bcd1dc675d328f5e27f27b8249d3506dacb67fd1105d2cc6bbd6f80d55e19fbdc51e3326bcae37b70c5c6fc6b79a2dadcff355f3948d2ccfe90d5b1a5dbcfeca7e6dc1ca3c07a9511851f481ced89b824e9318ffca30cd563f24f00e49e37513bf03b7fd718a6aed8e2fc9be21756174c10074a360ceaef48810469f38aec9f721f11ebacd5945b26dd5beea8eb44db9cedcad8268092047d116ebf35d689807693612af9561ebc5421a62cc2cfb30d34c1dc2da7b4c5f495fe5c323c2112e16766fc93f9c4fe27c2b972dcbe64b32c4d335d83ddb2da4bdc98626c39e35811aece93b2db068d9722f6c9a1c7f3e7be9983431e0c50f922d02606ac74ee38c7c4530662d098d5e37cd5b90b458facf1702523d2f53e27364e40e43663ca178cc792aaa1d09a0b786e9d782c0a2dedd187fd57645f7243e39975da34ec7f500e9fdaf0836f1bac6f00742553b7b4f860df2a5eb8cf0a4e9efc9b68484afbc61deb4e23d1067f7d031f26e0e699f469c2018ad1994cd233cd330f9cdd7d16523c7b9d6576b4fed3702dcae643f33402946e14192e7843e4691749a78c59c3f3618c291f56705321af02f42585ec797a1907d0242ebf256e74d775a73eebc2ca0b1d9187345d1031fcb2c2184fae6bbe18d15cef527afd7300de13e55e85cc06d0bfd754617e64c6f5b2bb994671845efc9f6c9cb6f0244dd83167dcf312bd775c713029d46cf5b0620db8ffe2e9e2ccf380f20c83b75ef05c4a79276a0e9d74edc02693984652c4d68e628f0127c1e2e998c7ac78179a1b6ac88f6a418f23dbc5e84bd12999c4e6a530013c49a6732db8b94c9efccd13490ebdbdfb6b69c2180eba00eee9908d97e290e01c32d8641172119e41c36d22ac6165a98b07511a469e96c405c17cca9304e7b68af3a4f03f2769904fe927d7c042fa5b522436741ada6246a92c1281edfcb725685b3898e05d3600da1526c531441859fb3091799d29f5866e273bfe9a9064da6508d24e4ef347e31e24c05bd40323d49d4ade975dc2858646832311304aa6cb5669ab09293760b4d97d0662ea5dadb7b1c71cb6a7134c9f8b0e65a0bb1ce8edd0720100cfd66d26d5db61e3b4616e69648d68fc2a836d235e6c29d0b1ee7940eb877ac3bff95768fb9a31ef9c60df24881d652c4b6fa012aaf7fc79dd7e07ae25d4fd539cbeccdcb612aa0d98c78d799d641b10e60978da894ac4512c7abb9ef5b27a0dd7549c20463d9b24dace418783fe04e09f8175b24eefedeadcfd7dd4d52c8375e3d09933c9f360110d9c2beafca0b4cd9e5ef730729db0c69707e6fbe662f4ad572b67ee9d70b833bcfbf67eb4b9bfad16e10ebc2a34eed4e9303e2307050ee27620c6591ce325611aaba60027f7f5c4cad72727d1e0ad99668d971fd9e2b06c069b87aec91057690071feb6eef9d18b671b1dc727b19013c3056f783d2358a6280a50fc0886603279911c041e9385a9a6971b4e399198cd8267c40e05d81decf1e9f1395e6e6bab9c28e058c4f43e7dd074e64c006e46027203be1109dda8cfe6fc4702f8cd864477fa958021c6b56083d54c7b3f8953f68c4fb6c3d836782967df62861d050ab55569dbb4df8ee860f8609b0ceed9af14644e60c37891be65dca5e07411ad34835e54e59dc94566872ad12acb9e32fd7ab5011c4859ac01d91ca1ef22aa5918ef4ef24c91fcaf9256e744238ab864cf380e196f079b5be9e536d78a603b99c486b24c17f0bb4cfa7591e72bf94cc7b0d7d4f10bf2b7665313a05fb2ee5330074fb73e4be75bb08c931a54b3bf504666cf77bdc066e2fd076d1f4f581b5244a0e7a99864347a2484da2e8bbb516214afcab7e3b66bfc7b9ebd90c839c2bd53629b493305da7098a1cf4f7e05d33899e51809ba7dc234454c92e8a8417869477d8738758076d2e076ef10b653358bfed54e7f3b1f87cdfacf927c1bca9fc0cdbb00f31b9807896bdfb981132c7578760dba3c71e71d6abe24a210b11b136275257c39ec65c6a637c93409bb7dd0334bb092f429b2e0750b5a9e03272f305ab7e623532bcbd654d86831ca81c2b943c9014a3966e0bb7ac89ba2e1c7e5ddab7e2e73f69f467db30efda3bec48c6cc66699655e5c7dd25bffc07d6ff47c5a1ccdba443c7bda18b86ed1ee1f963fc0ae67ea1b45933de2186698fb705f1350d9de10eef0fb11b344d8ab684193e6f0b6c1b96fc69e06e5023419d6010674693fac3fc41e8049938e74eea1d3fabc4ca69ab7a9be94d0924eedf16ce9d67616601c28b059d258a5bd9bc43563a03fc0936663ae53d3a93ac03f49b8132e7ac22e52b694c27c815520095037f37289b0eebde1da448a0648c790e031e49962cd7b197541f14eb3f206d36a0824073019cdfb5fd80d913d1f96721733db98ff3c3fb3f1b258a7fe75f6af42d6eee5a23f4ad9c7fe22f09b96fa68f06a1335ef846995a3f217d0bc7ba30b921c721b962b13c4ad6ef7fe15e8fda67ca5f8308affd73a77ddf53f781568edabf9cf26959eb1c85feb4837d23f856e6b5458c5bab90e53054a6254b1c33cf176b89ee881b9cc473ded67773f6a6e47682d60e66defa47ff37eeb31f719603351bc08da6e669308fb18ebcdbdaaccc45e694a5ce196be44285fd135c59eafa7321f5c7d06fcc605d0ace7bd633522bdcfc4a64268ec9bc664e3c5691e81d0e36d4cf3eae87e3f3ad3ffc76a695473dcdc22c83ba6d1b31c6b0b0548f84d9026847a51cc556ec162da0e243deffbc69a72dc8f2615d3731be7c5923a1ef6d6b54c17d293c7b835f270956925a2c89757d3dc9ad9138288611d8e6a05b1de7d4f5e59f505e89ee4ee7ac4799f0a6287bc0f02628e3e6132a8c9d306a9bb0ed0bfa3e387099f46deb5da1e1b287847cd076c396bb232d1faa6157d95964e50bbc8d4a2f129340419214430262d2bf42a6015912a28faa0a3a3710698e715f64eb9c729eb16a1b70567ba0ab93b62d9664ca8c60303a02ea26e7d358f6db0a65db340996b506bc57db1cf48d1bfab10729f88cb19e08e834ca04f766f8c6cc5308edd0716cd376affd8d069e82196aded99eebba37b181648597e54f08f31bd66ed97c39e7ec9f4a650d684f08b2cdb4d70ae5746099dd8896900c8936f2926fd7435375b70c92240dd0b82f31e640590518227875d6cb4b72ede2118388682cf0deb5818ac6e254112ffb536ec32884b3716b5237fc91b9483f5087182cd7d0630ec2c828e5a4cd6d4df1146afa96b2bac5be230f90c38c13ac6b925bbcabe44f1266bd32ae807465b59241db6f299817bc1c8fda3304bca5e85ec6e0021ca38aa5a5de3689da4e90e14ead4d39f21be89ec8a05e45671efea8eae421702b970cc97a6587bc1e948536f89b41b967fdc31c645d6cbe19500b9fcc1b33b421b069cd9e82d10b059c10da619d10d7aecb2760bd07bb0800c108e80c23ca3ba9afd0b465470cec031d657e23199fc1d02e62eda19d0d137fa379cd21f714f12a5b304903de92c13957217ee33e50c990c4a2770dd80e70e2ad325771c0f3f026914a15e62cd13608953c62893235f3c3da745e5b8fa05a2ac43551b10c7845206fac3d6702f310035a5dc03073820bb286614c35cc15ebcd331ebd173014a551c59333bb714f1d8e12f9156efa0e009675491963581bf49c961f733a12e3906dc63247bcc404f38f5d975be2446c772bae9866492ae1ba68e9ed87a5f7506ac85cfbe4098f116789f55ce5547cd117629316f90ffb76b868ee50c471730c2163eddbb365ea6bcc1127483b0f9a8e04b69e7119164a20a19aa84e7ee377dd879858a6219b310ddae08c7017b87eaf49d79811a501ee31778b2da8f94c9db4209ec886b60a5d8115ccdf70713a8c9a8f5afd1134cba44b0090100b6585d86699711d01c31f59e9898842408011ae11e2f437865553b86617ea9dd09492abefc9e68daa6f2315cc601f40bd3c05df0ec24b42822b2afdd74c6bd21f6c3648d328e3b9cee69a27a1bac5b89fc0f378ac9df26c75ae5033df1dc7729fa279d17c16b1f3494cfed927f89d5e55eb36095337d8fc41e1292c8af64ec7e8b958be61d7b5028d0a099844b2e274e847f9b10a5b8f4cc8b270a09553081e1409a021a0b27579d949d9764d3f06b9e0dee5533bb2c3689eb2719360d138c57bb0f17a0c6840e7a16c4e05f430f71b3750724b3305a2ef064da6a058a4218eb0ed90c42813e3be232857e01ec79c4b9b7c94be59609d26da894d100378cd80ec23161191dfceb02781f6d6455416418b85ecc6abd8333c4d2276d770a72c92c10727817844c2f9d53da507e88dc8edbe88a4ccaa13c44f45fc19a7628152d0a31e511872ed8f65b22e6b38f494d80030d36a1243237a1a7486e021b9b09ea1d66fe62499e417653c277ceb82ed46125d0c788a3476ce25b52cdc2a99e0bae4c225cf69794fc97a6a4adf4fdcd30df0d666998efd3f356003e8d9b6570105be0af93e916653d28ebac824d17ad7b037c77b73cc5b817f6bac1d83504b9676891754e8cb045913e0da37b87b99d3d94eff92e2ac3341e9b71785c48de0e99b6c62c927693fae1ef33959953211a20556fef43618f5784aed41b13a1bc8044974c36064e675c64d2b9cdd06a3df966f9e06a43b772920ee04664c31222ca60845d8a58a927e20b7a722d6ae6faed183b65905f10a3d5889621ef5759fef7e44a32ed1122eee7c2d2ca1cfea2608398659cba87c1633cbb3de4edb5535d609d3ccf88f58528c2dd852d3d313a0da3349978dff4ad9fb9ad4c363ebdab3fa85db7eab372b198545da3b84b3848cbd743b11bc43add6765d799dbcc693fa859c663b73732397189b96c13df28d8952c25af4ba3b085441675aafc7da39926b7695c34cc8767db2973d569573b74e0d3dce9d35849cc34463c4dd8bbd5c90a2bf72bae275cbe41bcf952cf19955f81a95ea04625bfb44c2dfcccfae13877d73e73641ac46b716d54e5a46912eb0bb0cc5b3784d1ee4cd824455abdf73c88f9b3d993c06fa3af7c474c9fbb6e43419f0c292fcd770abb9f92df1e598860df1c62061be35d202e15873eda9c45e229ee78f5a1e25afc13ee5bf7838d78359cd6c91ae29f38feb5b255d3a6b127b364e24ed6f8d69831babba148d336ebbf4e6ffda395b87fd97241e3f2bb818e6cd327935026c7fa3f883988bc3a6ef30d28867668972d6b985fca66e6c10c1be67e33b61a8a2f6bc3730294fd2f3737d97b4ecfc75b6d97f5df245ab4298f35666af28e796c1600ce66609a228cbbea1ea3ac1ba6f4fee08b1b644b8b44deb2cf8a766e49fa996037481c7f54b74bcee0649104865a848c4734c7a9fd23a8f75b5a0e9b6f1fd9dd788ea7c89ea3ec3796e93bf479e6da939cfc4e186939b7871bddce291df9e3c29f2555eb05ad4fc0013e489911e874a1ac85264f82fe94bdbc687cee18834eca670eb596219f44c3a783ed185fbc6fe7a7792e08cc4dc33ef9102c859b364d7847a8a3f71c299cbbe2f3b930f3034a9f2d771ec7ad430035d63e0134a88b6b4f1adae0602e39a7f6d10eaf6bea72d0909f0f72838ba47863412ad37cd7ca3d813006d8e3667ddab8d14571a398bc303c8ef8a64af6decaa0aab5940dcf6e903e73ee1020dc31a80828d07a463e971d4de6e4773743f983fdc16f88bdae95eea7909f929c3cd314b385b12b5adf970a868cc3dd517b9bff8a6afd68f3aecfc0fdea1ac8ae65e65a57fba3d863263f17e485e639679a6835164e2e334ba751eda1006bb18ec0a6e2ea11ecafa2ce5aa2acedca0dc3243a9d5defb463c0134dd927c81325b1f1b2c91311cd5cdb4d1b662b6fee93e61aa96a62bf04dcf32b88f34fafb70002b40ea75ab903bcc7e2fe8f32e269b249c3676bc1074534a1a559c1dd0f5499d2388b4ee127dd7ac1d85e8903e7a0cd927a12f18686ea26db6eabd96bb549167419818c66815ac02689b33c0618129f945452273f50be6bca29c19820afbce79c631209839c53987c197c8ecabfa91067e8a8441a8745c952a2921e6a902bdd6e459803d40fe3690bb47bc63d3d3036cb9eeafb2a35e87cb099ba49bb0d199a33f5fa259b376311783e870441d305825b522f3be768d1e50d6b806842fbcf2cf41ae19d0bc82e722caae8d9f179b1859607ba7c0b3e57b81a42c62df87966f853617f4f3097117436b8b24eee0fd6e721e00493c335a1295d1a02a0c77bbad3eaeb7328e392f4d69426dfa36e90e78bb13758db2e61736bbc1bef6d35141aa6ddb0e2f6cfc449947fb195b18cab1033ef9a79fc62d2357a06ac844177868d69a94eead6c49113bceff220d3aa6310e06922778ee30f651a5ba1b869ee37e823987a5a83047df8cde9d423fbbf65a0165a0a9fb410c8fb86567668e5dacf4617948ab6ed3af73a61a6ea9787415970ef6b1755bf465e328c2b9fd19bbc7f3665ee183696f46c783650c37c0287138418265053a7889f8cf93e3c988d547f50d74f48ca8eb41971d58bf017036638f91621af2760bfed45342b9d85cc5dc32963a401ca6dba702fbd714e4ae18e21a8154008a85791c1340e963a20999702ea937ed3b24d43218f400ad0632c13ae85f81661efbd513b63c36ce51a3bf65bb746a38c1c8b6469e082d8ceeeb06b8e683264f0335b37c6e0816dce378039101c0ad0a47350d8caeca188d6c7acd60bb5cfb82e84ab154117f4f83db5621ffa8086fc5836bd884a38f778891495c7d36f5d328c61a375bb4b734c2c588f0081f8f2ce51c793003fee6453baaa54ea06a315faec36c0992b288192f68f12e5a0f5549a70e3d4a5118a17533cb7b09d42a83148584789ee7a548e6b3d8a6d19a4eb924ce5a3a4ce81999f9355d6cf1cdbd6230a7f84ee0f947a6bb561e472326eba7cd5d8f3c8bf5e3dd94f4afa6da99f504722db9ac95839702edb2719d43613d0a91bd5e59234b9b9d59ffdff9ee2cf468e2c3625d4d810e281d31835fb70a45e12824ee6f5a9db3165f069a16341c92f58c624789b0ee1c6a2c411aeacdc5c5769f888e4c57ebca9fcc793fb43357b4e58b80c7239f8c09ce40ae9f20f2c876325389edde9c66cc39957d147cf9bd18f07ecfda7b47945ecc4d0778f33ccb2b69fb1beaceb6ed4d213cf18cf97a6cdb84adfe5e562c33a9b865ac680f5f70fe291548b30456d731ad3de09b65d402e21b031c0d77764b88f32876be3015dcd1b54c361f2843b4638625a3016e5c6ae6917ee4666a791b1f3bcac7cef5690df5d1d5949c600e0b89d84a1803cb364dc6b77154d3c9d1e619c15ed0483a8934c0c2358fd9ebb0baf63c92175c7c6aeb0d4a46344de4e036714a49d53a2dc82f18194e9962cbbe0f5857b1a38be045c37b4d3049c8d22e985b8e102304f336f3f010fc3d042b7be05aeb4af9596dc0dc7316f0df52d040feae7d776eeb6c49362bec7ffece19725a13cf7f66f859a81c0266131a3bc9905f83ff83ec891454a6681b35ed97db62bbe1da75e43fe1fe33c814ef17dbfcf994ebef08d3e49e7e2cfa252437d4db3b7437aef51bc9be19f22bf3ce33e0f8e19a1fd45eeb9e7b4c6f36d5c24ea8a602d70ff0cde6624f613fd9fa3c66544bfb7ee02af1e9a25cbf13e3790735c5b274abe0adc0aaead56299d38c427f8451b54dda3ef5b7a2d29f624833e209bda72bce789b78dd3ae873a0060ff22e80a20cf8892ac986ff99b7583ab20739f36bc4afbb8c5997b867eeb213bae7873385fa3408bb1cc0fc19a6bdaed80a52bde1f606c73e71d6a96068e1571c2d5cce03440a99eb2d654592eb35dbe370593072c6a20f69761c1cec8802735bf45fa9fb5529b32ebc060cf012409e32a31f558e37658926c6db248fda2c51e4740685f6cd30c39e744767037cbc870c3713cab95ed7ad6c16192611efbed5eda7ea1e619c35f7abe48ed39473a1d88fa6742612fb26280895028ee0ed31774da13ec001ee1936016c32b0db43627d9ac55aead7c104a4abe457b65e08523619f21bad72ba98338b876cdd6af47599e499830f429dbcaf1060706f8d71b10c6a36a8bee5de8e6a1d93d19c438d71cee140fae454ccc2dccd96724a80b3e5fa44d735249947e0a1cef43426ea18655e1a08cc704c9bc607f7782987b60f9a71ab4b6f54b2a6319609d35d97da34e082aa9e9bb940e3f08fbd9ea80cc7509fdad9f36f36c834a7c47a636e4d438256acf7b800cb164e25808e00b406c71619cd354dfa26ef07605b4e484c53ea2be26d9af8be9c326df227a88c7fcd91cacd8f69a334810bacc091e67822621d9748d3b215ef400646ec74739f172244d13b18e715c06c31915a21fc05e7b93e8eda078427b0f365900f2b5e471cc6ed92ab79ffaeb9207b360f702773cf12591bf564c7cd1c6ab278cfef5b313d40986434a323946f56e3973d012ac59a386e1d20138226994abd6896259a240fe2d328c906cb20ae9838a76d3ff4dc20d3b7d07821e768af24a020d58140253a19f3984fc9713b4d6424daa65c3806788430529087ad436d1be5b1193246834189da55467f3140be8086cb05b8e06affc07fc670cec1be7645ee1fb90fdbab37e065d9533ad33c9c90bce42534cd1b8e2878be718c24d848e40f6dac88fe05b3fd51e0126433a7609060da1d651ae1ea01f4cf5b7f7da27e4d9b334f19dfced94a8db71d180f22b690571c0178866faf20964be29e9aca1dc81641aabc881904e96109d1d7c0a4522d9f24ef4e23f3332efd0e648b912845e1c59316989c428668b759d9851968a5ef9184beacf493e10edcda6af36b51e547d9e25b7e8e324bade15144dd0f26a816919b1d59dd94c9d3247c8c7b2ca8af59977c350650dcde639a234b30a7d8adc75df3e8b8068975603ca86245775393f6cf67473dd91b87cf55e11633447e46c4074508897c674569d33a6b04cca521aed189674b13bd19dc26c436ff0b10d9e5322e33e840ee6eefc6a8ce3e430af40730ee057db609a53dd192469a26bdda70ade364bca35f23f74073847e8a465a7a0d2bb84e213d23b8be04779a60c708c0452b6f3def9cf08c73b19cd3ccfdc546d9fa334a7e209033cd4e1705372a68812cfd13ecb7c8642e8b67b99a3d62e20a965589fb8e851c41d909e51966281b9765ca6a27d1fc4e71c1c1b106dcc2ad17679b22ace65c21b9116adeb60efaf6b9032654612e1344c08fd10e81282cee2725e98625c32ee23ba3ce984841b77089a675ab89b0431ecd92fed975bdcbd01cb77388904602febd70b92c8c2260847da0dd02dea5a47bc3bbf2cf7969fa7d1ef12c74208df71634a796ed15a561b7739300ef1b613fb212edcf5d9db33dddf0164932397d87a5a1243c890bab1b4301f005dea09ea8ffb600aca15cbd29f04de18e275111c488495a2a107cc31eeb75e8dd0dc80cbff624d80cdf08db05040c9ea4c034a398d6879f282dc7b4b833a01d095dcc81248669be28a3c6531bf1d39dc68837ec9b0c9a06e31893fedcc4515b4005cca2ca163e7b59cff4e789f02a47d02ee36a41be1df2fc5aec1976d102dffce226c7f2704952e75bf3ef70966cfd565ea924e182717dacc3ddbb906a4a697bec9c8d3987de3acfb0ef43f10593964c081e48d63ac99356cd11d3da8d1b7981a559b0c2913a9f9f23d430a61258bf38d458c72ff1b73aac1628bf1a7519930133d99517c444f4b4d3a439ec7dc4deaa44d2a5df769929df89c21d06cd16444e33ee17ae5042e5204fbc6dbce64b395b883c44eeb0d85f45dd2d3517982ed190d435c11e05e9ce025fdbdbecc89f4b5d9d655efa066c355c1746f67724efc86d61ba83dd6acac17f88253499853b8f8210f0ff24483fc20b1f8e01d2694b50cd3f6e431a7a8973af1834083a664b4373d11545b308e759a9f855d778438b180fb6a0c53718d8c863ba207d734ed2ce60b212e29f156cde61bf504c2976de0bcf58b644e3ce18a58e020936dd2cd7dcba1b29b70dc5bca0ba99a8edfaafe3530cb722b2bef04da02f615025d173388003d0233cf91fe44c08515412d603a37e09f51bd3853ebadee5dce66010759e3b449bb7c63bdf3dc1927290f04893e5160d1c99c6044bb22ba1b7cc9fa76af9e5e2346a940b948ec45d8339adc56b26f3657bd10fd1a677dd4264e92ec3bd37cc18bb8c9c0a5d893df2e234a3664180f0af8e208daa6973c30459de6d4321191bbaedbcff8731374e1e770da592e5a62cb6649fb0cf9c722799e38dcf9668763f0737d1cab33acd68b4fda39c83a6bfc32d97d997cd5c62c87f80dd3e246b162b9705de84db7737a146332648c13c2d8fa5c344e3e25c0fd96f3c339cfcf6281f94f9e125fe16b15a3b6650c33caf8cdc43a87cab2bc1de31233c01d56e44beaac69ba4a9123773ab3ccd18741f71af71e184917e3112bde78977593067dc63c1fc232ad38cdb132c71ab32ef33728b22d7296f5a433eca94c7e336f900d3a6e03d792816e395e2318a12cdde7853dcd8557a8c016288ca2744bab6d8be22fb0a33739064fe477db02d7b0d3b4b4a0c48928194df2919f014e3e730da14fd86b65cef40dad14c7d1f7c91a665d2064eaa7747bb4ec1e2b590141a573b49db10c98fb6e68ba23411543ec08db0ee74c9135fac60240817e9426dc0356c1339883a1c303bf6e9b3d7f47a661b210ef9e8c4d373588a7cd232a5c873b4eb2518bb201c6512bd1c7a4ecee98f39da0abbab87c681d16cc603b571ba60d010a4362248b81691e7ee2d697b889574d9638ba3c224d17e697be3cd068ac1a43bb7b3663ba6d879827109087fcccc56f5e248f6d621764c552e2fb31e658e2d3837a13f39e8c8866875cf62ce3a66440a01b97688686f89b3c419fa6bf392b5fa05cdfe28d965d6df71f6a3b13e96275b9b71cb8d67d91604f1c1b493b6c9fa7969193cbc19249d334d33a1025beeedc32e79d00d9e36edeab1ce3bfaeb335be889a47fbbb09c61ed3c557fcbac2aaf77378654c87363b2006bb01c1e85164990b4886701245b2052eec7162095c9d54fd914497a1ca4082dfd0e246957c223bdec235029533859f42e708ce5cb7e25047b203da4f9d9271355f1cff0264b7836d92365ecb07753964da2e0b53f67c9534728be84d00e02a952ac9fe4f5556d6c6f4cf9c64513aa5382affd9878c3716982f174b07bd8e017f4b8b00cdd3edcd7fa9c2b8277b77681427bc3f602cdd08dda6d95b330fc32f6e50010eb46dcaa6032123d4df26e9101378cc07c923cdc8afd68ad6777b20c6886d436187cce0442cfe0cdb2be8c52e292dd7762e239fbb7089845e17661fc4f66fb121b51365ca11cdcb312bba62a8ca58a2d9d65f1bf60cce9014545ed3e4448393274c5ac87d6b4e363c93af2ccf379fc30dd6aa306b19b67cf4ed3ba71e0f8cd5d330e3bfcb45cdf758b1dd4846f2d5b07a9a33f46b258a81ab14045fa3409c872e7b412ccbc064eb333158dbce7cc36968de584a7a570760df86a05b907419f40fcb1871cc2ed78a35df1766fd062cd49bee59022d2711998fd0f5c372dbf03ec5413a2f8928a60ae3ea40a82956da764858ebcc7f46388823c976f98be00513d16d20e20cad1e204e3ea58e71cde9d75c294799702843b68f9d785c8b32cf1be7e7eb0a229b6cf824c2fe0cc4d436f43ae0af3f262e237ef97cccda514360fecda810197d4fbc9e852e9908bf10b86eaee1991ecaa5dbf725774b8cafb31ecb9949c6f10f15fc0d28d721538eef07beecba28f1304428b1355df34c5efe68e3e0c19cb26f40266ca85eb81fcda542fe473271ffe2f98acc92b9a708ee1d214f79829c4bfd32f3bd5990b4eb793289f3a62aa351c74ce5467907d9b0be72ad718b9e458678fa36ea635484ce7683602cf84ee759879fdf81b4e92aef80b6621166e5ffc25ceb605daf15d797c8db3bf0bb87e4d3d0edc5194ddf76d93e3fad13dfed2e842b7fcf6734b5d900c73b77284b2fb9e42e1bb4a9c71eaae90baea9504cdf2e9cd403ad84a4926c9c45ea1f1bdb5eea4411e5796dd094c36485800bd29c05cad6c57c7d12f4eb799eaac607196b0372b839f52bd39d81a725a13a578a2eb0b4304ab3a49766d19342990663b3fc29f6f6ec0b6047c9f32ff8176a98bdbc1d26453ae2d8ef8090325f2b866cdf6434084ecdb639df991d400f2d713a2c2740c38342bdf568e0f6caff4aad67237b27ecccd56cf748916c32ed7187b155ee85dd2aa98ae3c178551aa32869ae5e1f5c9b29c4755d291f93a5803f06b8404d0beee0a528b51de45db560dcfbb0fad40f1a25cd8276d36a435a50ce993583fd3984e01ac1938d49b74a2102735f87408b17ccdab661d02240a50faef63bc975b893b3f6b029e4cf316a10709e94c74293ea0db158729e5ec433c78f06071282e0a1ee754366591058bb79f381b44642f916342229caafeb54d1c17e662157fc3690b96fe0f9ce9f317e643a3ad11d778350662ad10e5fe00471ba7d61f413c8e7d682739cb7be3d856b08a6b5b96c4b1664b1b1e00cb24e49ae081d5bb0bb364b0e6ceb6df321d0e59a86c923c47f8987fdfb7fbf10496e640495c31c1306282331cc1aeaf20b368940bc7a075a1bc80580c6d14d46c9a42fa93168d0580cd1c317f96d820222fe93251ff24d6aa524c182c99f44c0f3d540d867ab11a49977b99d1e3bdf24c01f519f746124168373e27c302f23029f4b1c7c8f5c01b9f28c1b62e89255dec776431d680f1a458223ed19589f9622429e5f3d9c060e798dd9257c35033bd3dae823bef194cbabb077acb447107c456157b48e2a6356796cb57eb83f22f5b55d53d7288364e38c78ac41d61e84ef8a76ded86e8c6f39ed96a88333c25843ed19966e331cfd8bdc248cbe311441c41606e8b34cd8264e87aa783d46c8bae8fd00688cb3647932cd9e3c52cd734292569219dbb99d98d12f718adedf1d0113faebdce7e853ebfccfb674e5336f9173af2e67e30d059d8410e17bec6f7faa16047ba8a6de694c9dd85a0606f469b7499a6dd8b346c2ebfcf9e98091eeeb8c20620a14cd2a6d2ac2aac11ba6b3a22990190ef865e9348dce2e9d3272e05c45c513a542c3795ad4c61e500fdc538f18c9f4bf2663102289bb275fb0cdb9578c6f36b48b5815adb44e0877cd87c6653f2c710edca723278a04c1e6e714d1ec9136c0b3ff3580fc8b34f7951857c7695720a6b4fb469a3704e199f7591e6754657c09fe84d334614738fb727a05ba4663fc11f0a5c4d84cc8f73e5073286fb3d3c6834c5267a267bc0545701c8eed68a0656fb20def3749ff08fba1187f19309e0145ed90b79d236c235038d1ab7d886879425b51a1c2da1342fbde88e66060c17afc18269079b4dab35c813437a12ccb4b00e99d06092fc429925dc11078b234c081ff63175782b4895cd2469e070d1e14e216e6918ba5dfb3d01ac16d6b3f48c3387a52e74d10821d894deba31b939526cf53fafa84effb514c30ccdca6e4fb6a90b431068572c79266f9bb47111491f91e18b21af63920cc146c8ca1945b63d591a45b8a2a4560eb8c9c7691843cb83e91d106a087245bc6f74cabf4ccfeccc9633aa1e82db33ef5a1b05ed3967dfa2d98561cec9e7edf546f6618f748f6cde21eb7aacd400521c6a084d464cad64887a884aaceb85b16ccee32c7a91e8f0a74f731d740674e60b208ec64d8dc56e9534d9f337b5ca629674649336e159ff6603a2432b04593d22e911677a93ee1f22c985c73de522d7877e80fd3bf9b50a298fc74d1a443cc6495e174b5e1a25f07619914dfbe53e9bdb85f27aab2873b17dff9913d899eccea9f26b1b7bf901e5b9310c256526d9b773bcf3d75c1550b811e5260015bbd8a5f6d503b57b9cc2e761e3ac90dd827e1cd91e88e162c7bb3bcea8e776374188878842b46fff7ccd50468f2c7ecf784c29e328900a2bb7a8e23721872a343e959cd0e3201b79594b904656958932e6a0f54e53eb08bf46b433797cd92a351f631838c518963cea3011b444350a7dc99e21803346a02a09e747588712d88e79174bfe5cf6e715527ceddc9e5fe0f89ce2e5a265fd734c0066a33a3aac089688afe6df0dfb1c371691000c49e02573a946d00dc93b1182dbe5d45508fd072bcf45c5c3e0ece26487b0a29cc624f4b31e995d64846b283bdc44df811f75aea106628344eddde8cef64201b7c9884256c9472bf85a4397af053b44e535f3df913c65a62e863659b222b5703f8db040f96a07547c64aff7c10585d875ffce11f629a64c23ca38ad36dd45362fba8c845ea775e34cd04fc15f4b3ac756803b158b93c41462258095c9c43cb1800accd66a41710696b6c2eb2248cb202d88644964901db624bb03888b63487165016e55d11b62a81408d46afba26bd0323dfdc392ad0b580e6e6d196588dfec2b9992fff8645977b27bd0c67ba28b890e78678693ab746e5b21003c4a95d8d6692e4de85fa79f4723d193dc76f24ce68656627c15bc7f1e68f64e6805119f7ee66ec9dddef3acc4f219ec1f504be33c91ce48c3e217e3b9030ce618529fdde3ee9083509618ceef377b32218544e49e9bce9c5805c36b2b8d992cd7083dc54a82887d88d334fb8ff4e828f8db4459a265d324ee5dd73da3b60da705f7def5bcb1f54fb94ac7865cd043508b8d94e4cd3778425c414215741ef79e6b9a7209ce8584f83651b66f9cbe542b9475496615bf5cc708b4cc095d1af70f877858f32e1a95f4c67cc6fa53c67f36aa338c586e0a55abbc8e1660da752184e026d9f4601055585a1233b02f3e1443337b5cc3052e035431e0711811920fb00088974472b70cd034677525861cc27b26d3fecd09dbfa3c3398290426e1562141fcce5c0158aa54e092b54095f3f83ac16619e0b967ac57aa16d396e4da758b55dc35f20ff953ed5ba779879d43c823a633e41ea7e948436d9b862d52ece5ba358119cdd96df6818dee81c4345d34297fa463db931ed6c784989fb7d248c317da9a7f441e3b81d3ee8937e19abd5f90e5d30e24a2f08772e0f709f8fce30d602237481609c4a7377e3766c4737ed93d34a639fcb470ddc8eec872a511680e2a023bb60c971a85c595e7dc678aec074843bcec57e476a35463d9f7d2b9ee3a6c8cc836da9abc223691cd36a6dcf780d0fc3042765cb535f7967763d4c7c4cbcdd7bf98027f3cfb77a387784620e3ac1bd42dfeffcc7c57489863813f434de99fe946293b2ed9846166b56edee0d8b951d4cdef25ec56bbb732cec7c743bf48b0328fbd1dca152d5d2f26993eb92f606a408e96e34c018c2ce39d68e729638c3cfebe33f070e1cc9768b98aac1f06518e70d28d466893d6118062e2fe13203801ba479f55273853c0c846e09b475887e17415c08c3e60cfa1d69d8b43c34739ea7793e38f78a2278d3e7d08379a59bff8a538b998cb7c7c721c302c8485b2fe966a4034e32259b8ada21fd665718fd4016279d2244d3625ccfb67d9790d6afa8ce1d6418cf7689a34dd5fcf98fc4059e66e5ba018b9300ccaf8efb07084e19b003b9cda36aa1b61f5b0b5fe1224ddd05449813653948028bcfb6e764c3b6618b90fa9de0ca3adebf4c6f93c7ea400e4d2a0022b321d12e416646ed99ee86881babd9afd5086f399af3cd304cb93725f787e4a124c998a080ff387cb4caf8848ef5663ad47ccb9f289c3b7d02604749b54dea0c51119a248fe68419ee88bae3cd457c2914a8e330b96919c51475e932d4fd162ca437683bafec0e32d29964c8f70388cb99498a9de5b2709330d8f7a797f684d867ed7d4368eb26c16659af0de49c9303bd3266b3a297853e039e4c9b33ef0a7a349a77b1910c5d0af461d9155fbaf8575a2f50535d03ed96cb5cc1462cd9ab2fb877a3331f10890660a90ae91fd6d1116668bbe448e43573be24c96ecda291c71c65fa7f7283af5ca8d57aef866ca050d761e7a8d8606966862cd64ef33ae1977bfd17035c9dc1d9d70c9b691b533cff57240dbd2dcab6eb53f0cc4355ce0327c25992c9b3f9fb30d4d6f221bb141cc268c33cf0ee846353f9f95cfd9c4f2ac953dff8d5a7e437e64b73a47263781b8d6fc72f1197f4efcae664540a9cf75a3499714f1ef697a29b795d06eafc39a44c82c6bbcdf3f91ee2d733cb905be004fe996688d87e2152ae700b0fa690118d10e648ea67890c05c08f03f398550c7ceced10ac9907ec13244fa7a0ce642e9936660c6318b0246f9c4368343183f827df33c19f199ccbb6793102759db21f1ef345a305312689f1363be03536be60617c6cac7ff5adea289fbcb287b96d16692f71fc14ef427b261ceb6676c35d219c32f423559c57ab0da267ba77b8f96f7d6cdc6ab92ee61be952e2e049e725ba049b8a9dcd214e9d87d4037ead29be4ecb38859b5fb70df720792e7baa05bbf366c814d60364b819520c837ebbc584c0d6319b1b59ce37449380ca5016fcb67d23d8f88e520f415e051e16333137203a77e3f351f90a9ecda4e935a37966e53546a889e7a51759c5bafeec196789d12b044364fa6ca4c12da9f904ea0934c8dba11965087b88f9537adf3e79661865032237fa021a3b19e9f5b0299e45d87e615411949e544531ace0cb906d87bac91ce7a473a571bb1af88e40ef20f8eb4040af61ad535d5f612f03087280336d953954b92eca7d4693d6b84737f1332f409f2abb1ba35cc6a36d26c308a6e67eed79d054ca79e6cab24fc5c26aba33edc312eb134cdfa1d24c21f357f50d13d62df5cc45c268e5382e7001ec9942dc97668ce76aff9e20d951248072ca296354726f38aac9cbab33e1ae87dc5fc0cd435c91a6fd8f6c020a7467916e9b3a9ec83c07014149d13fd7dc6b86236a448b01dbe69777a55a077c7f1370731bd60f1b5c88f7e992786ded3fe7fcae953a20f05f299a233963bc18ad30e88334099bae20a9c6b9fa19798f44fc1b670733491161bd36cc29307e77ace823dc398fc36b64a4da364cff7599f480efc30d538630663936d8a2f43961387dd44d56309b693ecd0ff64c3f440ae5f02a42b3cf23c912f1a903a3158b440fa77aebc878d327e8183ee61d0d81bad4c6b7f81374b973a2e6cbe8448c6ba5c37bc0537cca0f46913c4e6e62c5b780c83bd0180e6cdf0fe25952ae2ef586b862c8f2ddba76740b86210924831b458db0f17271aeb1a2788ea77b4b26e58e74c7d9afccd5ef5b60948e576deda867942deb1131caf08c61f2a89273858ded6f8e664a5255e7f20349140cd36d78333c61ef018e867b98d73729716243d40dc338ad08b1a7f3762d7346e0d2d67177be57254a0f28ecec660131c458f49ed0f647c3ac099078f7d182e05b4d5555efecb8c1fb839e2645fe934fd993e73b366d818668aef7c17f668a3ab1fc39cc67671eb15457ecc2cb97797bfdf1acdca200666ee93f317a3e938f13ef9c6d5424ed3945decbe669b7615dcd5ac99d0308323d3c9226293a0ceb77a82e0cd80b526cbe041b66be0739751f3c9f826f67be969ef305b02209f10fc6c707800b38e52a60b3bbce1da55696e689d10c4dd67f495dce4f7a0ddcb348e11e9bdbfc609fa4ff0d45c49340c5f476830199a7b95f5343e4026b8c3a0b5d755ed3deefba1980dd794fe1b4883d6686709eff126483749396248069bc0552c4face9c53cf7ad186c41abf3f138684630c112d08e01477f8bc2c966b6d544c990d27794572133be621143a3eb14c33675f622b08c66dee6a53c5bee3bc778916e4df670b2287941d27b9d9427eabd4d4d222d9fe6d8c2c40e5b6c0e125633aa9a8ba88c4a3a43fcafc7dde7dc32e0594b6b3ba630d282d4ab10299cba1f145415f544ee76636ba97b90a38433e35857885f326c1dd44ee0500c8811d60960569e9b68a664432601df1d44063098da698c8262a92f40f9e685e1a06b0de24ab0fc0f652f1e5a5d708955d92e63a21f2d8d505a776f19f7c05b627c94d5f3cf50e4a23109da605c744d18df2d4374a79036617af88b2b9ae99668423d199d38059351c4b2458c5156bbf718bc4e48fe1193ff78ccbec1999ba51bf575e3985d051a218a1d598a05d29109bf7e56eb2121ff5ef28be8d1712e89a2877161fdd3da462a74c39077051e15f7154e95ad57076c1fdfb8ccb7349791ce4920a492e19de03c634636c59937aaba39fdffe4ea5571418ce945d16d017685f8ef2cb0e799ef54a146acfa92c7ce3631b7a18a07c65f1dbca1c88cf61ddec0a12ee9b6c961d520d61ed6bc4e9a7861ff21c84caa8c9daa38a09ce1f616d1b0fe36bcbda8a5b91467b8254c8bbe84dc363b166aefb26b66b2d1b9926051b48dec7c358e7dab9eed92e7411d350dff5e259a1a60c306ac38f99cd8f48493cff92b347b1b532d61c52a04ae158985d7b583be685500920cc096a8ce07fb7d3bb00867aedab3660d1b5ba7fae8d00042b9cc44faf5e8cf2c6a1b6d6d81f34040c5ffe35dcd0e465bbb2d507941c861ac0c0708e660edd5fc85bef31963df8468fb6283d2734dcb7dfdcebe75dc36e97a851853c7393e18bd0e4d5670274708ecbb67999fc27a0c76e9a27cd83fdddb8c6518a76cb0205922c5e8f0319f3d37ba3ad988d7d47d67d9f311bdef216956588306c51fe37cff34a6336ca9abb8457f04d174daf80fccff88b183bad11c22173214dc008c2b4c5819ae0c5374bf2d58af3df6b4f7991667c4b0db5c97c5b99be1a33ccd6efbe414fa6d47775b09f441360d936b5f2cecc6f9135bd56cf325f0391474b3f4c51e280edb00bd233f8de6cf83db75dda0c3ea2da76022d8d16e4c73ed39b6946abd25ff349f9357ab213e1cf76a7d7a8b9ad952fec7613bc1c632e62d366eeb322eed08f95023020d369ae1cf4efe2ea2bccde1d6867e79059022b555cd4502f464e2f4a994c7d3653ebda00c22c6f96309948345cad471980c0c1446ef1fa4198390c9c915740c4c9f768554dbc55012c933a51328f0a57eedbae1acb23689e58e5f1731d00e4ecefcfb01158b00cf1a31df934832d55571fa24448e7a7d1c544a52c8d3815e41af650275cf9ce3816a66dcbd0c9867109fd3a06f027a0b9a9da16e295a0c1ba60dd13e01459f58be0087f923fa25825a131849f48367509593a8c0133c5e33cd08c22ad5327dda295c1fb25f9b80c4f34031976cfb3dea26497d89f3ccc2f1d9f0cc136ae6fa52dcca0d76c72ddd19e2d3a70d1c0fccafa0c7b134f8ae563ef0735ec94e23d50de485794024e411e7ac9a461cb1cbf9e73eb5cb3ec10ac3b29340f57299a5cd019a9fc14c8dc2d0f7dc44f7325dbc82ce396306dbb76dd172a70df8643f46b07eabb9928b38266c271a7931680c39e69cf0291d61be1b3e769a6f4aae6f9ea8e3dd332fdd754931817c0362b83e60ed81e2d55bf69d5b08c67da17d33489664c628afed5242e173b5b05eaacab1419974db8bca1323b699fabef42791fb6f90969fe3332f8a7ea0ff21d2cb1081cf0e7f4be53c7efe8db2fc7aa615b93e3dfb0af3c32099b5607d9783d097e89a3052d71fefbdfbb212b3d4f266386e4ebffe614bcb4d3630f817494187165b36ee100428c7bc49c28741f241807077f1e88679dff8a519fc8836e8bf60f97bc219a17e31fe4cb22df8dbf1d0975489774df44f685e92a8a2762be2b2cb095688a34e77ed3ae9957bd02e0f11a16d6ecc5a27e83de8c51bddf4d0d464c7e2d798727ebaa46d30c78b785adae9ff814ecbb3d359e696cd523acb0b19c9134910f00f3b560cf356e9f970e1ef1be0cee5877b719384af63ac5b954479e6f83334e38e6cbfd0721b240f25a217c9f85ddb24e92a48cbdd67ca3afc0757dcdad142c5d2cebfde809a8d4dd30fd7e301d2bd087b0b00e23fc0a791da118cdc74e8b6d3d6ad1665f496daba9d88e12b5cb6c6a19c682ae9ecda726d29d59ca9ec0dd32ada86cdc02476b22808b03419e3b6105c3aa32a9db78595a67403533ecbb35f51f5648af

theorem shared_reference (base : List ℕ) (ws : List ℕ) :
    referenceRun base ws = R87RankSplit.ref ceiling base ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [referenceRun, R87RankSplit.ref, ih]

def onlyRow (s : Saved) (k : ℕ) : Saved :=
  (List.range 7).map (fun j => if j=k then rankPair (row (unpack s) k) else (0,0))

private theorem onlyAt (s : Saved) (k j : ℕ) (hj : j≤6) :
    row (unpack (onlyRow s k)) j = if j=k then row (unpack s) k else empty := by
  simp only [onlyRow,row,unpack,List.getElem?_map,List.getElem?_range (show j<7 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=k
  · simp only [if_pos eq]
    cases (unpack s)[k]?.getD empty <;> rfl
  · simp [eq,empty]

private def omitLo0 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi0 : List ℕ := [648021900,648022019,648022080,648022090,0,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0,0],[648021562,648021910,648022029,648022090,0,0,0]⟩,⟨61,[0,0,0,0,0,0,0],[648021080,648021623,648021971,648022090,0,0,0]⟩,⟨119,[0,0,0,0,0,0,0],[648020033,648021199,648021742,648022090,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi1 : List ℕ := [648020033,648021199,648021742,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [119,61,10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨348,[0,0,0,0,0,0,0],[648017434,648020381,648021547,648022090,0,0,0]⟩,⟨543,[0,0,0,0,0,0,0],[648014129,648017977,648020924,648022090,0,0,0]⟩,⟨1166,[0,0,0,0,0,0,0],[648007486,648015295,648019143,648022090,0,0,0]⟩,⟨2947,[0,0,0,0,0,0,0],[647998659,648010433,648018242,648022090,0,0,0]⟩,⟨3848,[0,0,0,0,0,0,0],[647988262,648002507,648014281,648022090,0,0,0]⟩,⟨7809,[0,0,0,0,0,0,0],[647975739,647996071,648010316,648022090,0,0,0]⟩,⟨11774,[0,0,0,0,0,0,0],[647954636,647987513,648007845,648022090,0,0,0]⟩,⟨14245,[0,0,0,0,0,0,0],[647918392,647968881,648001758,648022090,0,0,0]⟩,⟨20332,[0,0,0,0,0,0,0],[647881033,647938724,647989213,648022090,0,0,0]⟩,⟨32877,[0,0,0,0,0,0,0],[647829947,647913910,647971601,648022090,0,0,0]⟩,⟨50489,[0,0,0,0,0,0,0],[647774554,647880436,647964399,648022090,0,0,0]⟩,⟨57691,[0,0,0,0,0,0,0],[647713919,647832245,647938127,648022090,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi2 : List ℕ := [647713919,647832245,647938127,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [119,61,10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨83963,[0,0,0,0,0,0,0],[647635590,647797882,647916208,648022090,0,0,0]⟩,⟨105882,[0,0,0,0,0,0,0],[647543729,647741472,647903764,648022090,0,0,0]⟩,⟨118326,[0,0,0,0,0,0,0],[647400629,647662055,647859798,648022090,0,0,0]⟩,⟨162292,[0,0,0,0,0,0,0],[647194049,647562921,647824347,648022090,0,0,0]⟩,⟨197743,[0,0,0,0,0,0,0],[646958207,647391792,647760664,648022090,0,0,0]⟩,⟨261426,[0,0,0,0,0,0,0],[646750671,647219633,647653218,648022090,0,0,0]⟩,⟨368872,[0,0,0,0,0,0,0],[646573378,647119543,647588505,648022090,0,0,0]⟩,⟨433585,[0,0,0,0,0,0,0],[646418804,647006963,647553128,648022090,0,0,0]⟩,⟨468962,[0,0,0,0,0,0,0],[646208402,646887766,647475925,648022090,0,0,0]⟩,⟨546165,[0,0,0,0,0,0,0],[645670631,646754567,647433931,648022090,0,0,0]⟩,⟨588159,[0,0,0,0,0,0,0],[645031707,646258790,647342726,648022090,0,0,0]⟩,⟨679364,[0,0,0,0,0,0,0],[644243257,645711071,646938154,648022090,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi3 : List ℕ := [644243257,645711071,646938154,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨1083936,[0,0,0,0,0,0,0],[643771772,645327193,646795007,648022090,0,0,0]⟩,⟨1227083,[0,0,0,0,0,0,0],[642945170,644998855,646554276,648022090,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0,0],[642246794,644412984,646466669,648022090,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0,0],[641270660,643802215,645968405,648022090,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0,0],[640383046,643324345,645855900,648022090,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0,0],[639308418,642549236,645490535,648022090,0,0,0]⟩,⟨2531555,[0,0,0,0,0,0,0],[638107702,641839973,645080791,648022090,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0,0],[636771394,641049001,644781272,648022090,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0,0],[635540199,640012212,644289819,648022090,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0,0],[633727206,639272470,643744483,648022090,0,0,0]⟩,⟨4277607,[0,0,0,0,0,0,0],[632223613,638004813,643550077,648022090,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0,0],[630420049,636695626,642476826,648022090,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi4 : List ℕ := [630420049,636695626,642476826,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨5545264,[0,0,0,0,0,0,0],[629430983,635965313,642240890,648022090,0,0,0]⟩,⟨5781200,[0,0,0,0,0,0,0],[626953352,635212183,641746513,648022090,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0,0],[622924873,633228929,641487760,648022090,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0,0],[618395712,629459203,639763259,648022090,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0,0],[615195966,626654543,637718034,648022090,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0,0],[613219624,625500022,636958599,648022090,0,0,0]⟩,⟨11063491,[0,0,0,0,0,0,0],[610688079,624283115,636563513,648022090,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0,0],[608090812,622146656,635741692,648022090,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0,0],[603833185,620371210,634427054,648022090,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0,0],[599251261,617428221,633966246,648022090,0,0,0]⟩,⟨14055844,[0,0,0,0,0,0,0],[593372311,613307105,631484065,648022090,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0,0],[588093193,609910336,629845130,648022090,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi5 : List ℕ := [588093193,609910336,629845130,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨18176960,[0,0,0,0,0,0,0],[583796901,606270153,628087296,648022090,0,0,0]⟩,⟨19934794,[0,0,0,0,0,0,0],[579201114,603731695,626204947,648022090,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0,0],[575039759,601018257,625548838,648022090,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0,0],[570786978,597513011,623491509,648022090,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0,0],[564609014,595317559,622043592,648022090,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0,0],[553575537,590587512,621296057,648022090,0,0,0]⟩,⟨26726033,[0,0,0,0,0,0,0],[541322604,580301570,617313545,648022090,0,0,0]⟩,⟨30708545,[0,0,0,0,0,0,0],[532039795,572031149,611010115,648022090,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi6 : List ℕ := [532039795,572031149,611010115,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked

private def omitGroup7 : List Step := [⟨37011975,[0,0,0,0,0,0,0],[526976607,569051770,609043124,648022090,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0,0],[515940520,565955573,608030736,648022090,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0,0],[502190550,555931874,605946927,648022090,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0,0],[483856016,544265713,598007037,648022090,0,0,0]⟩,⟨50015053,[0,0,0,0,0,0,0],[472056554,533871069,594280766,648022090,0,0,0]⟩,⟨53741324,[0,0,0,0,0,0,0],[461100366,525797878,587612393,648022090,0,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi7 : List ℕ := [461100366,525797878,587612393,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7R0 : ℕ × ℕ := eval% rankPair (rankAfter omitState6 omitGroup7.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState7C0 : rankPair (rankAfter omitState6 omitGroup7.reverse 0) = omitState7R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7R1 : ℕ × ℕ := eval% rankPair (rankAfter omitState6 omitGroup7.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState7C1 : rankPair (rankAfter omitState6 omitGroup7.reverse 1) = omitState7R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7R2 : ℕ × ℕ := eval% rankPair (rankAfter omitState6 omitGroup7.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState7C2 : rankPair (rankAfter omitState6 omitGroup7.reverse 2) = omitState7R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7R3 : ℕ × ℕ := eval% rankPair (rankAfter omitState6 omitGroup7.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState7C3 : rankPair (rankAfter omitState6 omitGroup7.reverse 3) = omitState7R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7R4 : ℕ × ℕ := eval% rankPair (rankAfter omitState6 omitGroup7.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState7C4 : rankPair (rankAfter omitState6 omitGroup7.reverse 4) = omitState7R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7R5 : ℕ × ℕ := eval% rankPair (rankAfter omitState6 omitGroup7.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState7C5 : rankPair (rankAfter omitState6 omitGroup7.reverse 5) = omitState7R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7R6 : ℕ × ℕ := eval% rankPair (rankAfter omitState6 omitGroup7.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState7C6 : rankPair (rankAfter omitState6 omitGroup7.reverse 6) = omitState7R6 := by decide +kernel
private def omitState7 : Saved := [omitState7R0,omitState7R1,omitState7R2,omitState7R3,omitState7R4,omitState7R5,omitState7R6]
private theorem omitEdge7 (k : ℕ) (h : k ≤ 6) :
  row (unpack omitState7) k = row (unpack (run omitState6 omitGroup7)) k := by
  have point : row (unpack omitState7) k = rankAfter omitState6 omitGroup7.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨omitState7R0.1,omitState7R0.2⟩ : Window) = rankAfter omitState6 omitGroup7.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState7C0.symm).trans (unpack_pair _)
    · change (⟨omitState7R1.1,omitState7R1.2⟩ : Window) = rankAfter omitState6 omitGroup7.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState7C1.symm).trans (unpack_pair _)
    · change (⟨omitState7R2.1,omitState7R2.2⟩ : Window) = rankAfter omitState6 omitGroup7.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState7C2.symm).trans (unpack_pair _)
    · change (⟨omitState7R3.1,omitState7R3.2⟩ : Window) = rankAfter omitState6 omitGroup7.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState7C3.symm).trans (unpack_pair _)
    · change (⟨omitState7R4.1,omitState7R4.2⟩ : Window) = rankAfter omitState6 omitGroup7.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState7C4.symm).trans (unpack_pair _)
    · change (⟨omitState7R5.1,omitState7R5.2⟩ : Window) = rankAfter omitState6 omitGroup7.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState7C5.symm).trans (unpack_pair _)
    · change (⟨omitState7R6.1,omitState7R6.2⟩ : Window) = rankAfter omitState6 omitGroup7.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState7C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match omitState6 omitGroup7 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood7 : Exact (referenceRun [1] [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo7 omitHi7 omitState7 := by
  have fit : fits omitLo6 omitHi6 omitGroup7=true := by decide +kernel
  have checked := run_exact omitGroup7 [1] [30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo6 omitHi6 omitState6 fit omitGood6
  exact transfer_rows (omitEdge7) checked

private def omitGroup8 : List Step := [⟨60409697,[0,0,0,0,0,0,0],[452300429,521510063,586207575,648022090,0,0,0]⟩,⟨61814515,[0,0,0,0,0,0,0],[438526916,514114944,583324578,648022090,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0,0],[422570767,503224428,578812456,648022090,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0,0],[405810664,491780401,572434062,648022090,0,0,0]⟩,⟨75588028,[0,0,0,0,0,0,0],[391741764,481398692,567368429,648022090,0,0,0]⟩]
private def omitLo8 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi8 : List ℕ := [391741764,481398692,567368429,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R0 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C0 : rankPair (rankAfter omitState7 omitGroup8.reverse 0) = omitState8R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R1 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C1 : rankPair (rankAfter omitState7 omitGroup8.reverse 1) = omitState8R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R2 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C2 : rankPair (rankAfter omitState7 omitGroup8.reverse 2) = omitState8R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R3 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C3 : rankPair (rankAfter omitState7 omitGroup8.reverse 3) = omitState8R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R4 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C4 : rankPair (rankAfter omitState7 omitGroup8.reverse 4) = omitState8R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R5 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C5 : rankPair (rankAfter omitState7 omitGroup8.reverse 5) = omitState8R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R6 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C6 : rankPair (rankAfter omitState7 omitGroup8.reverse 6) = omitState8R6 := by decide +kernel
private def omitState8 : Saved := [omitState8R0,omitState8R1,omitState8R2,omitState8R3,omitState8R4,omitState8R5,omitState8R6]
private theorem omitEdge8 (k : ℕ) (h : k ≤ 6) :
  row (unpack omitState8) k = row (unpack (run omitState7 omitGroup8)) k := by
  have point : row (unpack omitState8) k = rankAfter omitState7 omitGroup8.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨omitState8R0.1,omitState8R0.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C0.symm).trans (unpack_pair _)
    · change (⟨omitState8R1.1,omitState8R1.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C1.symm).trans (unpack_pair _)
    · change (⟨omitState8R2.1,omitState8R2.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C2.symm).trans (unpack_pair _)
    · change (⟨omitState8R3.1,omitState8R3.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C3.symm).trans (unpack_pair _)
    · change (⟨omitState8R4.1,omitState8R4.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C4.symm).trans (unpack_pair _)
    · change (⟨omitState8R5.1,omitState8R5.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C5.symm).trans (unpack_pair _)
    · change (⟨omitState8R6.1,omitState8R6.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match omitState7 omitGroup8 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood8 : Exact (referenceRun [1] [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo8 omitHi8 omitState8 := by
  have fit : fits omitLo7 omitHi7 omitGroup8=true := by decide +kernel
  have checked := run_exact omitGroup8 [1] [53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo7 omitHi7 omitState7 fit omitGood7
  exact transfer_rows (omitEdge8) checked

private def omitGroup9 : List Step := [⟨80653661,[0,0,0,0,0,0,0],[376986904,472395425,562052353,648022090,0,0,0]⟩,⟨85969737,[0,0,0,0,0,0,0],[359454154,462956641,558365162,648022090,0,0,0]⟩,⟨89656928,[0,0,0,0,0,0,0],[341373742,449111082,552613569,648022090,0,0,0]⟩,⟨95408521,[0,0,0,0,0,0,0],[0,436782263,544519603,648022090,0,0,0]⟩,⟨103502487,[0,0,0,0,0,0,0],[0,0,540284750,648022090,0,0,0]⟩,⟨107737340,[0,0,0,0,0,0,0],[0,0,0,648022090,0,0,0]⟩]
private def omitLo9 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi9 : List ℕ := [0,0,0,648022090,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState9R0 : ℕ × ℕ := eval% rankPair (rankAfter omitState8 omitGroup9.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState9C0 : rankPair (rankAfter omitState8 omitGroup9.reverse 0) = omitState9R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState9R1 : ℕ × ℕ := eval% rankPair (rankAfter omitState8 omitGroup9.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState9C1 : rankPair (rankAfter omitState8 omitGroup9.reverse 1) = omitState9R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState9R2 : ℕ × ℕ := eval% rankPair (rankAfter omitState8 omitGroup9.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState9C2 : rankPair (rankAfter omitState8 omitGroup9.reverse 2) = omitState9R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState9R3 : ℕ × ℕ := eval% rankPair (rankAfter omitState8 omitGroup9.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState9C3 : rankPair (rankAfter omitState8 omitGroup9.reverse 3) = omitState9R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState9R4 : ℕ × ℕ := eval% rankPair (rankAfter omitState8 omitGroup9.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState9C4 : rankPair (rankAfter omitState8 omitGroup9.reverse 4) = omitState9R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState9R5 : ℕ × ℕ := eval% rankPair (rankAfter omitState8 omitGroup9.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState9C5 : rankPair (rankAfter omitState8 omitGroup9.reverse 5) = omitState9R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState9R6 : ℕ × ℕ := eval% rankPair (rankAfter omitState8 omitGroup9.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState9C6 : rankPair (rankAfter omitState8 omitGroup9.reverse 6) = omitState9R6 := by decide +kernel
private def omitState9 : Saved := [omitState9R0,omitState9R1,omitState9R2,omitState9R3,omitState9R4,omitState9R5,omitState9R6]
private theorem omitEdge9 (k : ℕ) (h : k ≤ 6) :
  row (unpack omitState9) k = row (unpack (run omitState8 omitGroup9)) k := by
  have point : row (unpack omitState9) k = rankAfter omitState8 omitGroup9.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨omitState9R0.1,omitState9R0.2⟩ : Window) = rankAfter omitState8 omitGroup9.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState9C0.symm).trans (unpack_pair _)
    · change (⟨omitState9R1.1,omitState9R1.2⟩ : Window) = rankAfter omitState8 omitGroup9.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState9C1.symm).trans (unpack_pair _)
    · change (⟨omitState9R2.1,omitState9R2.2⟩ : Window) = rankAfter omitState8 omitGroup9.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState9C2.symm).trans (unpack_pair _)
    · change (⟨omitState9R3.1,omitState9R3.2⟩ : Window) = rankAfter omitState8 omitGroup9.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState9C3.symm).trans (unpack_pair _)
    · change (⟨omitState9R4.1,omitState9R4.2⟩ : Window) = rankAfter omitState8 omitGroup9.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState9C4.symm).trans (unpack_pair _)
    · change (⟨omitState9R5.1,omitState9R5.2⟩ : Window) = rankAfter omitState8 omitGroup9.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState9C5.symm).trans (unpack_pair _)
    · change (⟨omitState9R6.1,omitState9R6.2⟩ : Window) = rankAfter omitState8 omitGroup9.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState9C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match omitState8 omitGroup9 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood9 : Exact (referenceRun [1] [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo9 omitHi9 omitState9 := by
  have fit : fits omitLo8 omitHi8 omitGroup9=true := by decide +kernel
  have checked := run_exact omitGroup9 [1] [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo8 omitHi8 omitState8 fit omitGood8
  exact transfer_rows (omitEdge9) checked
private def insertLo0 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi0 : List ℕ := [203019348,357775114,504242302,648022090,778915307,907338910,1023934464]
private def selectedState : Saved := onlyRow omitState9 3
private def selectedRef : List ℕ := R87RankSplit.keepRow (referenceRun [1] [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 3

private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  intro k hk q cap lower upper
  rw [selectedState, onlyAt _ _ _ hk, selectedRef, R87RankSplit.kept _ _ _ hk]
  by_cases eq : k=3
  · subst k
    simp only [if_pos rfl]
    exact omitGood9 3 (by decide) q cap lower upper
  · simp [eq,empty,expanded]

private def insertGroup1 : List Step := [⟨116595554,[0,0,0,0,0,17264581,1023410176],[159141277,319614902,474370668,620837856,764617644,895510861,1023934464]⟩,⟨128423603,[0,0,0,0,0,17264581,1023410176],[118219200,287564880,448038505,602794271,749261459,893041247,1023934464]⟩,⟨130893217,[0,0,0,0,0,17264581,1023410176],[67371147,249112417,418458097,578931722,733687488,880154676,1023934464]⟩,⟨143779788,[0,0,0,0,0,17264581,1023410176],[22962704,211150935,392892205,562237885,722711510,877467276,1023934464]⟩,⟨146467188,[0,0,0,0,0,17264581,1023410176],[0,169429892,357618123,539359393,708705073,869178698,1023934464]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi1 : List ℕ := [0,169429892,357618123,539359393,708705073,869178698,1023934464]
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R6 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C6 : rankPair (rankAfter selectedState insertGroup1.reverse 6) = insertState1R6 := by decide +kernel
private def insertState1 : Saved := [insertState1R0,insertState1R1,insertState1R2,insertState1R3,insertState1R4,insertState1R5,insertState1R6]
private theorem insertEdge1 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState1) k = row (unpack (run selectedState insertGroup1)) k := by
  have point : row (unpack insertState1) k = rankAfter selectedState insertGroup1.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨insertState1R6.1,insertState1R6.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match selectedState insertGroup1 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood1 : Exact (referenceRun selectedRef [146467188,143779788,130893217,128423603,116595554]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  exact transfer_rows (insertEdge1) checked

private def insertGroup2 : List Step := [⟨154755766,[0,0,0,0,0,17264581,1023410176],[0,132710374,324185658,512373889,694115159,863460839,1023934464]⟩,⟨160473625,[0,0,0,0,0,17264581,1023410176],[0,95005616,293183999,484659283,672847514,854588784,1023934464]⟩,⟨169345680,[0,0,0,0,0,17264581,1023410176],[0,45004744,264351296,462529679,654004963,842193194,1023934464]⟩,⟨181741270,[0,0,0,0,0,17264581,1023410176],[0,0,226746014,446092566,644270949,835746233,1023934464]⟩,⟨188188231,[0,0,0,0,0,17264581,1023410176],[0,0,180562851,414934245,634280797,832459180,1023934464]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi2 : List ℕ := [0,0,180562851,414934245,634280797,832459180,1023934464]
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C6 : rankPair (rankAfter insertState1 insertGroup2.reverse 6) = insertState2R6 := by decide +kernel
private def insertState2 : Saved := [insertState2R0,insertState2R1,insertState2R2,insertState2R3,insertState2R4,insertState2R5,insertState2R6]
private theorem insertEdge2 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState2) k = row (unpack (run insertState1 insertGroup2)) k := by
  have point : row (unpack insertState2) k = rankAfter insertState1 insertGroup2.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨insertState2R6.1,insertState2R6.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState1 insertGroup2 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood2 : Exact (referenceRun selectedRef [188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]) insertLo2 insertHi2 insertState2 := by
  have fit : fits insertLo1 insertHi1 insertGroup2=true := by decide +kernel
  have checked := run_exact insertGroup2 selectedRef [146467188,143779788,130893217,128423603,116595554] insertLo1 insertHi1 insertState1 fit insertGood1
  exact transfer_rows (insertEdge2) checked

private def insertGroup3 : List Step := [⟨191475284,[0,0,0,0,0,17264581,1023410176],[0,0,129871266,372038135,606409529,825756081,1023934464]⟩,⟨198178383,[0,0,0,0,0,17264581,1023410176],[0,0,69710074,328049649,570216518,804587912,1023934464]⟩,⟨219346552,[0,0,0,0,0,17264581,1023410176],[0,0,22333484,289056626,547396201,789563070,1023934464]⟩,⟨234371394,[0,0,0,0,0,17264581,1023410176],[0,0,0,256704878,523428020,781767595,1023934464]⟩,⟨242166869,[0,0,0,0,0,17264581,1023410176],[0,0,0,219192728,498871747,765594889,1023934464]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi3 : List ℕ := [0,0,0,219192728,498871747,765594889,1023934464]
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C6 : rankPair (rankAfter insertState2 insertGroup3.reverse 6) = insertState3R6 := by decide +kernel
private def insertState3 : Saved := [insertState3R0,insertState3R1,insertState3R2,insertState3R3,insertState3R4,insertState3R5,insertState3R6]
private theorem insertEdge3 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState3) k = row (unpack (run insertState2 insertGroup3)) k := by
  have point : row (unpack insertState3) k = rankAfter insertState2 insertGroup3.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨insertState3R6.1,insertState3R6.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState2 insertGroup3 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood3 : Exact (referenceRun selectedRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]) insertLo3 insertHi3 insertState3 := by
  have fit : fits insertLo2 insertHi2 insertGroup3=true := by decide +kernel
  have checked := run_exact insertGroup3 selectedRef [188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554] insertLo2 insertHi2 insertState2 fit insertGood2
  exact transfer_rows (insertEdge3) checked

private def insertGroup4 : List Step := [⟨258339575,[0,0,0,0,0,17264581,1023410176],[0,0,0,170531401,477532303,757211322,1023934464]⟩,⟨266723142,[0,0,0,0,0,17264581,1023410176],[0,0,0,125512402,437254543,744255445,1023934464]⟩,⟨279679019,[0,0,0,0,0,17264581,1023410176],[0,0,0,48265722,405191421,716933562,1023934464]⟩,⟨307000902,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,355266624,712192323,1023934464]⟩,⟨311742141,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,293983658,667008765,1023934464]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi4 : List ℕ := [0,0,0,0,293983658,667008765,1023934464]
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C6 : rankPair (rankAfter insertState3 insertGroup4.reverse 6) = insertState4R6 := by decide +kernel
private def insertState4 : Saved := [insertState4R0,insertState4R1,insertState4R2,insertState4R3,insertState4R4,insertState4R5,insertState4R6]
private theorem insertEdge4 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState4) k = row (unpack (run insertState3 insertGroup4)) k := by
  have point : row (unpack insertState4) k = rankAfter insertState3 insertGroup4.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨insertState4R6.1,insertState4R6.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState3 insertGroup4 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood4 : Exact (referenceRun selectedRef [311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]) insertLo4 insertHi4 insertState4 := by
  have fit : fits insertLo3 insertHi3 insertGroup4=true := by decide +kernel
  have checked := run_exact insertGroup4 selectedRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554] insertLo3 insertHi3 insertState3 fit insertGood3
  exact transfer_rows (insertEdge4) checked

private def insertGroup5 : List Step := [⟨356925699,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,249849182,650909357,1023934464]⟩,⟨373025107,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,204252010,622874289,1023934464]⟩,⟨401060175,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,168557247,605312185,1023934464]⟩,⟨418622279,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,144251469,587179526,1023934464]⟩,⟨436754938,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,119165911,581006407,1023934464]⟩,⟨442928057,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,67394819,562093968,1023934464]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi5 : List ℕ := [0,0,0,0,67394819,562093968,1023934464]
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C6 : rankPair (rankAfter insertState4 insertGroup5.reverse 6) = insertState5R6 := by decide +kernel
private def insertState5 : Saved := [insertState5R0,insertState5R1,insertState5R2,insertState5R3,insertState5R4,insertState5R5,insertState5R6]
private theorem insertEdge5 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState5) k = row (unpack (run insertState4 insertGroup5)) k := by
  have point : row (unpack insertState5) k = rankAfter insertState4 insertGroup5.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨insertState5R6.1,insertState5R6.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState4 insertGroup5 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood5 : Exact (referenceRun selectedRef [442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]) insertLo5 insertHi5 insertState5 := by
  have fit : fits insertLo4 insertHi4 insertGroup5=true := by decide +kernel
  have checked := run_exact insertGroup5 selectedRef [311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554] insertLo4 insertHi4 insertState4 fit insertGood4
  exact transfer_rows (insertEdge5) checked

private def insertGroup6 : List Step := [⟨461840496,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,13997735,529235315,1023934464]⟩,⟨494699149,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,508696884,1023934464]⟩,⟨515237580,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,487525474,1023934464]⟩,⟨536408990,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,480325454,1023934464]⟩,⟨543609010,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,458290024,1023934464]⟩,⟨565644440,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,435591375,1023934464]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi6 : List ℕ := [0,0,0,0,0,435591375,1023934464]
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R6 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C6 : rankPair (rankAfter insertState5 insertGroup6.reverse 6) = insertState6R6 := by decide +kernel
private def insertState6 : Saved := [insertState6R0,insertState6R1,insertState6R2,insertState6R3,insertState6R4,insertState6R5,insertState6R6]
private theorem insertEdge6 (k : ℕ) (h : k ≤ 6) :
  row (unpack insertState6) k = row (unpack (run insertState5 insertGroup6)) k := by
  have point : row (unpack insertState6) k = rankAfter insertState5 insertGroup6.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (⟨insertState6R6.1,insertState6R6.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState5 insertGroup6 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood6 : Exact (referenceRun selectedRef [565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]) insertLo6 insertHi6 insertState6 := by
  have fit : fits insertLo5 insertHi5 insertGroup6=true := by decide +kernel
  have checked := run_exact insertGroup6 selectedRef [442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554] insertLo5 insertHi5 insertState5 fit insertGood5
  exact transfer_rows (insertEdge6) checked

private def insertGroup7 : List Step := [⟨588343089,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,420083986,1023934464]⟩,⟨603850478,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,412216331,1023934464]⟩,⟨611718133,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,363383706,1023934464]⟩,⟨660550758,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,320504480,1023934464]⟩,⟨703429984,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,311684149,1023934464]⟩,⟨712250315,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,293794902,1023934464]⟩,⟨730139562,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,266331817,1023934464]⟩,⟨757602647,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,238101185,1023934464]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,0,17264581,1023410176]
private def insertHi7 : List ℕ := [0,0,0,0,0,238101185,1023934464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7 : Saved := eval% run insertState6 insertGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge7 : run insertState6 insertGroup7 = insertState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood7 : Exact (referenceRun selectedRef [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]) insertLo7 insertHi7 insertState7 := by
  have fit : fits insertLo6 insertHi6 insertGroup7=true := by decide +kernel
  have checked := run_exact insertGroup7 selectedRef [565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554] insertLo6 insertHi6 insertState6 fit insertGood6
  rw [insertEdge7] at checked
  exact checked

private def insertGroup8 : List Step := [⟨785833279,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,228517963,1023934464]⟩,⟨795416501,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,169164968,1023934464]⟩,⟨854769496,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,148661663,1023934464]⟩,⟨875272801,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,117217851,1023934464]⟩,⟨906716613,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,73984025,1023934464]⟩,⟨949950439,[0,0,0,0,0,17264581,1023410176],[0,0,0,0,0,17788869,1023934464]⟩,⟨1006145595,[0,0,0,0,0,0,1023410176],[0,0,0,0,0,0,1023934464]⟩]
private def insertLo8 : List ℕ := [0,0,0,0,0,0,1023410176]
private def insertHi8 : List ℕ := [0,0,0,0,0,0,1023934464]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState8 : Saved := eval% run insertState7 insertGroup8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge8 : run insertState7 insertGroup8 = insertState8 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood8 : Exact (referenceRun selectedRef [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]) insertLo8 insertHi8 insertState8 := by
  have fit : fits insertLo7 insertHi7 insertGroup8=true := by decide +kernel
  have checked := run_exact insertGroup8 selectedRef [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554] insertLo7 insertHi7 insertState7 fit insertGood7
  rw [insertEdge8] at checked
  exact checked

private abbrev terminal : Window := row (unpack insertState8) 6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def mask_exact : FourthExchange.GlobalLow.slice terminal.bits terminal.offset 1023410176 524288 = modelMask :=
  by decide +kernel

theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = R87RankSplit.branch 1023934463 3 lowWeights highWeights (1023410176+i) := by
  rw [←mask_exact, FourthExchange.GlobalLow.bit_slice _ _ _ _ _ inside]
  have clipped := insertGood8 6 (by decide) (1023410176+i) (by change 1023410176+i≤1023934463; omega)
    (by change 1023410176≤1023410176+i; omega) (by change 1023410176+i<1023934464; omega)
  have lowOrder : [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] = lowWeights := by decide +kernel
  have highOrder : [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554] = highWeights := by decide +kernel
  simpa only [expanded,terminal,selectedRef,shared_reference,lowOrder,highOrder,R87RankSplit.branch]
    using clipped

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro i inside
  exact HighBand.result i inside
