import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private abbrev ceiling : ℕ := 944766975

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
private def modelMask : ℕ := 0x400040000400000000000100208004c000000400000c0000000000000000800000000100200000000000000020001000004000000580000000200000000000000000000800008000000002400140000008000600000080800000000000000000000040000480020000000400000000000000000000000000000000080002000400000000000000000000000000000000000000080000000000044000000010001080000000000000000000000000000001008020020002400000801000000000000008000000020800000000000000000080141180000004001004200020020000800000000100080020000000041000200000000800000080000000010000010000000030800000002000000840000000040000600002000000400008000800000000020000010000004800040000000000000000000000044080040000000400000400008000001000000000000000000000000000000000100000000100000004000000000008010000000400002050004410040400000800008010000000000400401020000000000000000000000000000000000000200c800000402000800010000100002001020000000400000002000000000000000000200002080080402000000000048000a000408001000000040000000020100000280000000000000020000000010000080040000100c00000000080000000000000200000002000040020400014000000000000001000000000000008000000010003000000100000004010000800000800400000080000002000400000000000000000000000101041000000000000040000010001800200000000004000800002000800500000000000000000000000001240080000000000000004030000000200000000000001000040000000200000000000000000000000000001008040000400000080004200000000000000400400000000000000000000000000020000000000000801000000000000000000000000000020000100000020200000080000000000000000000000000000000000000002200000000000000000000000100c80000000000000000180000000000008000006000000000000000000000000008000000000000401000000400000008088004000021000000000220000000200000000000020000280000050000400800000000008100000000080002020000000000004480028400000000000000000000400000008001000000000100010000002000008000102000000000800000000000000010800000000000000000004800000000210000000801000008200420000000800000020002000800000010002000000000000000000000000401201800008201800000000088000000000000208008008000000820000001000000000000008000000e000000000000800000000000000000000000000004000008020000000000000000000000000000000000000000200000000800000004000000040000008800000000000004801001000000000610010000000000000400000000000000000800400004020000000000000400010100001000000048100000008000008000000000000000000020040040000018000000000000000000000000000410000000008010000100008000800000100004000000000000020040000000000000000000000000000000000000000000000801c00000100000000000080014000000000080000110000000000000000808000000000002000003000400000000200000000800000102800200000000000020111000000000400004800010004000800000000000020800000000000000000000000003000000541440000020000000000000000000800000000000040000000080002080000101140200200881000080140000000000200000001000000200000000000001000000000200000000000000000440800080000000000000a000000000000020000000100000000041000008200000000000000110200804000100000028000000208000000000000000020000200000000000000000000004200400000140000000000000404000000800080000000000400000000000000000000000008800000000048000000000400200000000000000000020000000004000400000000200001200000000001200000400000000000000000010000000000100000008000000020000000002002004000000000000000002200000000000009000800000000000000000000000040000000040000000400000004000000000000000000800000000008000000000000001800001001000002000000008000020040000080000000080000000000000000002004010000000020000800020100000000000000048000004000000000000000a0000000010000800002000000800400000010000000000000000402002000a00400000000200000002000000000400000000000000002200000001000000000000000100000200000000001000000000000000000000010100000000000000040800000000000000000000200000000040400004040000020000008800000000000000200042000000000000080000800000000000100000000004000004004000000000009000080084000000000020040000000084080000000000000200000000008000000400000002000800200400400010008480000000001800000020400020000008150004000000000001000000001040220800008200400000202000000004400000000000020020000080000020001000002208000008000000000000000001000000000000000000000000000001000000000000000000000000201000800004020008000000000002000000000000000000080000000000000000000000824001010000100400040001000000008020010000000000002020080000200000020400101000002000000200000000000100000040000044400000000000000100000000400200000000001008000000800200000000040000000006010000000000000082000008000008000c800400400000c1002000410000200000022000000000000000040000000400000000000001004000000000006000000001400800000000240080000004000000000000000000000000200000000000040040200000000000800008800020002000000000004000098002000000001000410000000000008000000204080008000400000000000000040000000200001000800000000000400000040000000004400000050000000100000400000000150080000000000000080000000000012800000080010000200400110010000000a000000000400000000000001030000000000280200000008040000040040000000000000008000004010002000000904040000000000408000100208084000000000000000000080200000000000000000000100000000080130000100000000080000000000000000000000081801000000000080001000000010000000200000800080000000000000000200008800500000000100030802000000000400200008080000200000000000044000000100004000200080003000002000000000000000800000402000800000400000000000002400000200000012010000000080000110080000000000000000000000200000000000000a04000100000b40000040100100100000100008000001022080000002000100900410000824000020000000000c0000000000020000420400000040004004000401000400008000004800000000280880000010508000000000020000000000000005000000000000012000000000102100104000000402004000000000080010000000000010000000000000000000000040030000001000000018000000000000a000000000000000000000010000000000000000002000201200000000000008000000000000081000020001200000900040000000800040000008002000000400000400040000010004000011000000000400000000080080000000000000044020000000010000080000000000010004000008040000000000008100040200000020048040000100800400001000000800000200080000400000000000120000000100000000000000004000000004000020001020000002000100100810000000080000000000000800800040000000080000000008000400402000800008004000020400240001000000000000000000000800000020000800000000000000002000000000000408000000020080008000000000200900000400000000008100400010004800000000000000002200000000000004201000800001000800000000000108000000500008000400001800000400300100040000000000500000000000000000002080000000000000000402020000002009000000000008410080000080000000000000500000000000000000000000000000001040000000000000000800000000000000000000000800040000000000040000000000000000080040a0010000000010000000000000000000020080200080000004000000008000100000480000008000200480000000000400008000000000020000000200001000000001000000000080100000400000000000000000000008000000800000000940002000000000005400000000102001000800000000000800004100000000004040000000000000000000000000030100010000000001000000000400000000042000000000000800001000080000042000000200000000000040000202111000000000000000000004000000000000002000000810400200000000000001000100000000000000001800000000002002000208900000000200800480408000110080000000000000000000200000000000080000000000000000000400000001000000081004000000802002000008000000030044000010020000000004000000000000400000080010210000000000004100000004000010001020000000800204002000020001800000000000100000002009000000100000000101000003000000001000004000000001000800000000000200000200400000000000000000000000000001000840000000000002000a00400000c00000000000000000000000080001000000000230000c000100001000000000000200000400022000000000000000820000000000000000000040000210018000000000000000000a000080040000000000400020000040000000000000000000004000000000000000002000000000000000000100000000100000001000000000000000000000000000000000000000000000002010000004080000000000120000000880400000000100800402000010000000000000000000000010000000000000082000100000081000000000000004000000000000a0c0002000800000200800000000040000000000000008000810400000000000008000000044000002200000000000000002000000000001000000000080000080000000000400000080000000001000008000000004011000040004a1010001000002000000000000440001000041000200000000200000400044000000000000001000000010200040000000000002000000002100000080000101000000000050000104000104040000400000000004080000000000000010000004000008000200001000000000000000014010000000808000001000000080000a0000001000008080000000030080000000040000300000000000000000000000000200406000080100000104a8000000000000000000000000c000200000000002000000000000008000000000009000000000000108000080000040000000000200000000800000000200000000300000000000000804004000040201120002084008000000000000000000000000000000080000000810002000000100100000008060020000008002200000200000023420000000000000000000000000000000000220000000000400000000080000000000000000000001000400004000000081000800100002000000000000080000000100000000000000020800841040000000000108000880000024801000002201020000000008000000180000000008000000000000000000088000000040000000024008002200500010000000220102003000000010000800000000000012000010000000042000400200008000900000000400002000800802030400000000000000000000000008080000004008004000000000101810000000040004000000000000c00000000000000000200000000040046000000000a00000000000000000000000000800000081000800000008000000100010000200000000000400000000a0000004000000001000000200000800000000000000000004000000000800000000034480000000100000000000000400000000002080000000808828000021000001000020400000000000000000100000004000200004000000000000000000020000040004010000000800000000400000002200008042000008000004000001000000004000800800000148000080028000020000040000000000140200a08000400000000000000000000200000000000000000000003000008204004000000000000000000000000000000000000000101000800008001000002000000000000400100080000000000000000000000000000002200000000000000000000000008000040804000000008140000000000000004000000200000000201020002000000000000400000081000000000000000100200000000440002000000000000400c000000000000000200000000100000000002000000008000c08000000008001000001000100010020004610600000000000280100400000000000011000400000800a20000000000000000000000000000000000001000408000010000000a0000002000000000200100000000000000210000004000000000001040110000020010000200000000040008000040010001000004000000200c00800000080800000000000028000000000000080220080000010000002200000000000000000000810000100000000000000800200000000000000000200000000000000000000000600014000000002200080000000200000000000000001000002008020000000000400000000000000000000200008000000000000000000220000000500000000000000000000000000000004100000400040802040000000000200080000002040000000000000220200001030000000010000000000000000000000000100000000000002000000000000002004020000000000004040000000020000001000005080000000000204121000080000800000000000000008000810000080000200000000000000000000080000000600200004000000408000400000403020080080000304000008000010000400002000000000000008002001000001100000000000000000000400000300000001800420100020200000088002800000000000000c0000000000010020080020000080410c0008000200004001000000000000204100100001020000040000010400000000000000000000004000080000004000010000000000880000480000000408000000000800000000000802000000000000008020000000441040000000000000002000000000080000010200100008200000000004000000100000000200000000000001800000000000000000300002030800004001000000000200100000000000018000804081000200000010000000000000044000020000208000000011000000000000000000000000000000004000040000000000000000008010000000000821004000002004008020000020000000000102080c000018000500000080000001008800000000000000020040800000000210000049000000100080000008000000001800000000000100000000880000000020001000004000008001800140000004000010000000004400008000000000000000000000020000000012000000004e0000000000118000000202002000000000000000000000100090000000004400000810000080008200000000000000000000000000000880000010000080000040010000800011000001004000000000008000420801000000401100020000010200100082000000100010014000000020800200000000000010000011000000000008000000440006000200000000088050020000401004000000000020000000000001002000100008000008000000000001000000000800001000000000404000008000000000400000000000000001808000000001000000000000004081000000201000000200000000080000000000000040202010000000000000000000010000020400000000000000004000000100008000000000000020000000000004040000000000000000008000002200000000000008210008000001000000008c000010000000800401000000004008000008900000000000000012000000108050008000000020400001000004022000000000000000000000000000020000000000000000000810000000000002000000000400c0100000000000000000080004000840204000000080000800080082000000002000400000040000000000002000000000000000482000018000008008000000000000040008000100100040000000000000000000000000001900000000108008800000000040000000000000020002400000000000000010140001100002040800000000000000101040000000000004008000002000000000000000000002000001000000000108200000a0000000008000010000400000000000000000000000000000802000000000000000400000040000000000000000008000000400200000000004000000000000000000000000000000000000400000200000000001000800010000000100000000000000000000000000048004200000000000080020080000000008840800000000000000000000000400400000004000000000040400000400040000000000100010000400000000000000084000010010000040000810008000002200020400000000008140000000001002000000002000000000000000000000000148008000000000010000000000000028000000008000000000000000000220000010002008000000020000000440000200080000008000000000000000000000000000000080000000000400000010000014000000000000420000000000000800040000000408100100010000040020000000000008040000000000000000000200000000000000000020010000000002000000020000000000002100000000002000a0000000800000000002050000000000000000408000000000000008000000000040000000000000000010000000000000004200404000000000000800000000000800880004000000000000000800100200000000000800200008020000040040000001000000000000500000000000041000000000000200000000000100400200000000020080001000004000000000120000000000000000040000000000000210000000000000060000000000080108000000002000000400000000180000200000000410020000000080068000008800408000010100000000000000000000000002020200000000010000000000000008000000040100020100000000004801000000002000000000200000000082028044000000004000000000804200000800000800000000000000000000100000000000008000080000008000000000400000000000400000000008000000000000042400000000000000000800040100200000000000a0020000000000104000000000000000900000280000000014000000008800000000000000000042000000000400200000a8204100000000000020000006000000000040000000000002140000080004010e00001020080000000000001000000004000000000004800000008016000000008000000000000000000001004000000800000400000004002001000400000008a20000000021000080000811400000004000000220020002000800000000001000000000000001000000050000080000000000000001022000400000000000000000021008000000000020020200000040000010000600000000000021000081000000804220000100000001000008000000200000000080000900000000000002000000000010400200000000000000000000000008401400000000000440010200000800000000000100000000400100000040000000000000010000800000002000100000000000000009000000100000000100200000000080000000000000000000000080005000002000000210180000000082000000000000001000000000080008000000000000200000000000000000000000000808001080000000000000000000000000000080000000020000002000000001000000000410010006000000000008000400000000000000000000000080000000000000000000c00400030000a400000000400000000000000c0042082200040100000000000820000000000000000200000010800030000002000000000400000000000010000430002000000000100000200000100c00000001000000000000000000000000401000002400000000000000220001000004200002008100000100004080000002000000800000000100400000000020400000000000880000000000008080024000000080060010000000000002000000010000000000000209002000008000000200080000000000000000000000008000040000000000002110000000000000000000000000000000000000800040000000000018000000002002100304000200000000040000000200004000000800000800000228100000480000000000000080000000000000000000000000000000000000000000000000000000080000000020000000000012000000000300000000000008800000000004000401020000000008008000000000000000002000000000004440002000001400000008840000210001000000040000000000040800010000000000000000000080880000000010000000000000000000000040000200c10000000004000002000000008000000000100000000800002000000000402000000000001000000000401104020102800000828001000000000800004040000000400a404800000000000800000000000022000020000010400000000000001000020400200084000800000000801000004200200800000000000000041040000004000800800000800098000000008000020000000000000001000200800000000008040000001000000000000000001002000000008000000000000000000008000000800200200000002002000008000402000400800020400000000008040000400040000000000000400000040004090000408001000000040001004004000020008000000000200000002010000010000808008010880003002800000000c0000008000000000120004000000000000000460020000000000100000000000060000200002200000000000000000000800004000008000000000000082000100000000000000400040000000080a00000030040200400020000000008000880000000008450020000048002000000004002280000000000029800040004000380008000000400000020000010000002000000000010131000000000010800000000000010000800000200000000000002210004000000000000002020800000000200200000000000020001000000000000000004000000180000000020000000000000000000000040020000002020002000000000000408000000000105001000040010040004000000000000000000000000000000800000800000000000001008000004c00000000000000800000000000400102000000001080112204000200000020010080000000002000020001000000000010800000000000002001000000000400004000000000000000000000000000000000000009000000200000200000000000000802000100000000000800001000000000000000000000000000000000010000000010040010000000000000000000000000000000008000100000000000800010000000108000000000000002400000000000009400080000000400000000200001000000000080000000400002000000001000000008c100001000002000010000001004000008400000000021420100002000000080420000000000000000100000001004001100040c0001000020000000400008080000000000020181000000000000000020000000020402088000000000010001000030000000080020840200000000008040100000020000020000000040210000000000000000000000002008400000000001000000000120090080001000000000000000000000800004000000080000000000000810010000020000000080000000004000000000000000000000000000080040000110104000000000800001000000000000000000020000000000800d000080002010000421a0004000000004010000000000000008000000400000000000001000100000000e000000840040000000000000000000000020040000000000000100000020200800000102000020010000000008002000004000000000400020000000000000240000000000000000000000000000000000000000000000000000800200004000000000004000000200010000040000000000000000000000000000000080000000000000040000400000000000000000000000080001080010000000001000002200000000000000000000240000000002100400000000000000000000000003000000000000001000008000000244000000000000008000000000000000000000000000010000004000000000000000000000200040000040000001000048014800200000000000000060000004010010000c0000100000010000000000800200000020000080010000000000008010000000000008000040000000220010000000044800000000000100800040000020000000100000000040000000004000000000010010000020080009000000000040400000010000002400001008000000000000000000002108000000000000000000000000000008000000001010100010000100004800000000001010000000000002000000004000010080000000800000000004000000210000000000000000080000c00020140000000000100020000000000000020c0000000000000000000000108002000000000020020000000004100000000000002080000400004000020410000000002000004000000000000000420000208000000000400004000400000000000000000000800000000040080000000000000020000000000a0000000000000000000000001000000000200000000000024000000000000004804000001001004000000000000009000100040902000000000000008200000011101000010000000c000000000000403000000000000400020010000000002000000002000080000400000000440010004000000490000000000000040002800000048000000002020100020210000020000001000000020000008001202000000020000a0001010c00800000000040002060000080000400000400000001000000000000600100010002000800000000000000000000000200004000080004000000000400000041000000200000400040000000002004020000000000000000080100004000000004000000000000000000000000200000000002002080800000000000000000110000000000000000004000000004000200000000000000000000000400000000000000100040000000000008000000000000042000000808400400000001040080000000002000000400000000000010000001004000000000000000000000200000008800020000800000000002008400000800200000000020020000000000000200000000000001000080000804000000200000020000000000000000440000000000008000000000000000000008040000000000000000400001000000000000008000000000000000002020001000000400000000001080040000000000008000000000000000000020000000004000000000000400000020000810000000004102000000000002000800000002000000000000080000000002100008000000000000800000000000000000000000000082200000000000000020000000000000000000001000100000000080100004000000000000000000002000000010000000000000008000800000000000000008040040100002804000000004000009000200200440000040020001002c002000002000000000000000810000000000000000000800004000408000000000000000000000004080000000003000000000000000000400000000000000002000000008210000000080080040000000000000000002000000000000108000000004102008000000080000000000000000000000000000000000400000000000004000000010800010000020000002020200008000000000010000000000000000a00000001080000000000000000010000004000100080080000010000000010000000000030000000000000100200000100400020004000000000000400000020000000200000080000020000080000000000000000000000000000008000000100000000000000000000200000080000000000080000002040000004000000010040000000000800200000000000080000001000008000000008801000005000000000000000000200010000000200000000220000004000000000000010010000008002000000000000010000880000010100008008001000000000000000000000002000000000000000000020000012000000100800050000000000000100000002800000000000000000800800808000000000000000004000010008002000000000000000000000000000080000000000000000040000000000900008800000000000000000100000001000040000000000000008000000800000000000008800000000000000000000400200000000000000000400000005400400000040100000000000100000000011000000080000000010001000000000000000000000000082080000040002000000000000000040004008000080000000800800001800100000000204000000000200900000002000000040000000000008102410000000000801000000000a0000001001000000000000000000000001080000008000000400000001040000000000010000000000000000000000010200000000800000000000000000000810000000002002000000000200000000020000040008000510000000200000000000000800000002080000001000002002000000020040000200800000000000000800000040000000000000000800000001310000001000000000000008000008888000000000000000000400010000000040000000800000010000004200000002000000000102000000000202011002000400000828000000000000024804000000004000000000020040200020004000400000000000401800400000000200000008000000000208808400000080020100000000008000000010001000002400000000000080000100008000080020000000000200000000000440008002000000001000000000000080000000000000000020001202000800200140040040808000001000802002100002000400020800801000002000002000400100c60c0200000088000000000040000000040060080000000009000400000000000000000000000040000000000200004000041300100100000000000000000000104000000400400080000000000082000000000080000000080008000000000002008000040014000000000000000000000a00080000008040100000000404102240008400010001000020000008000004000000000000000000000000400002000000000004080000000000000000800000004004000000000000000200004000000000400008002801000000000080100000040000404008000100000000010000000040002000000408000000010001020000000000000000000000080800200000000000000100000000800080400000400044000000000200200010000000000100020040002000000000100400008000004200000001000000000002000000000010000000008000000000000000000000000000400800000400201000000000000000000000000000000000000000040200002000000000a0000400000010020000002000002000020000000000021004000400000008000000001400008000000000000000002000000000002000000010000108020000008005000000401200000000400000000020008000020000000000000000000000000000060001008000000010000406008100000010000000404000000000000100000200200a0004100000200002402002000000040000000020002000000000000000000200010000000000018000004000010000000000000800400000a00440000000044002000004000000000800010000000086042200000000000000000000000000100000000200000000000010200000000000200000000000000000041002800200001000000008000240000000000009000000000080000028000000000000000000000000000200000000008000a0040080000001000400000000001000004000008001060004001000200000401002000000000000080010001000000000000000002000100000000008002001000001000000000000000000000000000000000000810000200040000140004000000000000000000200100000010000000000000000000400200080200040000000000020000000000001000008000000000400001000000000000000000000000000800000000000000000000000000003000020008000000000000000000000000018000000804000000100000000000000000000001000000000000000000000002010000000000000041a000000000000000000000010000004000000000000000000000000002100410000100008000000000400002400000001000209000100040021000080001000000000000000000000000000000100000004201000810008000002804000000000000000000000000000000100002000040000200108000000000001000002000000000000000000000000020000020000100000000000402000000000200000000000080000000000000000000000100000000200000000000200800000000000100100004008100000000000200000000040000080000000000000000000400000000100400000000000000000020020000000002080000c020000180000800000000008100008000000000000101000000880020000040009000000288200000000000000000100000000000004020001800000080000800008000000000001000002000008000c000000004000020000000000008000260000404000000002000000000800000000200000000004000000000000000000000004004000000000008000000008002008020000000000000000100024000009000002000300000800000060001000000000001000000000100000000a08000000080000010000000100000000000480000000800000000000000004850800000040400000000000000000020400008000000000000000201080000000000000010040400800000000000000000002000014010020901c00000000000400020000000000000010000000004000008000000000000020010000000004802000080000000000000002080000804000000400000002000000082000010080021000000000000800008000000800200000402000000000010000800000020900004000010110000000100100004000000000000000000000000000080008008000080220200000000240000000800040080000000004000400000040020000800008000000000000000000000000000400000000000010100000080020000000100000081000000040000100000000000000000080000008200000200080000000042000002000000000000040082000008000800000000002000000000000000000000000000000000080000002000000000000000000000000000000000000000000000000100000000000010000000002002000000000040000000400000000000000000000000004000000000000000000004000000400000001001000000000020000000000000000000090000000000000000000408002200000000000001000400000000100000000000000000000000000a00000000600000000000000004000005000400000000000002000020000000000000000000000000000000040000000800004008000820000000000000000000000000018040002008800800000008000000000800020000000000000008000000000000000000600000400000001002000000008600800000000000000040000001080000000020000000020000000000000a00000301004800010000000808000210000000000000000000002040000800000000000001001000000011004c000010010200000000001002000000000000200000002000204000002000000000040000000000000000000000000000010000000000104001000040000000004000a80000040c0000000000000c0000080000000000000010000000000000000080200000000040401000080000000400000000000000a000001080001000001000000002000000400000000000400000000000000000000000200003000002004400001000088000080100000000000000002000c400104a008200000400000000000000200000000000000010020000000000000400000000000000021080000000000200000000808000020020000024000001081004080000200060000000000004004000000000800001040000080000000000000040000010000000000000000c000000000001400400000000000000000800000020400000040000000200808081040002008000200100000000000000000000000000010000000000040008001000000100000000040020004004000000000020000000000000000000010004000400420c0000000020000000040000000010430000000000040000102000000000080001080000100000022004000000000000000001010000000000000000000000000000400000000000000000080200000000000000000040000400800000000080000000010200040000800000000081000000000010000200000000000008008a0800000000000102000000280000400000004000400000000000000020001800002000080000000040000010004000000000000000000004000000000010000000000020000000000000001008000004000000000000012402000008002000002000000000000000000000000000041010020000000041000010000040000000000000004000800800010000000000004000004000400000000000000080002010040000000000002000000100000800000002880088000800002000000008000000000080008400000004000000000400000008009800000020800000040000400000000200008000000000000000000000002008000000000000000c000000000040000000010080018000010040000000000001200400000000000000004000000000410000000000840880002100008000000001000000000000400000002000000140008000000000000000000082000000000000408000200000000000080000000000000330000000000040000008002001000080002400014080020000000002008001000800000020000000000004000800000000000000480000000408000480000000000000000040000000400040000000001200200000000200800010000000100000000010000200020000000006000000000200000000000000000000000000040000000000400000000000400410040000002000000000800000000021000080000200040040400001900000100000120000020010004000040002000400000240000000088220000008000010000000000000000000010000000000000000008000000000040000200000000000000000000040000000000010000000000000000000000400008000000800000000000000200000400200000000004000000000010100000000480200000000008004000000000000000500004000004000080001000000004200000000000052000000000000000000000000000040000200000000040000000400000008000000000000000000000000040000000022000000000000000120100080000000000000000000000100010140100000000000002000000000000000800000000000000401240000000008000000000000401000000004000108000000000000000000000000000400000000002000004000004001004000000000000080000050000000400000000000000000000800800020010080080002010400010420000000000808000000000000000000000000200000000800020000000000000000000000000000000000000080000000000000000004000404000040000000000040001000000000000000000000008002000000000020000000000020000000000404002100c0000000000a00800000080000100000200800018000000000000000000001000008002021000000008000008001000400200000000000000000000200000a001000004004000000400000000000000000000004010a0000000000000000200000000000000000000000000880200000400200400000000900090000000000000000104000000000040100080200000100402440010030080000000000040800000000000002080204000008000001000100000200004000000400204800000000180008200000010000000002200000000000000000000000402000000004000200000040002000400100000000000000000000000000300008000001002000000000000800000000000000000000002000000002002000800000000000000000800000000000004000400900000890000080000300100010000000400000000900001000000000800014000000000000000000000001000001000000400000000000001081008000000200000020000200000804008000800000000040000008000042020000200000008000000000000810000000000000000000008000000001000000000000880000020210000000000000000010200000000000000008005008000000020880000080001000048020000200000000000200800000000020002015000002010000000000100000004000200000100004000000000400008000000080000020000008000214000000000008042000800000000008000000000001000000000008000600008900000000200003000020008002000000104000000000040000000004000080000000010000000000082010000018018080001012000100000000000100000001001082000000000000000202010000000000000000000000000041000000001000000200000005001000000000800004080060020000a00000010000000000000440000000400022000000000002000080000800001100000000000000080000000000010200000000000000200400000000000000020000010000000000000000002201008010000000000000000000000000000000000800000000000000408004001000001000000100010400000080000040000008000000280000000010000000200004000100800000000004000000002000000108800000000000404000000000000200000000000000001000000000000000000000000400000000204080000000200000000000000000004000000000000000040800000088100000000100020001000001000000020010000020400001001000000040000000000000000000008000000044000000004000000800220020000c42000000008000405004000000001000000000040000000042000002001040000000000000000200000040100000004000000000400000000000900000000000002020100000008400020400000020000280000000000000c0000000000030000000000000000000000008008000000000000000000000810000000001000000c0040000100800000000800000100000000000000000001000000010000000000080000000000001200000000000040000000000420000040000000040000004000000000600000000000000120002020800000000000000000000004000040100000008000000000030080000000204080000000820020000000a0a02000001000080000080000010000000000200000004000080008000000000000000c002000000400000040000000000000000000000000004800002400000000000000002008000024000000804000000040000000240010000000000000000000000800008200000090000000001004000000000000000000000040000100008000400000000000100000000000000801200800000040000000000000c100001000200000000000000000000000000000000100000200000000800000002000218200000000000000810000000080000008008010000001000000000000200010000400210100000000000000000040800002000004010400000000000000000000000000000000601000008000000004000004810000000000000000000600000400000020000040108000000800020000040000000000000400000000000080008000000000000000000000010000048000010100000800000000000000800000000040200000008010000200000000040000020000000000000004080000000000000004000000000800000000000000020000000000000000000000000030000000200100000000004000000000008000000000010000000000000000080000010000002000000000000000000000000000200000000000400010800000080000000084000404000000002060000000100000000000001000002000004008010000100004040000000000000280040000040100000020000008000004000000002000000000400099030000000001000108000000000001000400000040000002010008000000000002000000000000440000080000000000000040220000000000000050000000000000001084000000000008000800000040080008000030000020010000000000003200000900000000000400004003004000000000000010000000000802000000000002000000001000009000000000000004080000000000800400000000004100001000000800000000040000000000000004040001040008048000080000010000000028000000050000000000800020000000400400000000000000000004000080000020800000000000000200000400040000000000000080000000000000040000000040000000000200000000001000000000010020001001000000000002020000100800000080800400000010010001000100800010000400000000000002000080004000000008100400000000080000200000000000000040002000200001000008011000120080000080000100040000000500000008000000000002000800100000012000000040000000000000202000010000400800080000000300000000000000000200000000200200020000040200000000008000a00000000100102000000000000000000000000000018000000000020010200004000000008000000000904000308000801014000000000000000200100001000200040000000040000011400000000000000000000000220060088002500800000000010000000020000000000000000028000042003004800000040000010008210800002000000400000800000000010080000280008000000001000108000000010088000000000000000011000000100800001000000000400000010102008000000000000100008400010000020838000000010004010000000000010000060000021040004000600000000000400000000000000004000000000000000000800082000080000000008000008004001000000010000000040088020000c0000008080000020108000002000800000001000000000000100010c000000000800040004000000000400000000000000002000010000000000000003040000202080000044000808000000000001000000000800000002000040088000000000000000000008000010000a00021008004000000000000010000000000000050002000000008000020000000000080000000000012008000040000000001000800000080004000000010000840010080002000000000000000040000a100082000020800000000000001000000000000000000300020040000000000040010001000000004040000000000028000000001810000010000000040000040000008000082800000000010a0000400010104008000800002800000200008000000400220000000010000000000000040000000008008000004000000001000001000040000000400110000800000000402000000000000000400000400000000000041000000000104004000000020000000400004000000820020a000400000000000208208000000000001100000000000000008000083002080200008004000208000040802000000000001000000000024040040000000000000000000000009100000000000000800002000004402000300160000400000100000004000000880000000000000000000010000000000004000000000000000000010000004200008008000000000000000000080000000010000000000001000001000000000000000000080000040000000010200000080100100400000002000800000004000000000000000000020000002004200100001000200800000000000000040002000001000000000080000000000000000000000000000001000000000000000002200008040800008002000000000000000000000000000022000000400000a0000000000000000010000000000401000000000008010000004400000c00008200000000000000004040010008002480004000202000000010000020000002800040000000000080200001000040000000004000002020000802000002000000000000061000000000000500000004010020000000400000000000000200000104000000000000000000002000100000000308200000010009800000000000100800200100001004000000000000000000000020000200000000008020000000000008800000020000000000000000000000000008800002000000000000004000800002000020000000080000080000000000010000000000000040000001000800000000000001000020000010000080000000000002001000091000400000002000000000000880000000000401000000000d000040102200000000000200200080084006000000000004020080004000082000000010000010080000000008000002000001000000000000000008000000000000000000000000020000000202080100000010000400000200000000010000000020000000400000000008000100004000000000004000000101000000000400000200000000004000800002001000110000000000000040000000100004000000000000000001001000000000000000000002020001000000000400000000000000000004000000000000040800000010010041400000064000000080008000020800000100000000000b000010000000000000000000000020000000001000042800000202000002208000000020400000000000000000004000000021010000004000000001800021040000000000000001000240000000000008000204001080000200000001000000000000000000000000300000800c00a000000001000800080000000080000010400024000100000000010000000000000002000010001000000000000000100120000000000000800000000008000000848000000000020020000800000024400000000000088000004400000020001000002010000000000000040001004020028000000804000000000000000000000200080000080000044000000000000000012000080000101008000400000011000000100000000040020010002400010000000020000000000000008000008000000000000000001000000000000000000004001000002000000000000000020010000000000000000000000001000000800001000000406000000040000410000200000000000000000000000100008004401002108802004000008000000000003200000000010000000000000000000000000000000000200000100002000000040080000002000000000000000000000000000100000000000200880000000000004000000000000000000000200080004000000000200040000020000000000000000000000000000000000400010000002000000020400200000000000010010000000000000480000000010000188800000000000000000040080000c00000000004000000101080800000000000000000000000000000020800000000000020000000800002000000002500000008001400000008000000000000900000000000000000000010000000000000000040000800200000000200000000000000000000000002000080000000000080400000000800280000002800000000000000004000000000000000010000000000000500000000000000800000000000000000000000000002004000000010080000000000000200000000004040000000004000442000000000040000000000100000000000000000020280020000000c0000004000800000100000000020040001400000000001000000000040100000000002000000000000000100000240208000000000800000000008100000902100000200001000000000220000048404000101000000010000000022000000000000010000000000000010400000000000010000000020000000000000000200040000000001010480800010000021000010000000000000000000000100000000000c00000000001000012000000000000000008040100000200000110000000002800080001000000000200000000000002802000000800000000080100000800000000000000008000000000000000000000000000000200000000000000000000020000000000000400000400004000000801000000000000008080008000030000000000000900000000000020000000000000004000000008000000000000000100400004000840001000020002000200000000000001000000000000800001000000000000000102000000000000050000080000400000000010400000000800000000200000400000080000004004000404001000040000000000000000000000000000000000004100000200400001000801000000000000800000000000080100004000000000100000000200010400000010000080a0100000000000000001000020100020000020040000000000004000020000000082000000008080400020000800000000000000004000010000000000000000400020000000400000000200000010000000040000100000008000000000000000000040000010000002000100000000100000200000040010000000880000200000200000020000000002000000000000000000800000200000010200052020000000002000100000000200000000020001014010000000000004000002400000080000000000001000000000000000000000000000000000080000020000000041000000004000000010000000000000000000000000000000000000040200000000000000090000000010000220000002040800008000000000000001023002000020040000000000000000000000002004008000000000010000000000002000200000800000100000000000020000000010000400000100000040000040000000000040800000400008000080000008000200008010000000100000004100200000000020000000000022010010000121000108004800000009000000000020000020908000001000200000000000200000400000001000001080401000008a0021000100010080000000080041000000000008800900000020120000000000400000000240000000000300008000010000000000000000000000000000000101200000000000200000060000000000000080000308001000800010001000100400000004800000000000000000000010000000000400000200000000000100000000000a000000000010000000000022400000000000800000048000081000000202000000000000000000c022000020010004888000010000001000000000000000000000000000000002000008004000000000040000000000400010000001000100000000000000000020810000000028004020000001010000000000000100400000000080000802000000400000002008040000404100000108000008000100080400000000000000000001000000000100004000000000100800040000000000040000000002000080100000000000000002000000000000020000000020000080000000000000000010000000080400110000000000010002800000000000000002000000000000020000000000000040000800008000000000000000001000000020040004000020000002b080001020000000000500000042000000000000000000000081000000000004000000100000000000000002000000080000000012000000000000000200000000000000000000880000000102000000100040000000000001010040008000200000000010001000001108008004001004000100000000a00000080000100000100000000802004000040400000010000000000022020000040000040100080000000090400060000000000000004600000410021000000200040000000000048080000000040b00008408020020000090600000400008000000200040000000010000080000000080000000020000000080000000000000100000008000001000010088100000200002000000400000002000000040000800c000000000004008000020000008000800000000000000000000000000000000000000001100008002000000088100000020000800000000000000000002400840000044010000000000000000004020000000000000000001000800000010000008004000000002000000000000040100000000000800000000000000000000080001000000000000000000000080400000000000000004000000020040000000000004000010000000000000000200008001000008060044002000000000000080d0800040000000402000800000000448400000000000801000104008800220000000000002000000010000010000400000000000000000004020001010100000008008000000010000000000010000000000200000000010000001200000000000080000000000800004020000800304000000800000000808010400000002000000008000400000000000045000008000000850401000000000008000000000000400000000002000000000020001000400000000000000000000000080100480200000404040000000000000000000080000000000000001000000000400900000200048000000204002002000060010000004000000000000000000040000000000080200000000000004020200000010000448000820000000000110000000000000000000000030008000400020000004000400200000010000040000004000000208000000000000002000000a0000080000c0830000000000000500000002020000020000800001004400000000240800000008000140000000000020000000004000000408010000008080000008000000000100000000000000000000000000002012000000000000200000010000000400000000000000f00000000000008000000012000020000001000004400000000000000040800800200000000000002c0000000020400000000006008000000100000021010000800002000000000010000200000042004010010004020000004400040081100000800000000008000000010000040002000080000000000200008000000000000000004200010000100010000081040002000000000103000000040020000000008000010040201000000000000000010000000080000000000400000800000000008100000440010000400020000000080000008200000000000004400080000000000000001000400c00000000200000000010001000000000040040024001001100200000004020000000000000000000000000020080000001000000000012000402000001020000000000004000080000000000000000600000000000000000080000000000000c0290800a000000008000100000801000000080000000020000001081400002010000000000000000000000000004000000000000010000c00202000000202010900000044400100000000000000000000200000200000400000001800004000020100100008000008000900000080000210080200800000000000000000002000000000000000000200000000000000000002010000200000000010800002000000000000800010000000000400000000080200000040000000000000100000000000000000400000000000004002000000020001000000803c80000000010000200000001000040120000000400100000000000002a00000a0000000000040000004000208000000000000000000000101004000002000000000000000000010020000000000242100000c0000100000000060001000000000000000200080200000000000000000018000000000100020080000000000000080000000000000000080000000000000020000000040000000000002800000000280000200000000000000001044200000000000000a00000080000000000000000040200000000001000000004010000802000000000100000000040000080080000040010000800000002000000000000000120080000820008000000000080000800080010000000000000000000000040000000000080000000000000020000000000000040001082000100400000000010000008020000010600028000000000002000000000000000000000c000000000000000002000000008000002000010400000000000000000000000002080000000000000800000000000012000000000000000020001002000000000000000008200000000080000018800000020000000000200010000000400120002000000003080000440000000080000000000000000004000000008000000000001800000040000006100000000000c00040000006800000000008000020040000400000000000010040000000000000000000100001008040000000000000000000000000010000000000020200010000002004084000002200810000000000002200000000032010000000000000240000200000008000200020010000000000000000000000081010000000000240000000800000000000000000400040000008008400000000008000040010000000000000020000000000000000000000000000000000000020000400000000000000000000000000040020024080000000000000002000002b0000000000002200000040040000000008000000040002000040000000000000004004000000000001800000000000000000000400010000000000000000000000200100000c000000020000030000000000004004000000000400000100000080000300200000200002000040800000100011000080000000010010000000000002000000000000000400001000000001000800000000200000020000000004100000001000024000080200000200000010000001000088008000801000000800000040040000004000000000000008001004001100240000000400024009020000020000000082000108000010040000000020001000001000000000020010000000000000000000000000000000000020004000000000000001000000104004000400000000000100020010000800400000040000000084000000000000000000002002100008000000020020004000000000000000000000000480200100001800000024000004000000000000800000000000010000200010000000000809000000020108000000000000000022002000000000001200000010000008000000800000444000000000004000010000040000000000000000011000040400000010400000004100400000082000000006000000000000020000088800020000000808042000000104000000200400000000004000000000000000000000000000000200000000403010000000020000000000000000c000000000000000000004000008000000020000080002001009000000000800040000600000002000400002000008001000300001800090100000003200000000000400000401042000100000840000000000000000000001001080000080000100008014020000000000000000000000000010000000014000040080800000000100100000040020000000000000040000000200000000000600000400004001000000010402200002000040800100000000200000000800000100000004400000000000000020000000400000000000000040000000000000000288000000002000800000401000100000040010000004004001008200800000000000000004000000180000000000000004000000000000000001008008000010000080000200000000000100010080080000000000000000000040800000040000002000008404000000000000000000000081000000000024000000001000000000000040000000010000000000400008080200000000000200800081000000046000000000000c00000000200004040040120001010800000000900001000000000000004000100008000c00020000000000000080000008400010001100000200040000010000000004080400000000400400008080022000024020080001000001000008002008000000040100000000002800010000000000000020000000004000000000100200800080004000000008000800400000020000000011004000020000000008000000080000000101000000000000800000000000100000030000200000000000000001000900000000000000000000408000008000000000000000004018100004000000005080040000001000000008000000000400440000000000001181200020000040000800800000000000002000000000040400002000080000100000000400020000000010000000000040020000000000400010000800000002000000001000400000400000040000004040002000008000000000100000000000000000000002404008000000000000881000000002005004000000000000002800000000004000000048000010080080004002240000000001000000404000000000001800000000000200000000000000000000000000000000000000800000000180000000000010000002200001100000000000000000004000000000000000000000000000000004000000008000000000002080000000000000020000000000000000020080800200080000000000010020020000000000000000000210000000002000402000000000020210000400400082000000400000000020000000080800002000000000c000800040001000010000012102000800000000000008000508000000000000000000042000000100244000000000000084001000400000000001000000000a010100000020040042008000008408000000800001001000000000a00008020000008000000004000000100008010000000800002402000000000000000000000200088004008080004100000000600000a00040040000000000004000000000800000000c0008000000022002024000842180004000000050000000000400000000000000000020000020000000000000000006602000000000000000000000000000000000800000000000002200000000004000004000000000000000000000000000000000000002000000000000100000000240000600000000002000000040000000000000210000000000200000000000000000000000140000020000814000000800000040100000010400000040000000000200000800000001000a00000000020000010000000000000000010000000000000000002000000000000000002000000000000000020000000001000000000000000000000020000100080000004008400000000000018100000000000090100000410000004000800001000000000100000800000000000000400000000400000200001000000000000000000000000000800040000080000800000002000080000000400004000010000008000000000000000000000001104000080000000080024400a00000004000000000880010000000000002000000000000040000000000020000080000000204002004000000008040000000000010000000000008000000c00000000080000004000001000000000004000000400000000000000400000000000001020000000000200000000010100000001002000000000002000004410400100000000004020000020020000000900000000000000000000000000000020000000010000000000000040002000000009800080000000008000000000020000000004000000240000008000200100000000000000000001000041000200000000001000000000020000008004808000000002000000040000000000010000000000000004000820000000008000004000000000000000000503000000000008000400000000200000000010100000020080000000000000000000000000080000000100000000000000000808000000000000800010000000000000004000000000400000000000000000000000048000200000000000000000010001000000000000000000800000400028004000000000500000008000081000000000000000000000000100001000001000a00040002220000400000200010000000000004210000000001900040002000400180000000000000420000000000080800000000010400000040000004000000000000000000080000000008002004002400200002200000400900000000000100800000400002000000000000800000408000000400000100000000000000400000000081108000000800020000000000000000000004000000000200000000000080800000840000f00004000000040000801081000000200000800000420000080000000010001100800000000000010081000010001004000000000000000008200008010000000000000001000200000020000000400000000000008002000000000000000010000020100000000000000400000000020080000000001000000000000000001000004000200000000060000000000100400000000008080200000000000000000000000200020000000000000000000000000000000000000008000800000080001000400084000000400000020000800101400000000000000800000000000000022800000000000000480000000000000000040000000000200008000000000000000004000040000000008080102002000000220010000000000000400200000008028010004404000004000000010100000000802001000000002208000000008400200000000020000800000004000108400000001000800000000000000000000000400002000008000000000000020023000000000000000000000002500000000000040200000000000000010000000000000070000000000008000000000000002000002000000000000008200000004015000000c000000001000000020000000000020000c040400082010010080000000000100200c000000000080000000000010000000c00000000840001080000000000200044010020810000000080000000000400000040000012000000100000000000000004000000000040000000000200000000400000000000000000000000000000000000000000000000080000000000000200000008000000000010000400008080080000000008000000080600000000420000020000000000020000000420000000000000000000000000000000010000000000000100000000000000000000000080100000100400000000002008000000000000001881000000000000400000000000404000a00018000200000000000000000800000000000000000000000000000000400400000000000000000001408c0000000080000000020080000000200080000000000005800002000000000000200000040804000020000000801000000002001000000004000000040040000000000000000010000000000000000002000000400000000000000000108000000000000010800000000000000000042000020400000000000400000000000000000000000000080000000000000820000000000000020001000000100000000000002200000000000000200002000000020041000000000100000000000000000000840000200000000020000000000400010000000000022080000000000020008000000010080000000000010000000002012000000000400000000800040004000000000000800000000000040000000202100800028000100000000000004008000002001000000000000028000000000006000000000000010000040000802000000000000008000013040000000080040004000000000000000000000000001060002200111000000000000000000000000001000010080000000020400100000020000000200000000000000040000000000000000000000000010008000010801000000000100a000000000000000000400000080000000400000000000000000000000000200000408000400000000000000a0001010000000040000000000000000080000000001000000080040000080030000004010001000004000200000000a1000100020000020001000000000000000000002000000000080000000000000200000000000000040000000000000000000000000000000004008000000010000000000030000200000000009002000000000000020040002000004000000000000800000000000004000000000000440000000000080000000000000000001000000000000210010000000000000000104000000000020000008102400000002000d00800840000000020000000000020000000000004400000000001000000000000104000000000000c00000000000000000040000000800400120000000000000000000000000280a000000180000000000300000000100004000400000c0000000000008100000000001000000000000000000000008000200000000100000000000000000082000000220000000800000180000000001000000000000000000008000000c102000020400020000800000000008000001004002000000000000200004001000000100080000080000000000020000200000000000000040800400002000008000000000080002000084000000000000000020040000080000010020804000010000080000000000400000088040000000044010100020000600001000000000000008000800000004000000028000010000000000002000000000000000040000000000000100008810000020008000040000000000008000001040000000000000000000000000080000000004000000000000020000000004000800000400000000000000008020001010000000080000000400020008000040000000000200020400000000000000000000400020020000000000080006200110000200100000000008010400220400000000000080000004020000002000040000100000000000000000800002080000000a000000008001002b002000001440000000000000000000200000000004000000a000000014000800000002040000000008008010000000000020080820000000000040040000000000000000000000000001050000200040000000000000000000000002080000000000200020000208000200100008020000000000084040000001000000000100000000004880400000000110080000000002000000000000000000000000044000000004000000000000000000012000000000000000000000800000000000000000000000000000000000000000000000000000800080400000900000008000000200002000000800400000008042040000000802040800000000000000080100000000001000010000800000000800000000020800000000000000800000000800800020040000042800000000801480000200000000400000080000080004000001000000000020000002000108000048000800000004000000040000000000000000000008000000000000000000402004000000020400000004080000000000400000000000000002000000000800040004000000000800010001000000000002000000002000000000000000000000a0000000000000000040100000100040000040000000000008000400000000100008200110000000000000000000000000000100010000800000000000400000000000000001080004000000000020000000000200040000200020000000000000000080000000000000080100000000400000020010000002100000000000200000020000000000080000008000000090000100200000000001000000000000000000000040220008001000100000800204020000000080000100000000000000000000000000000100400000000000400000000000400800400000000000080000100000800000020000000080000002000000000000000000002010000000000000000000000000080000800000000000000000100000004000000000000000000010000000040000008380200000c8000200000000004404010008000400000000004000000400000000000000000000400000000085000020000000002000080000000000000010000000000400100000140000020000000100000000400020000000000000200000048000004000000000000800000000000000100080000000000481020010000800004400200000000000000000000140100c000000000880000002400800000000000000000000000001001000000000000000000000000000000000001020000010000010000800000000000a03000000000000c080000000000020001040000028008000005000000000000000800000000000000000080000000000000040c00880000080000000008000000000000000000400000100000004000000000000088000000020000040800000000800000080802880000200000404000080000008000800000000004100040c0000248000000000000180000004100030400000000050001000040020005a80800000080010000000010000000001040000000004000000200000000000000000000000000000400000000000000000000100100000100100000000000000000000000000800000000200002000800020000080000800002000000000084000004000000000000000012000010000080120010040000000000008000000000020080102100000000006000000000000040900100000000000000000000000000000100200000400000000000000000000000040100000000000000001000000000c004000000008804100000000000200000090000000000000008000000000000000000040300000000000001000004001400c0880000004040000000010000000000080000000000000008100010000020000080008000000200001000000000000080000020000080400000001080200021021800040400000000000000000000000000008000004000808000000000002020000210004c200020000000000000040000400002000000010040000000000010010000000042000020004000001000000000000000000000400000200000000000080002010000000001000040000000000008000000000000000000002000000000a000080040000040010c00000000000400000000000000004100000400480040000010000008000000000000020000000200000800020000000800004000410000000100040000000000008000000000004200000000000000000000001000002000002000000000200808800002002004000000020000000000200100000080460100100005000000000000000000001030000000000000000200010040080080000000000600600080000040044000000024000000001100000000000008010010000000800804800000008100000000002000000000000200000000020000000000400020000000011000080000000200000000000000000000006008000000c1040000028000004010800000000800000000a000000000000002000000000006000100000300000010000040002400000000000000000000000400000000000000000000000000000100000001040800800004080000210008000000010000000000000010200400000000008020010000000000000000800800000000000000000100008000000000400000001020080000104400000400000000002000000000000000020001000040001000000020000000040002000000000000044040000000482040000000000000000410020002000000000000000062000404000000008090000000009800002000000000000100010000000000044000000600004000000000040000100208000001000000004000000000000010000000000120010400000000000100000000000000000028000001010000000002002000200000000000000000000010000000002000000000000000000108400000000000002000000000000000000081000000108000004020000000040802000000000008000000000001001000100000000000010000000040000000000a0000204000000000000010040040000000000000000020100000000004000400000000080000000000000000000010000000000000000000000000000000008100000100000000001000000000000100000108000020400000000004010201408000400000040000000100000000000082000004008000080018000040000000000001000000000000000000000000040000000000000040000004000000008010000000003000010000000100000000000000800000100002000000020000000000400000010010000008000004000202000020001000000000040004000002000000800000020000400000201000000000000000000c80400880001020000001400104000200000000a001008002040000001000002000002000000000000400000020000880001000000000100008000002000a01000004000080504080000000000800000000000000040000000000800000000000000000000002000000800000040000000000000000000200080000000000020000000000000800000000000480108040000008000000000000010000010000010000000080020400040000000008000000000010000408100400400000000822040000000000500180000000000020000040000000000000002010000000000000000400080000000000000000000000000000000000002000000010000040000002000000200008000080240000800000000002028000000000100000040040000000000000800100000000020000001000000000000044400220000000820000080010004800010008004000000000004004400000000304000000000c00000000010040000000e0000080020000200000000100040000000040284000001a0411000000100202020000000000064088000080000000810800000002208040020000000808800040005100000400000020820000000000004800000000000000000000000000049010110060000004000082000500001008000000000040020002000010000080000000100000200010820201040002280000005000041000001010110014000040200000800000004000000000000000000000000000100c0100000000000008000000000000000060000000000000020000000000000000300020100000100000000100002008008000200000000000080080000004000000000000802000000000000000000000002000800400000000000000000082000000000000000080800000088000080000000000000000000000000000002000000000000000008000004020000000000001008000800800000040040000000000000000004000020000200000800000000000040001000082000000000000000080008088004100000000040400400100000000190000010200000000000000000000800000000000080010006000000001000000008300000000000000000000008000000000002001000000000000104000020000200c00206001000000000480000020010002000002000000200000040000080000000000000000000001002000000000000000208420000000010008800000000080000000040000000000000000000020042000000000400000000000800000000000200000002000880000000001040008000000004000000000000800080200091802400040000000010000000000000000040000000000000120000448004000000000a2000004000000410000000000000000000808000000000000020000001000004000020001008000000002004000000000000000002000000000000000000000000000000000000900010000020041000000020000600000000000000000204000010000004008080020000000000000020000000000000000010000120000080000044100000008000010400800000002001000004200041000000004000000000000000000800000080000000140000000000081000000000000408800000000000022000000000000420002000004200080000000000210000000000000000000010040000000800000000000000000000800000800000080020000000040003000200002000000a10200000100000000000000001000008002000010000200302040000000200000000202400000100000001000000000000000001081000000000004604000200001040820002000200000000000020000000000000000000220000000000402840000000000100000000000000000000400000000000040081000380008010000002800000000000180800000000000000000004000000000000040004300000000000000040401000000000101000000000020200000000000000000000080002000800000200000000000040000080000004000000000002400010000000000010100014040000021000000200000088000000020880000042000000000000000000000000000000002000000000000000000000000008000040000000000000000080000000100000100000000000010000000001000000000000000040040000000010002000040000000000220040100000100020008000200000000000000040000100204000000000000000000000000000040000000000000000800000002202000000000004008000000040001000000000200000000000000001000000008020000000000000008040400000000000048100000000000000000020000000000000000010000000000000000004000100400000018000000040002812001100000000c10000800000000084002001800800000400000000000000000180804280000000008000000001001200000000200020000000001802000080000000006000080000080000000000000800000001000000000000000080001000000008000100020010000000041000808000802009014400000000000000002010000000200000880000000002001000000000000000000000000200000000000002000000200000000040000000000000000000000800000000400800044020400000000002000000000200200000000000010000000200000000101000800000000000100000000002004000000000480000001020040000000000000400000400008000004000010000000000000000000000010200000000040000020000000000014000008000001000400000000080002000000080000000000000100400a00000020041200000040000000400000000820000120008400040000000040020400000000000810000000400000000008010000000000000040008104000008000000000000100001000008400010000010800000000800100000800020040080080000000800040000000002000000010000d00000000000800000010000000001000000000000014200010000002080000000000000210000000000040004100000000000000000000040000000000c0000000000004000000400000000001000000800000100000000000008000000000000000008000000400204001008480000140000001080000000008240000000000000000200000000408020200000000000000000000400000040000000000000000000000500000000001000000004004000000000004000000000001000002000000000000000010000004005000000000402010000000000000000000000008800000400000000000000000000000200800000000000000080000008000000200008000000000000001000000000100000000008000000000000000000080000000000000004000000000000000400000002000000000000000030048000000010000000400000000000000000001610000000400040000000001008000000100000000110000000000000000000000100000000000000000003000000000000008000000000000280000000040000000010000000000000004040000000800400002000808000200200000000040000000000000000000000000000080000000000010000003000000000200080000000100000000010000000000500000000200000040000000000000000400000002000080000100400000000000020000000000000040000000400000000000080400001000005040000000400000000020008000000000040000000040040080000000100000008000020000805000000200000040000009000000002000042000000000000002400000000000000080000100000000000000400000000000000000000040000000001000000400000200000010200002000001000400000000000040000002000000020000000200000001000000000000000001810000000000000000000000000420000000000000000102000020000000000000000000440000000000000000000000005020000000000000000000000000000000800000000000080000000400000000008000000000000400000020000000000020000000004400000000004000000000200000000090000000000100002000000000040000080000008018000000002000a000010004000004040000000000000160000000000000002000000000200000006000000801000008400000000001000c00040000000000000100000002030000000000000000000000000000800000000000000400000000040000000000000000000d000001000100000000000502200000000000000000080000000100400000000000000000000008800020100000800000000000000010000000000000001011200000000000000400081020000000000000000001000000000008400000000000040040000002000010000000004000020000080000000022000004000000030100180000000020002040010000200040000000002000100000010008020000000000400000000000000002000000001040000000000000800000000000000000080000000000000000000000000000200000000002000020000000400000001000004002000000100000000000000000000001000400100200000000000080000008000000000000800001002100000000000000900020200002000220010004040000000000000000000000000000000000040000000010000000000000000082401000000000001000002004000100010000000000020000202000000000040000000000100000000000020000000000004000000000080800000000000000100004004400000000000000010000400000000080000000000004008028000002000000000000008020040008001082400800004000000000000000000000000400000008801000000000000000040010000000001000000100000000000200000000080000000000010000000000000000000000000000000000100000010000000400201000000080400000001004000000002000000000000000400100000000002000000000010040000000a00000000000040400004000800000000000000000001000020000096200000000000000000004000200000000000000000000200000000200000000000800002008000000400000000800000000000000000000080000000002000000000000400000000008000000000000000000010002000000200000028020000000000000000000011000000142001200000000000000000000021010140100000000000000000220000000084800220800000000000040000020000800000000000000100000020000000400000004000080000008000010000000000000000000008000000000000022000800004200000000000400000000200000010000000000000000000000000000000000100800000400000000200100800040000000000001000000900000000000000280000000000000000060000000000000000800084000000001400002010000000008000100000000000000000000000000200000000008000000000000004400000008000010200400000002028000000000000000000000000000000000800000000000000001a00002000002000040005000000010000400000000200000008080000000000000000040000080001000000000000000000000000000000000002008000000000000000100400000000000000000000900201020000000000000000000000000000000004002000000800000100010000000000400000800100000000000000000208000440000010000000000000000020000000000000000000000000004100000000000020000000000000000000000400004000000000000000000081010000000000000000100000000800001080000401001000c0000000000000000000000000000020000040000000000004100040000002020000800000000000000000020080080000000084000000080240000000000000010000004000000800000000000000800000040000000000801000000000000000000080900208002080000000000000100000000000000080000000000000000001020000000000000000000000000000000000200040000001000000020040000080080001026000004000000000008020000000000000080020101000208400000000000000020080400000000000000000000000000000000100204000040000410800000000080300008000000000000000000100010000000000000000200000000000000000000400000800000000000000000010440000000000000000011000000000001000120000000420000000200000000000000000200040000001000840000004000000000000000000000018000100000008010008000400000000000020000000000000400000000000000000000000000008000004001000000080000800400220000000000000002000000808000000002840002000000408000100010001000080000001080020020000081002000008000100800000000000020000800000020c000040400020020080000000404000004000000000000000000010000000000000000000004800000000000000000000000800002000000000000200000000005000000000004010000080010000000012040000000003000010000001000002401000004000004000000000000000000000000000000000000840000000000000040000000000000000004000200024000000000200008000000000030000000000000000000000020000000010000000000080008002000000000000000000000000100020000240200008001020008000000000000000000808000000000002000000000000200000820002000000002000000000000400000000100004000000004020000000000010000100082200000000000000000009000000000002000000000000408020000000001004800000000040000000000000000000018000200040200000800000000200000000000000050200000141000000000000000000000400000200000001000200000000200400000200080000000000000000200000000080000100000000200400008800000000108000000100000010000000000000000000000040000000000000000000000000020000000000001808000020000000000002000000200028000000000000004000000000000000000000000800a0000000004000000000000000000000000240000000000005000000000000000000000000000000000000020010000100000040002000400000080008000000000001000000000000004000200001220000008000004000000000000000000000000000000000000000000010000000000000000000400220000000100000000000100000000040108000000000000020800000400080200000200000000000020081000000000040000000001000000000020000000000000080000810000100200850040000040000008000400000080000002000080000000100040000000000000200000000000000020010000000000800001001000900000000400200000000000000000100000000000440001000000000004001000000400081004000008000000030000000000000004000010400000000008000004040004000001000000001004000000080120010080800000808000000000800a000021000000802000080000c08000000800401000002000800220000800000000000000008008000400000000000000000000000220000040000000201000000002000000000020000000010000020000000000000200000410000000000000004000000000000100000000000000004200000005000000000040800020000000000000001401000000008080000400000000200000000001000000200000000000000028000000000020110000040000400000000040000040800000000000000800000000000000c000000000000c000000000000000000012028000000000000000000000400000000000000000000002000000800000000048200000200008000000060000000000000000001000000000000004100800000100800100200400000000000000000000000000820a00200002000120800000000c000000000020000400000000000000100000400000002c20000000002180000000810000000040000201400000000100000100000040000010240000100000000000010000000000000000084000001000000200000000000040000008800008000000002000080000004000020000004000200000000000000000010000002200000a0000420202000000000000200004000001000000000000000000000040000000000020100000000000020000000000101000800020000000000000600000000000000000000000000004000000000002000000000200000000000000000008000000000000800000000020004000000000400010000000000000000000000000098000000200000000002000000000000204000000004080000000000000020000000000000000004000400000000001000400000000000000010020010000000000002000000000000000002000008000200000000400000001000800001400000000000000000212000000000020000080000000800088002000200200000040000000000000010000200000000000004002040000000000200100000000400020000000040000000000002000000008000000080000100500020000040010000000000400000000000008000020100000000000101000000000000000000000240000010010204804100020000100000800000000200000008000080000000000000000000000200000000000000000000000002000000002000000000109004010000000000000200100000020000000050000020100000000000000000000000000020088000000000010000000000000040000000010000100004010000000000008000080400000010000000000000000004000000000000000200400000108000000000000000000000000210000000000000800000000000000008000100000000000000009800000000040000400000000002000200100000000800000000000000000001040000100008000000000400000000002000000000000000020000000100000000000280000000002000000100000000000000000000000000000000000000000000002000082400000802200000000000000008000008000000000001000000000200000000000000000000000000000010000000000000010000000000000100000000100500000000000000800000000000401040800000000000000000000000000000400000000000000000006000000200000020000000000000000000000000000000008000002020210002000004001000200800000400020000000000000000000000400804000001000000000000000004000000000a000008000000200000000040080080000000000000000100000000000000000000000000000000000000040180040000080080000100004001008000000000000108100400000000002000000000000004000010000040000000080000000000010000000004880400000100400000000004001000000000000400000440020000000090000000080002000000000004100000000000080000000004000000002000100020000020000000000400000001000000100000000000000020000000000000000800000000041000000000000100800000800001000000000200000000040002002080210002000000000000200000002400000000000000000000000100200000000040080000080008084000002000000000100000000000040108000000000002000000800000000080000100000000018000000020801000000000000000204000000000000000000000000800000000000000000000004000000000000004004000000200000010000000000000008000000000000020001000000000000002000008000002000000000000000000000000000001000000002000003000001000110004040040400080800080108100000000020020000000000000000020001040000002001010010000000010000004001000010000100004000000000002100088800420200000002000040100000400004000400200000000000000000020000000000000000400004000000000000001000500000000000000000000000000000800000001000000000006000000020000001000001000080000000000000000001000804000008010000000000000000000000000000002000020000202080420000000010001000000001001a02000000000000080408200000000000000800000000000000000000000000000000000001200008000c000008002000100011000080000020000000020000001000000020000010080040000004002000000000001040000010454000000000002000000000002080000000000000000000000000008000002200000000000000000400040000000000080000000200800000000000400000008000000000000000000000000000200000000000004002000000010000080001000000002000000000002040800800024000000000000000000000000080000000000020000004000100408080008000011800000000000a00000000000000080000000000000410000001000400000000000000000000000020800000000200000000400000800001000000000002000000004000000200000000020000000802000000000081000000000004800800000000000000000000001000000000000000000000000040002000000000080000000000080000000010000014810000080000000000000000010000001000000080002000800040020008000000000080000100000200000000040008080000000401000000000001000000000008200040100000000008000400000000000880000200000002000010000000400000000000000120020100080000000000000200000000000000080800800000040019000000000000308040000000000100010002000010000000000000200020100000001000020000000000000088000000000050020000000000004000a000400000000000000000004000080000020080000044000000000000100400000040000040000000002040000000002000300000000000020000200200000000000010000000100400000000000000000000000000000000000000000208000000100004202000020040220800000000000100000480000000000800000010000000000001880000000000000000800000000000004000000000800000020100000200000800000000000000100000020000000010440022002200200002000020000000000000000008004000000000090021000000004000020080000800000000000000000000000000000000004000200000400028000000000000000000010000000000000000000d1800000001080000000000200000000004000000000000000000000000800000000400000000000000000080000204000280100000000004000004000000008000000000000000000000000000000000000002000000000000010000000000090000400000000000000002440000002240000000000000000000004000020000800000020000002200000080000001c00000000020300a0001000000000000000008000000000000008000000000001c0020010000000000000040100040010000000004000100000000040010010004040000000000200000000100000060000000000200002001000001000000000000000000000000000000080d000000000000010000000010000040000000001008420800000000000080040000001000000000000000000000000000420020080000000000000008020009000000080000000002090000001008048104410000400000000001000000008004002000000240100000000040180002000000020000040000000400040005020000000000020000000000000000000000080000800400280000000000020800000000000500020000040000000004000000000000000044000410400000000000000000000000000000000000000040000000080000040000000020004000200000000000000000000000000000000080000000000000001000010000000000000000202000000004000040002000000402000000000400000000000102080200420000000000000000040200480020000000040240000008000000800000000000010000480010000000008001000001008904000000000000000000000020008040001000000044100000000000020000040080040080000000000008000080000002000010000800000000040000400000000000000001000004120000000000100400020000000010000000000000000008080000000000000000210002080000000000000000000400040040002000003008000000010100020100000200200000040000000018000000000004000800200008000200000000028000000000004000000000000000010004000000000000000000002001000000008100200000800800000100000000000000000400000000000000102000000000800000020000000000000000800810000000000000200020000040000000000000004008000000000000000040000000010001000080000000000880008000000000040000000000008000210000000000040000401020000008082000000000000000210640000001000000000000000000200981000000008000000000008000000000001000008000010400000000002000000000000000000000000000000002002400000082404004040000000000010000080040200000110000000001000000000000004000020000000800000000000000000000000000000408084030001000020000000000002000000000000000000000000000000410000000000000000018004000000008020003000000000000000000000020000000000000400000010000000020004000400020000000004001000000000000000000400000000000000000000000800000020000008000000010000000000000000000000000000000010000000000000000000000000080020000000002000000020001004000000000040000800000400000000044000000000000000405100006240000008000048804000000000000080000000000000020000002000000000002100000000000000000000000000000000000100000000100000800000008020000000000000010000000000000000004000000000000000000000000000000000000000000000000000000000000000800000002002010040002000000000000000000002000000000000040000000001400000000800002000100000108048000040c0400081000000000102000000000000400000000002000000400040000000000000200001000000040000000010002000000800000000000400040080000000300404000000080002102000200020000001000010000000120000000000082001000004000000000000000000000000408000000810000220080000040004100000008000000000000004000020110008000001002004002000000000000000200000000084000001000000000000000000000004000000000000000000000000000000c8080000000000000a000001001400400000080000000000000000040040000100000400001000000000080008000000010000008000800000104000000120000001000000000040200000001000000200000000000010000000000000000000000000000001000000000004000002400002044000000000140000008210020000000000000000210020001020000040000004114000000008800000000040000000000000000000000000000000000000000000000000094001000001000000010204800080080000000400010040000000000000400000000800000082020000008000802000000000000000000000008200000090000000083000200000100000000080000000004000800882040800008000000080c0082008010000200408000000042002020008020002002000000a000000240000000000000000000000000000000002000000000000000000000040000000002000000000000000010040000000000010002000000000000000000000001000000004000000000000080000000000c0000080001000800000000081000080000000408004010010040000000000000000000000000000000000010000000000000248000000000000020000000000000000040000200000000000000000400004001004000000000000100000000004800000020000000000000000004000200200000000000100000000000010000000800000000004040400120080802004000000000000208000014000000004008000004000200800004000000000000000000000400000000000000000000000800000000000000000000000000c000800800000000000000000082000000031000000000001000000000000200000008000104012000000000000000000000000000040000060800001000000000000000000000000000000010000000000000000000000000102000082000000080002000004a0000000000000000800000100000000000000000000000100001000200400010100000000000000040400200400000000800080000000000000000000038000000004040008000000000000000200008000210000000000000000000000010001100000000101100000000001008000000070000000000000000000000000000000000020000200000000000000000108000000000000000000000400000000000000000800400010000080000000000000000080012020200000012000000000000180008000000000000801080008040810040001200100040000000024000800000000000000100100000000020000001002800208000000800200000000004000a00000004400400020000100000000090000400000000000800080000000000000800040000000000000000000000000000000000000000000000001000000000090008010000000000010000000000000840000000040000006031018000400000000080000000000000008000008020000004000001000000002000004000000000000800000000000004000000000010410004403000082000000000000000400000000000000003100400040000000000000004000000000000000000000000000000001000400000000004200200000000801000000000084000000000000080021000000004222002880002000000000000080200008800080080000000000008000000000080000000000000000100030000000000020200000000000804000000104000400030000002080008000100800600020000050060004000000008000000100000000000020080000000000000000004000000100000000000000000000000004000000200000000011020002080000000000000000040200000000000000000000000100000000000404020000000000000009000000000000000080080000000000000000010000000000202000001400000004000000000000000080004000010000000008010000040800100000008000000000000000400000010000001000001000001000000000000200020000000000060000000000000000000000000000000020000000000800004004000200000000008000010000000000000000000000000000000002000800020000008000000400001000000000000000040004000000000000800000000020000040000000000001000000004000000001800000a00000400000000000000000000000c00000000000000040000000000040000000000004000000000000010000002000200000000000000080000100000000000000000000008000008020040000000000000008000000000800000180800000000000000400000000000000000200000000000000100000000000000004404000000008000000000004000000020010004080000000000000a00068000000040004000800000000000000000024000000010000000080000004004000000000000800000000000000200000000000004000000000000000000000000000000000000a00000000020000000010202000000000000000200000200000000000082000040000000010000000000010000000100000001200010000000200800000900000000004100000000080000000000000100002000000000000000000400000000020000100040002020000010080000000001000000000000003000000000000040010001040040000001088080000004001000000200100001000c00000001000000040000008090040000000000000000a00000000000000002000000000000000000002008000000042000000000000000000000000002000000200000000000000206002000000000100000001000c00000000000020000000000000000000000000000000180000000040200000000000000802010000100100000000000000000102000000000000000000000000000040010000801200002000404008000200000000004001100000200000000040000000008000000000400000060000000000000004000000800000020010000000800090800000000110100000020000010010400000000000400211000000080000000000000000800001000003000000400000000008010000000000000000000001000000200018000000000200000820008002080000000000000000800000800008200080000010000000000000000000004021000000180000000010000000000000001000000002000200000002000000010284100100000240e020a0000000040000000000020000000800404002000000000000c0800000800000000000802000800000000000000000000000002000000404000200100000000000000000000000000040004000010008000020000000000080000000200008200000000080040000000000010000000020000408000000000000020001000000000000020000000000100000004000008018004002001000080000000000488000002000000000000000000020020001000000000004000000404000044040000000000000000000000000000000080400200002000008010000000000000000000000200000000000010000000010000000000000000000040000000000000000000100800000900000000180010010800000000200000000000040000000100000004000000000000000002000040010000110000200000000000080000000000000200000080000040400000000000000000001000000000000000000010100000002000000000000010000000004000000180000000000000008000082000000020000000008044000002004020000001d02000000000100000000000020000000040000000000040040000024000000080000000402000000000000200200008400000000080000000000020010000010400080000000100008c0000000000000000000002001004000800000000000400020400000000000000008000044001000000000000008008200010000000000000000000000000010000003000000000000000000a80040080200000000000000802001800162000000000000020000000000000000000000000002800000420080060000000000000000000000c800002000000000000000000c00000000000000000010004000000000000000000000000000000000000000000000000000000100000000000000000000008000000000500000000005000000000000104000000000001000400100000000000000000400240080100000000000000000000000800a04c0000000201000000000040000002000000000000000000000080000000000000200000000801000000000000000000080000000000000000080500000000020000080000008014010000800000000000000000000200000010000000000002010200000108040000400000022000308200404020002000000000042114000000000000000800010000000000000000002000000000000000000800080000000000000000008020800000000000000000000000c00000000080012000001000020400400001200000000000000020000000000008001000000080088000001100040000000001000000000000200100000000000000000000000000000000200000000000002000100000000000000000000000000020000040800000040000000000000000000000000041000000000020000004004100000000000000010000080000802000004000400000020002880000000000000002002000008000040000000000020000208000002000000000000000800002100020020020004000800002804000000000000400000800840000020000000000000040000000001000008000000000000080000480000000000401000000000000000000200000000000000002000000000000000800400000000800000000800400000010002000000000100000002004000000000000000000000020000080000004200020600000000000004000000400080000000000100200200008100000000004000801000000200002000000000000000000000000000000000100400200400000000010000000000000000021000000100000040000004000100000322000000000400000000210001000000020009100000800020000010000100000000002000000000000000201000000000000000010040002000000040000001820c080080000041000060000008044000002000000800800200000000000400022000048000000000042008008000000000101000040080000001008004000000100a000000041000000000008000000000410480000000000009000000000200220000000000002000000000000200000000080024000000000000000000000000000040000000000000002000000000000000000104080400208020140000000000000000000000000000000008000008000404000000000001202800000040004100004000000000200000000011000080100000008000000001020000400000800000000000000000000000000001000400040200000020000800000000000000000802000000000000080000000000000000000000080000000000000000000140000000000002000800400000000000080000000040000000000002004800000000000000200000044000004008000000000080400000006000000000001020000000000800000008000000000000008200002000080000802000001000100000000000000002020000000000000000000000000000080100000020001000004000004000000010000000011000000000000000000000000000100100000048000000000000804000001000010000280000000000000000008000002008000800000000000000000001000000000000000110000000000001000000420000000000001001000000000202000000000000000001020008100000100040800000000001000080800000000020000000004000080010000000000000000000000010000002001040000000000800000000020001000000000010000000040000000000000000000000000080000080008000000000000800000000000000000000200010000000400000000004200000000000000000000000000400000000009000000000000020810040000004000000080000001000000081000080000000180000000001000080000000000000000000000002000000000000000000000000086000000040210000800000000300200400000010001000001000048000000000000000800000190000400000030200800000100000000000000000000000000008000008802000001000002000001040051000000000000000000000000000000000080000004000090000000000800800100440000020200000000400000000210000000000000020020000000000000000000080080000000020000008000000002000820001000000004000200000040000000000000100000000000024200080000000000020030000000020100200100000000000800010000800000020000000600000004020110100000000000004000000008200801000000020000040000004000000000240000002004000000000000010020000000800400200000000000000100008000400000002400000000000000400000008000000010012000000004000000000000000000000000411000001000002000000004800001400080000800080000000000000080000200000010408000000000004000000000000004010020000000000000000000000000000800000000000000004020000000000000000100000004000064000000400000000008001800000000000200000010000000020000000000000000000000080000000000000000000000000400800000000204000000000004000801004000002409000000008000000010000010000220400000000000000000000020002004001000800000000008800000000000000040004016000008800000000000400010000100000000000010000002000008082000080000100008000010000001020001000000080000210010400c00000002000000000201000000000000100000020000001000000000000020000000210200000000000000000800000000000001040000041000000040000100000000000000400020000200082100000000000000000000820000080000000080000000000012020000400100200100000000001000000000000000400000820800000000000040020000000000000800000100000010000800000100042000000010000200000000000000010010000000000000000000000000008000000080000000000000020002200000100100000000000000000000000201080040000400000000000000000000000400008000000400000000000000000010000020000000000000000000000080000000000000000409000002000000000000000000000000000010240008000481810100080000000021000000000000040000000000800410000000002080000000000000000000000000800000004000000020008000040000000020000000082004000000000000010004000010000000000000001000000000000000000008000000009600020000000000000002008000801000000000400000001200200004401000000000100000800210000204000000000000100000000000000000045801200000484000000100000800002000200500000000100000002000000000010000000000000100000000000000004081000003000000000c20000000000000024002400200000000000800000000100004000000000000000480000000000000000000000000000000000000002000000800000408000000400201000001000008008100000000000400000000000100000000020000000000000040000140000000000000000100400000002000040000000000000020810000000080080000040000000000000000000000002000800000000000000000000200000000001000000800000200000000100000000040000000000000000410000080000000000000000000100001000000000200000000000000000000000000000000000000004000000004000010800002050000000400000000a000000000040000000000000000000000000000000000008900500000000000800041000004000000000010000000000000000000000000004000000400840000000000000800018000000000000100002200000400400040000400000000000001000000000004a0000000000000004400000000000000801000106000012010000000100000000440000000000800060000008000004010000000008002040002000120000000000404100000000000100000000080028080000080304600100008000000200008000000000200000000400004002000000020110000000002002000100200000000000080000008042000004000282000000000108100200000000000001100040020000000000000000040000000000000000000004000000000004000000000000000000100000000002000000004800000008800000000000009080060002008100000001020100000000000028000400000000000801000000200000220000000000000000000200040000000000000100008000800810000020800800000120000000000000401040000000000000000000040000000000800091000800000000040000000100020000048005000200002008000000100000000040000000011008008440000004000100000000110000000000002000000010010004000004000000800000010010000400002000000000010000180000000000000000000800008000100080410000040000000000000800090000000000008004000008000000100000000808000100000000000000000000000001000000002102000002000000010000080804000004000200010008000040010001100000020000020002000000000a0040200000000000000010000002001000100000000000000000000001000100000000000000400080000800080402008000000100000014000008100a100102400000000020001000000000000000000080000000800040400040000000000080000010000001000020800000000000000000000200400000000080800140008008112000000000000001000100000000000008004000102000000000000000000000000000000020000000001080000000000200400010000000000000002000100000000080000883000000880000004001001000000000042200400000080040000000012000000800040000000004000200000c008000020800000000000000800000804040090000000012000001000802004000400400600000008000000000000020800400000000000000080100210000000404100402020004002080208000200000000000000000000000001010000000000000000000008804004000040000880000000000800000000000000001000000000000000000000000000000000000010000000000a4000020000000800006000000010000000050000048000000200820410000000800281044080008010218000000000400000010000000000100040000002000800000000000000002000000000108020000000000080000000004000600000400400040010421001000000001000000000000000000040000000000800200000100010800800000000042104000008028400000008000000000000000020024000080000840200000000400000800040000000000000802240041000000200000400000000000001000082000000200800001000000000000000000000840000020000002200000040000000000002000200000401008000080000000000000000000002000000880000400010000002000004000000000000010100000000002100000000000000000000000000200000000000040008001000000020000000000a00400000000040100000000009000000000041000000000100000800000004000080000000000000100004208100000000000000080000000000000200000000000040000004000100040400000000400000000200180000008000040000022410000000081000000028000000010200a00004000001000000000000000000004010000000001000000010000000010004001020020000000000002000000000000000000020000000000000100000020140000000000000000010000000200000000000008100000205000000000000000010000000800000800000020000002000020000000000000800100000000000000000300000000080200000000020000014000000100000020010000000000000040200004000041000000000000008000000009000000000000000000028000000000020080000100400010000000400010000000000150000000000000000000000000000000200000002003000100000000020000040000000110020000000000010000440000200000008001000000000000000800000000000000000080100000000000000000000000050000800000001020010200000003000000000020000040008000000000000000020004000000000000120000000000000000000000000010000000000000000000000000008000000020040000000000000000000000000400000000000080000000002080000000024800000001000080000000004004000008000010080000000000040400004001000400040000000000000100000800009020000000000020000000000204000840000000000000008000080000000008010000000008400000000008400010000100000004000600400800001000000000000011000002000000000000000000000000000002004800000000000000600800001000200182080204000000c0000080000080100040000000000080000000000000008000000400040000040100000000000000010000000000001000002000000904000040000800000000000000000000010001100000000104000000001000000000c000800001000100040000000000090000000000000002090140000008200400000000000080020088020080001000400800000001200010000100001000000000500000000000080000000280000000000000800000100000100000002000020000001000040002004000008400000000001000004000000020000000000000008000100020000100000000000002022000000000000000000000000100000000200000008024000800000000100040001020000000004000000000800200000000000000000000000000001000000000400100100000000800000000c2000000000001000000000010000000004040000000084100400020000000000002008000000000010108000000000800004000000000000011000000002010200000000080004008002200400210008000001002000400000200000000001400000000000000020000000000040200100000000000000000000000400000000022800080040002001000002c0010020000004800000000000000000000000040000000000000800002000000000200000100040040102000000008020000040000000080120009000012000000800000000001008000000000000800000000400000010200000000000000000000000800000000002002000000000000400800800008000080a001204000040000000000000000000000000000000000001020000000800000004002000026080000000020000000000000000000000000100000001000000000000000400000000000000000000020000000000000000000120000100000140000000000004c00010000080050000000000020008000020000000000808200000000000000001800000400000000100040000010000000000000140080000000008040040000200000030800000000010002000004000000000000180100042000000000040000000000000001000000000000000000000000000020000010001020080000000000090808020000010000000400000000100a4402000000000001001000000000200004008000020000000000000001000808060208000800000000000100100002000080c040020000000000404080000010020000000000000002100000000000000342000800010200000000001000800000000000100400000000000000000000000000000000000000000000000010000000008204008000002048000000000000000000000000000001080000820004004000010800040080000000000000010000000000000000800000000020000024100000000010080000030000000000802000000400000000100001004100080000200000800000000000000040000004000008080004000000000000200000000011000000000000204020200000000002000001440000040001008800001000000000000040000014000010000000000c002200c00000000000000000080200010000001000000002000000000820200a4000080001900000040000000004000000000008000410040000000200000110040880800100800202040100000000400800400080000000020000000000080000000400000000000001002000000000200010000080000a0000000020000000000800001000000000000001000000000000800000020008000400000000000010000000000000000000000000000001000010000040002000000000000100000002000000000002000020008800004000000002000000000000400004010000001000002000002000000000000008000002000000000000000000002020002000000100008000000000000080000004000000000200000000080000000000001000000000200000820010000000000000000000104000001000000000000000000108000400000a000000010000080000142000000000000000000000008000000000000000000001000020000800000000000800200102000000010010008040000000140000800000020000000000000040010800000000020000004000000310000000000000800002800402200000080040004000000200000000000000000002020000000000000800000001000000100200000000c00000000000000020000000000000000020000000040000010000000000000004000004000000060400000080008000020400008000001001200000a00000008000008004000000000000200000800000000000094200000c000000000000010000100002282020000000000000000004000000000000000002000800000100000000000000000000000000000000800000020020180000600000000000000000006080040010000401000001000000000100000000c00000082110000000000000000000001000000200088000110000000000000000008000000000c0002008002008400400000000000000000000000200000400000000100400000000400000080000000000000000c0000000100000024000002004800000000000000000000000200000000002000000000000000000020000001000040000000000800000000000000000000000000008002081000111000000100000000000040108001001002004000000801000000000002000000005000000000000c000400040000000200400000000100000000008000000000000000080004000000040140000200000400000003000000200000000000000002048100028000c00000000000040000020000494000100000000000800004000000000180030080000000002300100000001000000000040010000000000000000200040100000040001100000000000000000008000000008000002048000000000000800000000080400000000000061000c000200100000010000000008000004000000200000000800000000001000000000004000000400000000000004080000000008000000000000100004000200000000000008800000008000002001000400040000000000000000000401000800000080000000800020000000000004004000001400000400040800000000000202000008000000400000000000000000000000000008000000410200000000080000000000000801040000000300000000000000000022040000040000000020000000000004000010010400000001002004008208800200000800000800400000000000200000000001000002140000000000400000000002000200000500000000080000000000000090000400000000201840200000040000000000000000000000000000400400001000000000022040002020000090000400000018000000000200001000004000000800001220040080000000044000008000000020100000200000000620001040001080002000000000080001000000000010004000000800004400008008000020100000002024000000000800000000000401800040020200000000008000000000000080000840400082000000001000000000000200000040000020000000010000000000040000000020120100000000000020000002000402000000080000000200200000008000000000000000000080000000010000000000000000000800000000000400000020020100000400040003000000200000400000040000001000000a00c02002000080080000000000024040002002040000100000080000000000000000000080008000001000001000000100000000000004010000000120000200000404000080000000004020100000001000400082000400000010000020000000000000400000000100000050000008000000000001022000000000000000000000000000008000800000000000000000000100090000000000000000002000000004000000000004000024200000000000002100000400000000004000000000000002001000000200800000000000000000210200000000080800400000000100100000080000000080002000000000000000000000001208000004000000800000080401108001000400020000046041400000000800000000000000000800000004080000200010000000000800000000041012000020004000400100810000000040000080050008000c000010000000000000002000000000000000000020000008040000000000000020000000000000000000010200000000000080002200300000000000000000000000300001000000000000040008000000000000040000000000800002804000001040800085210000000000040040040080008000000000100000000000000000020000000000000000000000000000000002000440000000000000000000000000000000000000010080400100440000000000080000010000400802008000000000000000000204002000100000800000c100001000080000000050000100200000800000000100000200000000008000000000000000000010100004010000000000400000000040000010000280100000100000000080000000000000200000000000440000000040000000008008000000000020000000000000000000000000000200020020800000020020100014000000000800004000000000400000250000004000000000000080000000420080000000000000040000000000000002000000000000108000000000001002400002400a20000000020000080008000000090020000080000000010000000400000000000001000800000040020800000010050000000000000000000080020100000800008000010002010000800000400081000000000000000008000000000000000000000000080000000800000000000000800000000000000000000080000000000101000000004000000001440000000000000000000000008000000101480000010000000200000000000040000800000008000000000880000000000840000800000001000000000000000000000000000000000040000000000000000200010000001000000000200000100000000000000000000000404000000000000000082004000000000000000000000000000000000000000001080080020000000008000000000801000000000100000800802000000000001180000000008000000000000000000000020c00220800000000000000004001000000040480001000000208480000a00100000000000800400000000108000000200000000000800080000000001400000000400810000000000000000000000000440000280000000000400200000000040000000000000400000000000000020010000000100880000004000000000000000000000000000004000000000000082040080000000000400000000000000000000000000800004000000000000000000000000800000000000240000000000000004004000000000c000008000000000020001000082020000000800000000000040000200040000000220000000000000000000000000004080000020000000004100000101c000800201020000000010600000000000000000080000000000200000000108040002000008008000082000000100000000100008000a0000008000000000000000000002000000000004012000000020000008000010000080008000000010000000010002140080040000000000000000000000000000000004808008000000800040040040800000000000028000100009000002000000001100048100040000000000000000400000000000100000000000080000000004000000000000010000000000012000000000050000400008000000000000002000000010000000000000000080000008010000001000020040102004004008000460200800000000100004004000008000000000000100080000040040004000000000100000000400000000000002100018000041000030000010000000080000000040090000000000400000000000010200000000000000000000000400000004000000000000800000040000008002009100c0000000010000200010000800002200000080000400000000000000000004200000000000000040000000100000000000081000000000000108000000000020000000020000804000008480000001080010000c001000000010001000000000000010000000000000000000100022000002020040040280202000002000020000020040002008000000800000001010000000000004000002000000880000000000808000000000040800000008000a00000000000001000080000000200200020100000000000000c000000000000080000000000000004000000000400000000001000001000000002200000000082000000000000800000000000000004100008000000000000100800000000000200000040000000000400000000000000200000000000000000000040080000000000002000000000000000000000a00000000000010800000100000400000002020002040000101002100000000000020000000000010000200000080000002a004000040005000000040002080040000400000000000401000000003000000001100004000000080000800000000010000002000000000000000000400200000800004240002008000000400000000010000000000000040010040000004020020100000010000102000200400020001000040020000040000060001000020000010000000280000000000000000080000200000024000802000000000000000000008000000000000000000221000000000000000000004800002000000020000000000010000000480000000000000000400000000000880000100000000000100000c00000000080000000000000000002040002000010040000000000081000000000400000001000000000000000000000000000000000030000012000100000000000000000004000000040800000000000004000400000000000800000000000010800000000020010100000000000000000400000006080001008440000000000020000008100000088000000801000002200000000000001020000000090000000200000070010400000008000000000200000040100000000020001040000004000000100002001001800008100000000000000400000000000080022004400100000000000000004000100200000010800000420002040010000200041000048400840000048000138000004000000000000400002000000000000000000000008000000000002002000006000000428000000000801000000000000000008000000080000000000000000800000400200400000000010020028000000000000000800000000000000040000008810000001060008000200000400000800000000000000000000000000000000000000000000020400005001000000200000000000220000000000000000000000000001000000080000080410000020408040004000010000000040000000008000010000200004000000040040000000000000000800183000800084100008000000002020020000000008044000000401000000000000100010000004000000040800000000000000000004200004000402000800000000000100084200000000000000000001000010000400028080000002000110000000000000000000200040000000000400004000000000a0400000000240000002000000010001000000000045404000c00008000000005040000008000400040000000000000020004000000040200002000000000000000000000000000200000100080000000000000000000004000080800000000100000000244080000000080000008000000202000000000100000040000000008000001002000000000000000080000200002400000100000800008042000000000000004000000c002000000000000000002180000000018000000000000000000000800808000004080010000000400000000008004000000001000000408000100000220000008000012800000020000000010004000000000802000004000000902400020000002000000000000000000010000000000000000000000000000000000000410100000002000000000000000000000000004001000000000000000000000200001001808000002004000000080100800000000020010008000001000000000000100000800140000000000000010000000000000000000008000000000040400000000000100500000004010000000000000000300000000000000008000000000000200000001002088000000080200000080080080024000000000000000040000000000010000020000000000000000000000000000002040120000008000000000000000020600000002000000000000000000400000000000000000000000004000000040000000000000000000000000000000000000002000000400000500010042040140200000008200000810000004002000000040000000000000040000001000100240000018000000000000010000000040000902000020001000000820080000000200010200100000040000300000003000030001010002200000800000000010000000022000008800002000000000000000000000020020000001000000000000000000000009002000000000004000001020000812001000120100400000000000000100000300000000000000002000000100000000002000100000000800a0400802000040008000000000000040001000000000002000000200000800800000000010020010080002000000080490000000000000000400000000000000000080400240100080008040000000000000000000000908008000080100004000005000000000000400000040000010000044800008000020000000000000000080000101000000100008004000000100000010008000000000000000040020000020000900000020010020000000001000002000010000400040000000000800004920010004000008000040000000000008000000002000000005800004000000000000000004010000000090008400000000000080010080000000000000000004200000000000000000440000400000000000000000000001000000800000100000008000104000000c0800000000000001000000008000100000100008080000000100000000000000000000000000000000000000080080040000000000a800000500800002001000000000400000010040000000100002200000000020001000000000000000002200022000000080000000000000000000000000000000000020000001008000000000004000000000800800080080000008000000000000000000000000200000000000000204002000000000000000800080000000000008000000010001000000001200000401000000000100000000000004001000000000000100000400000000002000000000000008000000000000000000008000000800000020000000040040000000000000080002080020000000400000000108810001000000000800000000000000000008000000000000000000040800600801000000000000000000000004000000000004000000001000400000000000000000020000000010000000000002000000000010040822000000000000000000000000000000010000000400200000020000200000040000020428000080000000000000000020080010200020000104000001c000000c000000000000000000000004008200000000000000004000080000000000400200000042100040000020002088020080000000400280000000001008000000000000000001000000000000000004410000000000000000004000802000008030080840020003004002004000000000400000000004000000000882000000000000000000110000000040040000000000000400000008200000000000000002000002000080000004400200000010080000000002008400000100000020000004000000000000000000000000401000000000000000000000000000000000000000000002000000000200800002000000802000000000100400000000100000000000000000000020000000000000000010000000020000000005001200040c00000000004020000000004000080200000010000000100000040000001000028000000000000000000000488000008000402400400400000084040000000000000400000000200000000000200040040002080000000810000008000000000000000000000000000000000000000002000000002000000000040002200000000000000008000000000000000100804004000000410000200000000a0800000000c000000100001000000210000000200000010000000004000049000000000004800000000000000000401000800002080000010000000010000080000004008000000040000200002a080000000c0020000000000000400040000000200200000080000000000200001000000000000040000000000000012000008000000000008000000004000000200000010000002800000000100080000080000000000000000000000000000400400000000080000002000000000801000000000020000030000000000008002000040200200000000000000000000000000400000000000000000000000080008820100010000000200000000020000004010000800000000002000000000004080004080000000000000008000000a800005000000000000000400040200000000000000000000100000000000000480000000004000004000000c0020000000000000008000000000200020000040608004000002000100000000000000001000000000100000000000600000020000400000000000800000000000002008000000000008000000000000000000000004010000001004000000080000840000000000000000000404000001420000004001200200100000420000020000000100000002000000000000042010000000400082000200000020200020000000040001000000000028000000000013080000200000010000000000010200800000400000000000000000000000100180800000200000000000020000000000100001000000000000000000000002400000000000200200000000040060100000000000001000000000001000000000000000000004100001040004400000040000000000080000000000000000000002002000000020000008000004000001000000000000000002000020000010000000010000842000000100000008000000080040080000010800000800000000000400000000200001020004000001200000000000001000000800100000090800001000800800000000008200000001000000000009000000000020000080c0000020000400000000000000000000000010000002000000000000000000000000000080000000000800000010000000000000008000000000000000000101000100000002000000040010000000000010000111400000004000000000000000001800008040000004800000010000802020000000000410000000200000000010010000000030040000000100000004000000000080000000012004000000000000000000000000000000010000000000002000600001000000108000004000008000000a000000000000000040000000000000000100000000010000000000002100000000000000000000000000000000000000208000004010000120000000000000010000400040010000000000000020000000001000120000100000000040020480002000000000000000000000048000000000000000000000000080000000080000080000000000000000000000010000800400000011000000000000000000000000608020000000180400000000000000200000000000000004000000300000000000000081000000000000a0000000080004100400000200002400000000000000000000000000000000000000000000000000020000002001010800000000000000000000000000000002080000040000000004200000020000000000000000000c00000000000800000000000200420000000000000800208100000000c001000010002000800010002400000000800000000000000a000000000008020040020000024004108000004000000000000000002000000000000200004010002000000000040040003000008000000000000000080000010040000400008010000000000000004002000000000180000008000024000000001000000200a0000000000400001000000002000c00400002004000049000000400000200000000000200800040002000002000881000040408520000010000000000000000208800000100082000000000800004000100002040000000440400000000000000003000010000000000010000000000000000000000000004000008000000211000001000001000000000010000000000000a0008000000020000008002000001000000000060000000000000000a0400000000000000000000000000000000800000400c000000000000000080000000000800000200000000000000000000000c000008010000000000040000020000000800000800000120040000000000000000008000004080000000008120010040002012400000004000000000010004000002000220010000809000002000001000000880000408000000000018000000010880000040000040080000000008000000004000000000000804000008100001080000100000000000000000000001000000000000000000004000000000020010000000000002000020100000000000400080000000010000000000004000000000000000000000001000000000000000001000000002012000000010800000000000000000400200000000000040000000000100000000000041000000000000000000000000000000020000200000000000001020000000100008020000000000000000000000200000240000000010000000000000000080002008008000000100000000800000080000020008000600000000000004000000200000000000020010000000000000000008004002000300000200000020000000000000000000100000000000000000008500000001000000000410000004000000000000000000000000400100c00000000000001000000000000400000000040008200002000000000000000000000000004000000800020400100000080000001000000000000000000000000000020000000000000000000000000800000000000000000001821002001800000000000800000000180000004008004000000400000000000002240001000000000001004090000000000400200000000000001000001000000000000060000004000000030040000080048000000800000000000080000000000000000000000000000000000000000008000000000000001000000010000008000000020000000000000000100000001000000100000000808000041080008000600800000000090000000008000000000000000a02000000000000000000c00000008800000000000000000840680000000000000008000200000000000000000000000000000000000100000000000000200000c0008000000088000000000000000208000800800000000001000000002000000000200100084000200000000200000040050080000000000000020000010400000000010040000000000008000000020010000000000000000000000000000001080100000000000000000000000000000004000010002000002000000000004200000000000800000000300010081100010000100000000000000000020000000200000200004000000000000000000000000000020400000000000000000000008010000002000200400020000000010000000000000008400000000000000000100000000014000000400000000000400002200000200000880000000000000000000000000000000001000002800000000000001080000000000020000000004010000400000400004000000000100000000000000000000080001008000400000000002040000000040000000008000000001000000000000024000201000000000000080000000040000000000000000054800000400000002000000000a000080000000400000000100000000004000000200000110000000000002044000000000000100000008004020000000000002000010000000004020100004000400000c00000000c00002000020000a000100480400010000000000000000004000002000800010000000000082000000080000000400000000000900000020000000000014000000000000000000000200000000000000000000800000000000008000001000000020000000000004008100040000200000000000000000002008000000000000020000000000000000000000040800000000000000000000200000000000000000000000018000000400000044800000000000400200020002000001000110000000000002000000000000048002000001001000010400100000000000000000880000090000000000000004000000000000004000000020900100000010000000000000000002008000000000000000000000100000000000010000000000000000000000000000000000140000001000103000000000420000008009080000000000000000000000000020a00085000000400000004000000000000800020000000000000010000000000800000000000000010000000004000008000000000000000000000000006010000400020000046802000100000020000400000000000000400000010000000000000000000080000000000000000000130000060000100000000000000000000020000002000000011000000000000000000000000020000000000020000000040004000000008000a0000000008020001000440000001000000000010850400000020000000000100000008000020000000000000000200000080000000000000000000000012000000000000000000004000000000004000014000400040000000000000000000000000020000000000000000000000200200020000004000000000020000000400000000000000000004000000010024000000000001000000000000080001000000000001000080204000400000a0000004100000000000840002000002000000000001010000000000a005100000000000000000000041008000004200000400000000000004000000000000010800000004002180000000000000800080000841000000000000800000000020000000000000000000002142480000000000000400010000000000010000000000a0004040000000000860000000000002400000000000008000082000000000000001000400020000000000200008000000100042004000000200000090000000000000000000000240000000004000080000000000000020022000000000000800068002221000000008000000000000000010040400000000020000808000002000000800000000400000008000000000000011000000000000008000000000000002004000800005000000c00000010000000000002000020000000000000000000000010000000829040000004000080000000d000000000000000000000100000001000000000000000020008000010000800000000040100000000000000001000000000000000010000000002000000800001011000000000030200200000040001001040000000000000022800010081000000801004010000000004000040140000002040000001001000000002004000000000010800000400000000020000000000101080000800000000000000000000000084080000000000081010000000000091880001000800000000400000000a000000000000020000022000000000000200008000000000000008010000000008000000004000000040000020000000000000000000000000000800002000000000000000020800006000800480000100000030002000000000000000800000090000000080000000000000020800400250004010010010002001140100001000000000000000008001000000000000000000000001000400800000204000000001200800000002400010011000000000000020000000000000000000002000000000020010000400822000040000000803000000000010000400000000000001000000000000000140000200000000000000000300000000000000000000000100000010020000000000000000000100001000400001080000000220000000000000080000100000000000000000204001008011000080000080000010000000000001000000001800800100040100000000410000808000080000820080010000000000002000000000000400000000004048000010400020000000000002000000800000000004000080008000000004000000000000400000000008001000000101000000500000000000000000020000008220010000000000a00000020000100000100040000000000800000000000000000800000100010030000000400000040000080000008000000040002002000000000000000c0004000400000800001040000000200000000000002020000000000000200000800000000004008000000000000000401001a0010020000000000000080000000000000040000000000000000000000400004000080040100200010020000008002000000510000c0008000000000402000000000000010000010000000100002004000000000000000200024020040001000010890000000800000000040000080000000000004800000000200884000020180000080004001000000000001000100000000000030010000000010000000000100000000000004000000000002000200004000000000008000000000000020000040000204000000000000000200100000000000000000000000000004000000000000008000010000000000000000000010000000000802000004000400000000000040000000000000000040000200800000801080000000000000000c00000c010008000040000002000801000204000400002000430001000000002008200000000080000000002000000000000000080004000000000002080000000000000010000100000000000000000000000000000000000100000000000000000000000000002000000000100000402002000000000000000000000000000088000010000000800000440000000404010000000009400000100000000000008000000000010008000000020000100000000080004010004020000000000002100000020000000000084000000800000000400000000800400000088000200008000000000000000000400000000100001000000000000220000040100000000400000000020000810000000001004000000000000002004020000000000000000404000000000100000000000000040000000000000008000001900000088000002004000400000400000040000100000000000000080000000200000000000000040000004000000008000000000000000000000020000000020800000001000000000000000000000800000000000000400000000000004000000200100000000002010000000002000000000000020000000040004000000101008000100040400000020004000000011000020000030800000450000080000000200010000000000000000040080000000000000000000002000000000200900000000200000009021008000000000002000000040000000010000000000000000000200000000000000000800008000841000000000400000000002001800001000001000000000000000000100100000000000000001800000000080040204000000000000400000200010000000000000000000000010010808000000000000000200004000000000000000000000000400048000020000a000812000000000004000004000000004004002000000200008400000000000800004000000001040000000000000000800200010400400000004048000000011000000000000000000000100000000000000000000010200040000000000800000000000000028100000000000008200100000000000008004000000200000001c00000020000000500000011000000004100000080000000080040000002080000010010250000000000040000000008000000000500000000000010000400000000004000000000000000000022000000000000000004000000401000002000000000220000400000080000000000000400000000000840000000000000000000000200800000000000800800101000100000200d00000000040040000400004000000108000000000000000000000000000040480000000000400000010000080000200008004200000000000040800000800000400010000000000000008022000000000020400000000000000000000000000000000000020000000000000080002000000000000000000042000000008000000000000000144000000000000040004000000000000004000000000000000000200001100000000201000000040000000000008400000008000024000000c0800000120000002100100000002000000000000080000000408000800000080808004000000000000000000080000040000080000000800000000002000010040000004000100008004000000020000000000000000000010000400000000000300800044000050000028010001000000402000080000000000000008000402000000040003300000100000220000000000000000000000400400041000002000000104000000000000c00200000400080000000000040000000000050040004000080890000220000000400000000001000000000000000800000000080000100000040000002000000000002000020011000440440000000000001000001020080200009800000000000000000000000080100000000000000000100008000000000000000000080000000000000040000000000000000000000000000200000000000000004000102000000000040000004010000400000000000000000002040020000000000000080a04000000010000800000800000100000100000000000040000000000000000000040000001000004000002000000000000080010038300010000000000000000000000080000000000000200003800000000000000020001000000000200000000000001000000010002800011080000062000000008000410004000400001000000000000020000040000000000008002000008000000000000000000000000002001002000000000000000020001000000000000000000000000280080008010600000000000010000080000802000020000000001000040000000010000000200000000080400008000000200200000000012002000000000002006004400400000000000400000000000000008000001005008000000004000800030000800000102000002000000000000000001000000000100100000000000200000000000000000050000000100002000000000000080044080000000000000000000042002000000100000000000000048010000000000000001100400000401010200000000000000000040000a02000000000000080000200000000000410800002000000110000080000000000001800000001080424000000100080040008000800030000000000000000012800008000002000000000002010100000001010100000000020010000000000000000800000000000000000000000000000100000004000600002000008000000000024002080000000080000028000840000000000000000400100000000000000000000006000000000000002101000080100020001010000000010002000010002000000000000018008021000001800420000004080000000000010000002000000000000200000040000400000000400000000010000000000000100000000000001000000000000000104000000240000440000000000000000000080004000200000000000004200000001020201100000000001000000000000000000404020000080000000000000200000000000008040002000002008400021000000020200000400000000000000800002000001020000000002040000000000005040000040080000000000000000000820000000001002400000000000420000080200000000000800400000000000000000000004000020000100000000000000000000000000080008000008000040000004304c000000000000000000000030001000000000000000000200100401000140000010418100c00000040000200000000000410000000000000042001000000000000041800080000000000200400000000080000000001000a2000004000500e000000000801401000000000000000000000000600000080000000000000000040000000040004000100000400000010100440000018000080c00000040000000008000000000000000082048000000000080020000020000004000000000000010041004000000008024020000040040001248000100000001080021000080000800000000000020000000000080000000000020000000000000000000000000020000100008000200000000000000000000800010000910000000000000000000000010000000000000200100000004000000000040000000000420020000000000040022000020000000808801140000020000000000000000000000000000410400820000008040800000000008000001000000000000000000000000000000000004000400401000010000a40000002000440210000000002008000001102000020000000020000000018000000000000008010000020000000000400000000000000000000000014030002040000000002000000200000000000000000010000000441000000001000000004000404100000000000800000044000002000020080420000a000004208040020000000000000000000000000000010000800000004000000010000010000000080002008000000000000000000000420000010000000000100000009000002048000000000000208000020000000000200003000000000000a008042000200020000004000004000000000000040000000008000100000000000000080000000000002000200000000000000002400000000100000000000804040024200004000000800000000000050000080000008040280400000000040000000000000000000000000043220080500000000000000000000004000000008004020020000000020000000010000000000000000088800008804801040000000000040010000000000800040000001000018000010400000200000001000000000000204001000000200120004000040000000000010000000000000000000000000000000000008000000000000000002000080020000080000000000000000000000004000000000400018000000000002000080000002200020000009000010000100200000000000800000000024040000000000002000000002004044000000000000002000000000000020200080200000080080800000010003088800001004000000080040000000000000008000000400000000000001000100000000a400000000400000040000000000000000021000000000000000400020001000008000100000100000000040000000000000000000000000000800000004000000000010010000000000002100400020100000000100800000000000001000000004000000000008240000100000000000000000200002020080000040000001000000c000000000000000100400040000000000000002000800000000000000000000000000000000200000800000000800001000000104200018000040000000000000000210000100000000800000000000005000000000100004080000000000000020000000000000000000000000000000000000000000000000000000000000004000000100000000000000008200100401000806000000000000000000000400400000000300000080000000800000000010000000000020000060000000000008010400040000000000002100080000080820000008000300000100000400000000000000000000800004000001000000100200000000000000000000000000000800001001004000002800000080000000000040000000000000000001000100000000000001200800000800000000000000420400000000004080040000108000000100000000001a00000000000004000000000010000000000000000008080000080800000200000020000040000000000000000000000000400000000210000000000210002003000000000400000000000000000000002000000000001000000000040000000002000000000000400000000000000200000000080000002000000040000000004100200000000000000100000000000200000004880000610000000004000000000200000000000000100c1000000000000200000000440020000004200400000000000000000002000008000000010000000000000000000000000840000000000080000010420000000002000100000000080000000000000000000004001000080040800200010c0000000000080200000a000004000000000000040000080000000020200000840000000000010000010081b00080004000000000020010000000004400000000004000000001000000000000010000000800001004002210000000000000102008040000000014000000000000804000100000000008020200000200000022000000000020020000000400000100002001000480800004200008020004000000000000004080000004000400040000000000024000000001002000000000000008100000802001000000000000000002000400000100008000000000001260000000000000000004000000040000000004000000000000830040200000008000010000000000400100000000001000000000000000000a0400040000000000000000000000000001000000008000004820010000000000000000000000040800000000001010040000000000001000000000000000000000000000000080000000800000000002002020000800000600800001000000003040000400000000000000000000204000000009000940000200000002020000000000000002000020400004000040000000000004100000020000000000000040001000040400020001000000000280000000000000020000000200000000a100000100000000100004002000002080800040010000001000080000000004000000000080800000004008200000004000074620020030000000002000040000200000408000200040000000100008000000820000120000000200004800080000020004808000000000000000000100000008008000001000002000002000000600000000000000000000000000000200000000000100000000004200200000802000000000000000100000008000200000000200200000000040000000004000000409200800000000000000400000000000000020000002200800000000180000002080010000a2001000000000004004000000000000000000000200000000002200040000000000000000000000000081800000000402000000000000008008000400001000002000050000000000000000000040003000000001000000c10008400000200000000020000008000000000002000000000000000024000000400000000000100400004000008000000010000080006006000000000000002000000000000800000000002000000044001000000000000000000000000000000000000018001010000000000000000000020001002000040100000200000000000000600014400000000008000000800000400000000000000000000000002400040008440080000000000000200000000800000000001c00100000000000000800000000004000000000000800000000000008200000000000008c00200100000100000800000020000001000000040000c00000100000080000040000050000000000000080000800000000020002000004000210402000000000000000080008000000000020100000000000200000000080000900000000000020001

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
private def omitHi0 : List ℕ := [688486579,688486640,688486650,0,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0],[688486470,688486589,688486650,0,0,0]⟩,⟨61,[0,0,0,0,0,0],[688486183,688486531,688486650,0,0,0]⟩,⟨119,[0,0,0,0,0,0],[688485759,688486302,688486650,0,0,0]⟩,⟨348,[0,0,0,0,0,0],[688484941,688486107,688486650,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0]
private def omitHi1 : List ℕ := [688484941,688486107,688486650,0,0,0]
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

private def omitGroup2 : List Step := [⟨543,[0,0,0,0,0,0],[688482537,688485484,688486650,0,0,0]⟩,⟨1166,[0,0,0,0,0,0],[688479855,688483703,688486650,0,0,0]⟩,⟨2947,[0,0,0,0,0,0],[688474993,688482802,688486650,0,0,0]⟩,⟨3848,[0,0,0,0,0,0],[688467067,688478841,688486650,0,0,0]⟩,⟨7809,[0,0,0,0,0,0],[688460631,688474876,688486650,0,0,0]⟩,⟨11774,[0,0,0,0,0,0],[688452073,688472405,688486650,0,0,0]⟩,⟨14245,[0,0,0,0,0,0],[688433441,688466318,688486650,0,0,0]⟩,⟨20332,[0,0,0,0,0,0],[688403284,688453773,688486650,0,0,0]⟩,⟨32877,[0,0,0,0,0,0],[688378470,688436161,688486650,0,0,0]⟩,⟨50489,[0,0,0,0,0,0],[688344996,688428959,688486650,0,0,0]⟩,⟨57691,[0,0,0,0,0,0],[688296805,688402687,688486650,0,0,0]⟩,⟨83963,[0,0,0,0,0,0],[688262442,688380768,688486650,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0]
private def omitHi2 : List ℕ := [688262442,688380768,688486650,0,0,0]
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

private def omitGroup3 : List Step := [⟨105882,[0,0,0,0,0,0],[688206032,688368324,688486650,0,0,0]⟩,⟨118326,[0,0,0,0,0,0],[688126615,688324358,688486650,0,0,0]⟩,⟨162292,[0,0,0,0,0,0],[688027481,688288907,688486650,0,0,0]⟩,⟨197743,[0,0,0,0,0,0],[687856352,688225224,688486650,0,0,0]⟩,⟨261426,[0,0,0,0,0,0],[687684193,688117778,688486650,0,0,0]⟩,⟨368872,[0,0,0,0,0,0],[687584103,688053065,688486650,0,0,0]⟩,⟨433585,[0,0,0,0,0,0],[687471523,688017688,688486650,0,0,0]⟩,⟨468962,[0,0,0,0,0,0],[687352326,687940485,688486650,0,0,0]⟩,⟨546165,[0,0,0,0,0,0],[687219127,687898491,688486650,0,0,0]⟩,⟨588159,[0,0,0,0,0,0],[686723350,687807286,688486650,0,0,0]⟩,⟨679364,[0,0,0,0,0,0],[686175631,687402714,688486650,0,0,0]⟩,⟨1083936,[0,0,0,0,0,0],[685791753,687259567,688486650,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0]
private def omitHi3 : List ℕ := [685791753,687259567,688486650,0,0,0]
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

private def omitGroup4 : List Step := [⟨1227083,[0,0,0,0,0,0],[685463415,687018836,688486650,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0],[684877544,686931229,688486650,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0],[684266775,686432965,688486650,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0],[683788905,686320460,688486650,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0],[683013796,685955095,688486650,0,0,0]⟩,⟨2531555,[0,0,0,0,0,0],[682304533,685545351,688486650,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0],[681513561,685245832,688486650,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0],[680476772,684754379,688486650,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0],[679737030,684209043,688486650,0,0,0]⟩,⟨4277607,[0,0,0,0,0,0],[678469373,684014637,688486650,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0],[677160186,682941386,688486650,0,0,0]⟩,⟨5545264,[0,0,0,0,0,0],[676429873,682705450,688486650,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0]
private def omitHi4 : List ℕ := [676429873,682705450,688486650,0,0,0]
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

private def omitGroup5 : List Step := [⟨5781200,[0,0,0,0,0,0],[675676743,682211073,688486650,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0],[673693489,681952320,688486650,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0],[669923763,680227819,688486650,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0],[667119103,678182594,688486650,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0],[665964582,677423159,688486650,0,0,0]⟩,⟨11063491,[0,0,0,0,0,0],[664747675,677028073,688486650,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0],[662611216,676206252,688486650,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0],[660835770,674891614,688486650,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0],[657892781,674430806,688486650,0,0,0]⟩,⟨14055844,[0,0,0,0,0,0],[653771665,671948625,688486650,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0],[650374896,670309690,688486650,0,0,0]⟩,⟨18176960,[0,0,0,0,0,0],[646734713,668551856,688486650,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0]
private def omitHi5 : List ℕ := [646734713,668551856,688486650,0,0,0]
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

private def omitGroup6 : List Step := [⟨19934794,[0,0,0,0,0,0],[644196255,666669507,688486650,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0],[641482817,666013398,688486650,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0],[637977571,663956069,688486650,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0],[635782119,662508152,688486650,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0],[631052072,661760617,688486650,0,0,0]⟩,⟨26726033,[0,0,0,0,0,0],[620766130,657778105,688486650,0,0,0]⟩,⟨30708545,[0,0,0,0,0,0],[612495709,651474675,688486650,0,0,0]⟩,⟨37011975,[0,0,0,0,0,0],[609516330,649507684,688486650,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0],[606420133,648495296,688486650,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0],[596396434,646411487,688486650,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0],[584730273,638471597,688486650,0,0,0]⟩,⟨50015053,[0,0,0,0,0,0],[574335629,634745326,688486650,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0]
private def omitHi6 : List ℕ := [574335629,634745326,688486650,0,0,0]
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

private def omitGroup7 : List Step := [⟨53741324,[0,0,0,0,0,0],[566262438,628076953,688486650,0,0,0]⟩,⟨60409697,[0,0,0,0,0,0],[561974623,626672135,688486650,0,0,0]⟩,⟨61814515,[0,0,0,0,0,0],[554579504,623789138,688486650,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0],[543688988,619277016,688486650,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0],[0,612898622,688486650,0,0,0]⟩,⟨75588028,[0,0,0,0,0,0],[0,0,688486650,0,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0]
private def omitHi7 : List ℕ := [0,0,688486650,0,0,0]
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
private def insertLo0 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi0 : List ℕ := [489575642,593078129,688486650,778143578,864113315,944766976]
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

private def insertGroup1 : List Step := [⟨80653661,[0,0,0,0,37526075,944242688],[462491963,570229303,673731790,769140311,858797239,944766976]⟩,⟨85969737,[0,0,0,0,37526075,944242688],[431866146,548461700,656199040,759701527,855110048,944766976]⟩,⟨89656928,[0,0,0,0,37526075,944242688],[393099471,521523074,638118628,745855968,849358455,944766976]⟩,⟨95408521,[0,0,0,0,37526075,944242688],[357614775,488507992,616931595,733527149,841264489,944766976]⟩,⟨103502487,[0,0,0,0,37526075,944242688],[317337474,461117262,592010479,720434082,837029636,944766976]⟩,⟨107737340,[0,0,0,0,37526075,944242688],[278607626,425074814,568854602,699747819,828171422,944766976]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi1 : List ℕ := [278607626,425074814,568854602,699747819,828171422,944766976]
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

private def insertGroup2 : List Step := [⟨116595554,[0,0,0,0,37526075,944242688],[240447414,395203180,541670368,685450156,816343373,944766976]⟩,⟨128423603,[0,0,0,0,37526075,944242688],[208397392,368871017,523626783,670093971,813873759,944766976]⟩,⟨130893217,[0,0,0,0,37526075,944242688],[169944929,339290609,499764234,654520000,800987188,944766976]⟩,⟨143779788,[0,0,0,0,37526075,944242688],[131983447,313724717,483070397,643544022,798299788,944766976]⟩,⟨146467188,[0,0,0,0,37526075,944242688],[90262404,278450635,460191905,629537585,790011210,944766976]⟩,⟨154755766,[0,0,0,0,37526075,944242688],[53542886,245018170,433206401,614947671,784293351,944766976]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi2 : List ℕ := [53542886,245018170,433206401,614947671,784293351,944766976]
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

private def insertGroup3 : List Step := [⟨160473625,[0,0,0,0,37526075,944242688],[15838128,214016511,405491795,593680026,775421296,944766976]⟩,⟨169345680,[0,0,0,0,37526075,944242688],[0,185183808,383362191,574837475,763025706,944766976]⟩,⟨181741270,[0,0,0,0,37526075,944242688],[0,147578526,366925078,565103461,756578745,944766976]⟩,⟨188188231,[0,0,0,0,37526075,944242688],[0,101395363,335766757,555113309,753291692,944766976]⟩,⟨191475284,[0,0,0,0,37526075,944242688],[0,50703778,292870647,527242041,746588593,944766976]⟩,⟨198178383,[0,0,0,0,37526075,944242688],[0,0,248882161,491049030,725420424,944766976]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi3 : List ℕ := [0,0,248882161,491049030,725420424,944766976]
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

private def insertGroup4 : List Step := [⟨219346552,[0,0,0,0,37526075,944242688],[0,0,209889138,468228713,710395582,944766976]⟩,⟨234371394,[0,0,0,0,37526075,944242688],[0,0,177537390,444260532,702600107,944766976]⟩,⟨242166869,[0,0,0,0,37526075,944242688],[0,0,140025240,419704259,686427401,944766976]⟩,⟨258339575,[0,0,0,0,37526075,944242688],[0,0,91363913,398364815,678043834,944766976]⟩,⟨266723142,[0,0,0,0,37526075,944242688],[0,0,46344914,358087055,665087957,944766976]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi4 : List ℕ := [0,0,46344914,358087055,665087957,944766976]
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

private def insertGroup5 : List Step := [⟨279679019,[0,0,0,0,37526075,944242688],[0,0,0,326023933,637766074,944766976]⟩,⟨307000902,[0,0,0,0,37526075,944242688],[0,0,0,276099136,633024835,944766976]⟩,⟨311742141,[0,0,0,0,37526075,944242688],[0,0,0,214816170,587841277,944766976]⟩,⟨356925699,[0,0,0,0,37526075,944242688],[0,0,0,170681694,571741869,944766976]⟩,⟨373025107,[0,0,0,0,37526075,944242688],[0,0,0,125084522,543706801,944766976]⟩,⟨401060175,[0,0,0,0,37526075,944242688],[0,0,0,89389759,526144697,944766976]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi5 : List ℕ := [0,0,0,89389759,526144697,944766976]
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

private def insertGroup6 : List Step := [⟨418622279,[0,0,0,0,37526075,944242688],[0,0,0,65083981,508012038,944766976]⟩,⟨436754938,[0,0,0,0,37526075,944242688],[0,0,0,39998423,501838919,944766976]⟩,⟨442928057,[0,0,0,0,37526075,944242688],[0,0,0,0,482926480,944766976]⟩,⟨461840496,[0,0,0,0,37526075,944242688],[0,0,0,0,450067827,944766976]⟩,⟨494699149,[0,0,0,0,37526075,944242688],[0,0,0,0,429529396,944766976]⟩,⟨515237580,[0,0,0,0,37526075,944242688],[0,0,0,0,408357986,944766976]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi6 : List ℕ := [0,0,0,0,408357986,944766976]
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

private def insertGroup7 : List Step := [⟨536408990,[0,0,0,0,37526075,944242688],[0,0,0,0,401157966,944766976]⟩,⟨543609010,[0,0,0,0,37526075,944242688],[0,0,0,0,379122536,944766976]⟩,⟨565644440,[0,0,0,0,37526075,944242688],[0,0,0,0,356423887,944766976]⟩,⟨588343089,[0,0,0,0,37526075,944242688],[0,0,0,0,340916498,944766976]⟩,⟨603850478,[0,0,0,0,37526075,944242688],[0,0,0,0,333048843,944766976]⟩,⟨611718133,[0,0,0,0,37526075,944242688],[0,0,0,0,284216218,944766976]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,37526075,944242688]
private def insertHi7 : List ℕ := [0,0,0,0,284216218,944766976]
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

private def insertGroup8 : List Step := [⟨660550758,[0,0,0,0,37526075,944242688],[0,0,0,0,241336992,944766976]⟩,⟨703429984,[0,0,0,0,37526075,944242688],[0,0,0,0,232516661,944766976]⟩,⟨712250315,[0,0,0,0,37526075,944242688],[0,0,0,0,214627414,944766976]⟩,⟨730139562,[0,0,0,0,37526075,944242688],[0,0,0,0,187164329,944766976]⟩,⟨757602647,[0,0,0,0,37526075,944242688],[0,0,0,0,158933697,944766976]⟩,⟨785833279,[0,0,0,0,37526075,944242688],[0,0,0,0,149350475,944766976]⟩,⟨795416501,[0,0,0,0,37526075,944242688],[0,0,0,0,89997480,944766976]⟩,⟨854769496,[0,0,0,0,37526075,944242688],[0,0,0,0,69494175,944766976]⟩,⟨875272801,[0,0,0,0,37526075,944242688],[0,0,0,0,38050363,944766976]⟩,⟨906716613,[0,0,0,0,0,944242688],[0,0,0,0,0,944766976]⟩]
private def insertLo8 : List ℕ := [0,0,0,0,0,944242688]
private def insertHi8 : List ℕ := [0,0,0,0,0,944766976]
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
private def mask_exact : FourthExchange.GlobalLow.slice terminal.bits terminal.offset 944242688 524288 = modelMask :=
  by decide +kernel

theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = R86RankSplit.branch 944766975 2 lowWeights highWeights (944242688+i) := by
  rw [←mask_exact, FourthExchange.GlobalLow.bit_slice _ _ _ _ _ inside]
  have clipped := insertGood8 5 (by decide) (944242688+i) (by change 944242688+i≤944766975; omega)
    (by change 944242688≤944242688+i; omega) (by change 944242688+i<944766976; omega)
  have lowOrder : [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] = lowWeights := by decide +kernel
  have highOrder : [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661] = highWeights := by decide +kernel
  simpa only [expanded,terminal,selectedRef,shared_reference,lowOrder,highOrder,R86RankSplit.branch]
    using clipped

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro i inside
  exact HighBand.result i inside
