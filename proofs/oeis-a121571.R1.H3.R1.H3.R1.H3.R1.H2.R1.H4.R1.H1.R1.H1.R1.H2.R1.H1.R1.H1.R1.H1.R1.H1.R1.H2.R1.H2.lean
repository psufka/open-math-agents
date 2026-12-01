import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
namespace HighBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount
open FourthExchange FourthExchange.Numeric

private abbrev rank : ℕ := 5
private abbrev ceiling : ℕ := 1283981311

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

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def modelMask : ℕ := 0x2214108000000040000000104000000000000000000000100048004010008000001000100020000000000004000000000000000000001000000000000004000400000040080000100001000000080408006010010000801000000080000000500000000000080000408200000008003200200000820000011040000000000000001000401000008410040000000020000000280008000000000000000000800000004000202020100000000c080800000001000100400200010101002000000000000000000000040400000100000000002000080020200000000000006000005000000040000000080000000000000000000040100200000800000800000010000000004000000004040000000002400000400000c00000000000001040000200000200000002000000000060000000008000000000400502000000000200000000000010008000001000000000000880000000800000040008000000000000000800000080000000000000040800000000082000000000400000020048010002000004100200000200200c00002000000000024010402000000000002000000110000180001200000000008002000001800001400000000000004000000480040800000000004120100000000020000000000000000000000000000000100000040800000000000440000000000221000800002000100000208000000000000400000000000008000000000120000200000000008004000000080200010000000000002020080000000200001010001010000000010400000a0240060000000001000008200000004080000800008800241000000000040000008010000000000040000020004804000040020000000000000000040020000000000100008000004000001012000000020000001000000200000002080000000000400004000000000000100000000000000000000000204000004000000400000000004000000800000000000080000000030000c000800120001280004000000000000000010000800001000004180404020000080001000001000002000000000000000000000000000020402000000000200088000000000001401040000000000010000200000000800000000000000000000000000000000000000840400000000000020000000000000000a000c00000000000000000000200000408000000800000000440100000200010000000600000002000000000000000000100000000000800000000000000000000000200000401000000000000000400000000000000000080000000002080004000000100000000010000080042000080000000000008000000040040000400008100000000000020a00000000000040000000100000000000000040200000004000010000000000000000000000001001000000000000000000004048000000000000000080400100000000000800000080000800002400000000000000004000000008004000004001c00000000000400000000420001000000000000a000000008800010040000000000000000000100001000000004000000000200100400800040100001002000018000a0004000040000008002000000000400000200000000020000020000000021000001002000000000010000000000001000000000008004200200000000000000000000010009000000000001000000100020000900000000100009600800008c0008000020000004000c01010000800100200200000000028000000001000000800100000000000000000102000000000080003004000000000000010000000000002000000000000001002200000000008022028000080002000000000000000000000400000000100000000000001400000000000080000000002000000000000000000000000000000000000000040000000000000000000000000000004220010000000000000000080080001020000000000000001004000000000000000000000000000000010000804000000100a4400001000000000000000001000000000000000008000000080100000002000000000000010000001000000008000200000000200d8040000010000000000000040000000000800000000006000140880000420000000080000084000000000010000040600010002000000000000a0c4200000000056100002000000000020002000000000000808008000400201000000000104000000000020010200000000000040800000800008000400200000000820000008000000000000410c4000000000000004200000010000000000000000020000200000000000000000100000000400000008000010000000a20000100100004000000000c000000000000800000140000000000000000000800000000000000408000040060000804004000080000000000000000012100404200200040002400220010000000000000000000000000000010000001000800005010000000010000001000000804000042100000400000000000000000000000400000000000000010080300001000400000010004000000000020800000002000000000000000020200800000800020000008000000400880100000000000000020000000100004000000000000000002000000000010000000000000800000002480022000000000201008000000040001008000001000000a0400000000000000200082000000000000000001000000000020008080000002041000009000000000800001100000000000000004010000000000080041110000000408000000000002400000042820000800000008000204400001000000000000000000000000000100000000000200806002000000000800240000200102000000010000000008000400400400000000040001000040000004200c000008000000080000002000000000210008300000000001100c000000000041000000000c002000000000000100000300000000020000000000080001800004040000000500000040000000044000000000080000000000000400000000000001000010020020200442000080200000208010000000001000080002000004480080000000005001000000010000000200000000000200002000002008000000000008000000000003040001200010000000000000000100000100002000000400000000000000000002000002800001004002000000400001020002000000000000040001080000000104010000a00000000000100000000000000000000000010000000002000000004400000000000000000000080000000000000000000000000800020000000000000000210000000800000002000000000000004000440200000001005000000000000a0000000000020000008000020000000400000000000002080000002000000030001000000000000000000000000000000040400000000000000000000000080000000001000000a20000000440001000008000008000000100000000100000000000080000000000000000000000002000200000000010000000000000000000200010008000000420000000000000000400000000002020000000000000000008024010200400000000000800042000000100000002010000000000000000000000800000000000100008000000000000000840000000000800000000000080000400000100000001000030000040000000088010020400000040000042810000000000000020000000040200000010200000000000000000000000000000000100040000000000204000000000000000000000100080000080800000002100000000000800000000000000021000040030000002800000000000080000010020000000000000010000000000062000000000000010000000000000088000408000000800000000080040000000000004000800001004000300000000000000000003000000000000000000020000000020004000000000001000200020000000000020044800000000000004000000010400000000000102004000804100400002000000480000028000040000001000480800000000000000000000000008000010400000000000000000000000000000400000300004004000000011800800040000002000000000000000402400001000000400000100040040000000000000000001000008000000000010000000000000080010000000200600000410000040011008800000000000000000120000000000000008000000004001000120048000000020040000000000000800401000000800000000001800000000000083100080000110400000000800040000400000000000001000400800001200100004021110004004000000000004000041002200000000000010000002000000080800200000800220040000000040000200000200000000001000000000000004000000000000800180010004000000040000000040000000000000000000000000000044008000000000000100000080020100000000000003000084200000100001000080000084000000008800000000000000400080000000000020000000000000000000000000020010020008000000000010000000000000000100000000080000000000000000002000000000000041000000001400010000002000000000800080000000000000000400200000002000010000000000084014000000000000000040101000008000600001000400000020014000000000000800000000000000000022001000000004002100000400000000000000000000000004000400000008000000000008008000000000000000200004000000000000080020000001010000000000004000000200000000000000000000000000004000010800000000000002000000000000400000808000000a00000000000000000000000000010000000420000000000010002000400800000000001800400000000a000000000000000000000001000000000000000000000020000002008000000000080000000000802000000000000002041010000800008000000000000480000000008000000040000400002020000000000000000000000002000000000080000008000000000040c24000000000004000000000000000000000002000000100000800000000000004000004000000000000000100000401010001000000400488080000001000000802000200001000100000200000000000000000000000000100000000080000000000000000019000000000100000000000000000000020000000000000400000000000800a000000004022000020000004000000000000000000081400000000000024000000200000800000000000000000000080000000010001080000002000c000009004000000000200010040000040300428000280000000800004000000000000062000012000000008000000000000000000000000000000005400000001000000000200008000000008000000080000000000000040000000000000000800000000001000000400000000020000041020000240000100040020000000000200008000000200008000000000100000100008080040000012000200000000000040000084000000000000010000400002003000000000000000000208060008000000002000800080000000301000000000000004000000000800800010000040000008080001010000000008000000020000200400000010000000000000000100000000000000000004000000000100000002040000000000000000000000001000800040000010000040000080000020000000018008001000000000180000000800400000000000000004000000002000060040000000008000000000100000044000400000010000000000000100200000000000000000000000000000000000000000000000001000000400000080000040000000000000020000000000040000000000000004008842000080000080000000000000000400100008000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000082000000000100000000000040400004100000800040000000001000020000000000000000000000000400040110000000081080802000040000000000000000000000000004000000000400200000200000000008000000000008000000000000000080080000000000000200000000001000001000000004000010000000012000000080210100000c000000011000000480000000014080020050000000600040080000041010020220000020000000000000001020800200004000000000000000002800000200000000000801000080000000000000000000020000000040000004000000001048c0000000008000000002420000000000008000000000001000000000001000000000020000000200880200000040800000000000100004800100800000020000002400040000040c0000020000008200000000002000000010000040002001001020000004008000000000000000020004000000000008000000000002020000000000000000000000000000000000020000001000000000004000000000000000000004000000080000000040003000000000010000004000000001000000c002000000000004020000000220000011000000020008000104000000008000004010002000100000018008080000100041000040000008000000000000840000000000000000000000041048000000001000000000000000000200000000000040000000000004000008000040001002000008000001000000000140104000080400000000000800001210010040000000008008000000101000000000004000800080000000000000000010004000000400000000000002000000040001000000002000000000010000080008800000000020000000000000000000000000000000000001000000000010000008000000002008010040000000200001000000000000000005050008001000008008020100000000000000000001000000800000800004000000000000000000000004000000210000800020000400000000000001000000000001200000000000000104400021008040440000010000080000000100000001000000000000022000000000002008080000000001000000000000004200000000000000000070000001010000000000005000000800000900000800000000004000000800000000000002000000000000400800000000000000000200000000000000000000000000000400800000000000000000000000020001000000000000000000000000000004000000400000000000000000008000000040010000010040000000000000000000000000200020800200000000000800000000000000080000080000000000000000000200000001000000000004000008000010200000000480000000000000000010000040080000000000000000800004000000000040010000003000000000008008a000000200000400000040000080000010000008002000000000000000000000000a0000000000000000000400000008000000000000000000000000000000010000000020000004000000000000000200000000080000000000000000012000000000200408020400000000100004000000010000000000000000000040000000001000002400000000800000000000020000000000000000000220000000000a0000800000008000080200000020000000000400080000208000008000040000004000008002200000008000810000040000000008008060002001000040000000800000000000000008000000400000020000000000004080008008000002000000000000000000800200000000000000004000000400804080100100000020200010000000000000080080000000000000000000000000000100010000000000200010000000000000000000000000000000000000000002000020000000008000000000000020000000000004001000000008010000000000000000000000020200000000000000021002000000000180200220010000000000000000000020006200000000000200000000000000000001000000000000080000000082000040000001008100040080001000000000000000000000000005000000200000420000020000000040000000000000400000000000000200008001004020000000000000400010000000000000000200000000800000000002000000000000008000404000003008000400001000000000000404400000010000400000802000004400002000010000000000000000000000400000040000000080000000002000000a01000202000000200000000488080000008000000000002001800000000000084000010010000800100000000000000000000000480020010000000000000000010000002200080000000008000080000000140000000000000010020000000000000000000400000000000000000000008002000040080000000000000000000040a0000000040000020000000000100000050800000480000000080080100020800004002400000000000010004400000080000000000010001000000000000100000001000000000000001000000000000000000040000000000000000000000000000000008000000000108000000000000000200002400000010000000000000000410000800000044000310000000000000000008000000000000000000a00000002408000000a0001011000008000000040180000000100001002003000800080000040000000480000030040000000004008000000000000000001000200000000000400000800000000000000000020030000840000402000800820400000000000020004000000000000000100000000000000400001004000008000000000000000000100008000000000000000000000000004000208000004002000000000000200000020000040200080008000000000000a0000000080010000020000000000000808000000000420000000000000000001000000000000480040000004000000000000000000000000200000020000000000000000200000000002001000080000800000000100000000000000400000400000080400000000082010102400000000000000000000000000000000000000000040004000000c04000080008000000000000000000004000000000000000000008000000000000000000000000000400000000000000000000000800000001004802000000000000040800000000000028000000000000441000000040000008000000000002000401000000000080080000000080000000000000000800000000080002000800800000000002008000000000400000080000000000000010000000100000400100040008000000008004000000000100000000000000000000000a00400000000000900000400000118000000000000000000002000001000820100020000000000000840020000000000000000200002000600000400004000000000000000020800000000000000000000800000040000000000000000400000000000000000000000000000000000000410000002000000000000000084000000000000000000000101004200000000000020100000000000004400020000000010000008000000000000000000000000000200010000000040021000000000000004000000820000000000000000200020800000082001000000c080000010001001000080000000000000200000100000000000000004000000021000010002000000802008000000808000000000020000000030010002000000400000200000600000000000000000008800000000001400000000100000000000000018000000100000000000020000000002200000000200201000002080000000010000010000000000000800000200200000000000000080000200002000000800000000000000008000001040000000000000000010000000000040000002400000000000b020000000000000000000000400000000000810202000000000000000000000000000000000000000000002000002400000000000c0100008000000020800140000000000020000100010000800000600000800400080000000000004000000400020000000000000000000000000000000000000000000000000040000000000000000002280000000800000080000400000100010000010000001000500200000004000010000080000000010801000000000000800200000000800004020000408000000100000020040000480004000000008000000200000000000100102000000000000000002008000000100000040000000100000800000800080000000000000000000104400000000001800400000000100000228000000000000010000000044000100880000800080080000020000000004000000000000000040000000081000000000000a000000800080400000200000000000000000000000000000000000100000100000000200000000000000080000000000000000000000000080000080000080000000000000010000000000008000000000000000000000400000200000100000000000000010000000600000040000000100000000000004000022000400400000000240000040000200000001000040020000000080200000400080000000000008000000000202000000000000000000000000004004000200100000000000000800000400000000000000000000000000000000004000000000000000400020041000000000020000000000000000002000000280002800000000000800000000000002000000000000000000800000000800400000000000120400000000200004000000000800002400200080280800200000000800000000000000000112001004000008010000000100000000800400000000004000000000000400000000000008000001012000020010000010004004a00000000000000000400000000020000000004000000000020000120000002000000800000000000000000000000000000000001000000040202000001000002001000080000000000008000008000000000000400100000800401000440480040000000000400000000000000000000000020000001000000000000000000000000400000010000000040000000000000000000010000000000000005000000000000000000020000000000040000010000000000000002000080600000000440000000000000000000000000200200000080002080200000000000000000000000080000000000000000001000000000000020000040000200080000000000100020004000200c00080010008000008008080000000001000800080000800100000100000000080800000000000400001001800000004020000000000080000000000000000002000000000000000100000008010040000000000040008000010008000000000000100000100002008000000800000002000000200400022000020002000000004200010002000000000100000000020028000000000810000000000008040000000000018010000000040000000000020000020010000000000000000000000000000400230000001000004004000000000010000080008000000080040000000000000000000000000000020000000002020020020000400000000000000000000008080020002000004004000000000001040000c0000000100008000000010040000040000200200002008010801a00400000114142000000000000c40200000000100000000001000008000000000000000000108000004000010000200000000010000802000008000000000000100000000002020000020000000000080220004000400000000001800000001008000000000000000000000004000000000000000000002000000000040000004000000000000000000000200000004080000002000000000001100000080000080000010000010000000000000000100400002000004000002010000000100001000000000000040000000000000000000020080004080400400000000000000010000800000000200000000000000080000000004080001800000090000000000000200400001000000040000400000040800020000008000000020000000000000008020000000080000000300000001000000000080004008084004000400024000000000000000200880001000000000400000000000000000000000004000000280000140000000000040404000010010080000000000000080030001000000000000000000000000000800000001000004000000000000000000020040008000000180000000008000000010200200008000002000000000000000880000080000000000000200000000000040000000000000000000000001000000400000008000000000000000000000000000010000000000000000000400000000000000000000004000000800208800000000004100000a0000000008031000000024000000800000006000000000000802400000000000200000001000800000000000000400000000008000000000004000004000020000000000000080000000000800000000001000000020000000800020000000000000000000000100100000000000000000000001000400000000000000000100002000200004440800000000000000000010000000000000000040800408000000000008020101040149000000200000000000000400000108000000000000000008000000000000000080000000000001002008400010000000000000204008200020000011008000000003000000048000000000000000000000000000000000400000005000300800080000010002000240024a00400000000100280100000000001000000000000000000110000000020001000000400010800000000040000000000000000080000010001000000002000400000000000001080000040000000000000000000000008000000000000000000000002080840020000000008002002000001000000800000000000100008000000000000000c00000000000000000000000000100010000000000000100001000000200000000000000800000001000100000000100000000000000000000800000000000000000200000000000008080004000000080080000200000000000000800010000000008000000400000000000004000100800044000000000800000000000000000000000001000004000000400000000080000002000c0000000004000000000000024000010000000420000000400001120088008030000000000000040800000010000000800000608004040000000000000000000000000040000008000081000000000100840000400000400080000020080000000100201000001000000108000000001000000000000000000000000000000004000000080200001000000000000000000000020000001000000000000000400800800000000000000008800000002000000088100000000000040000000000020400000000000000000000000000000002001840000000000000000000000000000040000000000000030000000000040100008000000000000000800000200000580010080000000000001008000200000440002000100101008002000001000000040000000002000040000010000012000000000000002000000000000000011004c00000002000008000000800800000000000480000000000040000000000004800000000000000000000000000000010020000000000011800000000028100000800000000000400400000022000000000000040400000001004201220000000000200004001000000008000100000000000000020020000000000000000a0000240000000800001a00000100000108000000008000001400000000000000480000180011000000080005000000000000000000000044000100008080010004008000808000000000000000180000000000012040000000080800000008004400000c00100001000000004010300000000800010004410012000000800000000000000000020000010000040000100008400000000800000000300000000000002010000000200000048090228200088000024000c0444000050010000100004010000a02d0000004180008200000100000000001000c0000000000008042481000811000000004002010000000800400000000000000000000200000000000000000000800000010a00000800000200040010000001001000040000088000004000000000000002000092200020000000900000000000000400000001000080004000000800401000020000000004000100200020800000000080000006000410000020000008000000020000000040000000000004108000000010000001000000020080000000040000080007800000400000000000200000008000000009000041000000000000200000000080000002008100000200000008c00000000000088000000000000010000000000000000200000000044000080000000010000000000002000000000000008000020802000000200000408000428000000002000000000001000000c000000400000004008140000000000000000004000000000000111002000800040400008020000000001000000000040000800200020000001804000000000000000020000000000000000004000000000001000100008000008000048000000004002000000000800000000000000004000000000000000000000000000100000804000820000000000000100000400000340010000000000000400000200200010400020101080040000000002080104000000800000000000080008008000000000000000002000800000200000040000000001001000000200020400001000000000040400000000000041080000004440a21000020200002000000004000420080800100000080000000000030000001002000080000020010010000010100000000000000000400000000000000000000810000000000002000200000000000100001000000000000000000000080080010100000000000000800000000000000000900000020082000022000010000010800000000040000020008000030000000004400000000000020000000000000000000000000002000000080000008000000000000000000000000000000000880004000040000040000a2000000000000010000000028000080004080000000800000400100000000200402000c000000018008000102000800000204000002000000019000008000002000001080024010010008400010000000004042000000000000800400000000000000000800001200200802000000000008000001000000100000000000000400000000401442002001004000004000000000000000000000000000000000000400000000000a00000000000022002008200080400800000801000400210000000000000808000400000100440000000100000080000000040000401000000000020020000800000000000050004400000000000000000000000002000002000200000200000000009000000000000020800000082004010010000240000000000000020000000010000000000100000000000000020000000002000200001000080000000000000020000040a00400000000010002000000040080020000000008000000004800000000000100000000000000000000000000000000000000000008020000850008020000000000800042000000004000008000000010001000080000000400010002002000000000002200010000022000820081000500000000200200000000000100000000000400204000800000000000100408100000100200004000000001000400000000000000000000000000000000010000010000000020000000040160000000020000c0000000000020000040000000000000c020000000000001a000006140000200020000040000804008011010040100000600220500400200000020080000000000002000800000000000001000200044202000108900004c0000410800018000008000000802000c00000000004000008000000000025000202000200000400000000000000000000000004000000000080400a10000000000002200000000001600800000000000100000000000218000001000000800000000000180008000000000000400000104001000000300000000000000000000000000000000040000000000010002000180080000000000040200000000000040800080800000020000000080000440000840100004001000000000000000100000000010000000220000000001080000000000c800000000000280400000000004000000001000000008000104000020004240000000000000048000000008000000000000000000080000000c000202002000000000c00000000000101000000000000000008000000200000000002000000000000000000000020000400004000400020010000000006000000800000000400000040020080100000030c1000000040000000000008000000810040020200000000080000000000000000000800000802000000000000200004000080002000000000400420000000000200000000000000000010000000000000000080000000000000000000000000200400008800088000000010008020060000000004000300820000000020000400100000008000000010000000000000000000000022000000000000000000000000000000040000000000000004000000000100100080000000000020000081020006000100400000000000020000000000000000020000000084008000100000000000000080000010000800000000240000000400008000000000000040000000080000000000000000000200022000000200080000020001040802000000000000000000000000000240200120000004004002000808100004000000000280000000040000060000020000005080000000000090000000000000000000000220000410040000080000000100018000800000000000000000101000808000001000004000020000000000040000400000000008000000000004001080020000012000000000002000200000000041000000000000008000420c000000000210000000000400000000000010000000006000200108400000000000000000000000000000000020120000004000000018004400000000000008000000000000000000000000000108200000000000040000000000200100000000000000000081400000004800002000000080100000000000000000000000088000000800010001400122000000000000400000000000000000400440000400000000102000010000020000200000000000000800001000000000000000000000400000000001000000001000000400000000004000000200000000000000000000000000040800000160020000000040000000000800001000000008000000000000000000000000020010120000000000000082000000000210004000000000000000000000000000000000402100000000100008000040000000000000000000000404002000000240010300000008801000000000100000000000100000000000000020080000000000004200000000008031128000040002000820000000000000000800000014000000000008000000000000000000000200000040000040000110000000000000000080000000000240100010000000000200ac0000280000000000042000200000020006020000000100080080002000000010000000020401000800000010001000000000040104000100808000800040000000000000000000000001000008100400400000000000000002000000000804000000000040120000004000000840080000102000100080000000002000000040000018000000080103040000001000008000010400000000200001000200000000200000000000000200100000000000000000000000000801000000000104000000000000460000808000040000000000000000000000001008000000000000100000400000000001000000000010080000044000000000020000000800000200000000000040000000000000000000000010000000080000000000000000040001000090000000000000048000000000000000000000400000000000040080010000001000002000000000004800021010000091000000000000000000800000800000004000003110410210400400080080000010000020000021000000000000110800051000008000000002000020002000000004000000000000000000000000000000100000000001000001000001008000004000040000000800040000000a010000006000420010000008000000000001000000000000000000000010000000010000008000004100000460001800004004000002000000820000000000100044000000000000004000208000000000000000000000000000000100000000000002000000000000000000000800000000000000800010200000020000000000000220000040802200000000080400010000000000000010000000000000000000000000000800000048000000000000000000000000009000080000000000000000200000000001000000010000000000000000000400000000000000004000080042018000100400200000000880400000100000000000000000002000000002000000000008000000040000000200001100000000000020000000000000000400000000018004000000000000000000000000000000000810002000000100200000000000001040040000008000400000000010000000000040000c00020001004200000000000048000002000000c0400000088000000000000000000000000000080000000000100800000050000404020000008090058020010104002001000000800000000000000088000000000040010000000000000200000800000001000400008002000000000001000002000000000004008401000000000000000000004000000200000000000000000000000000004080000204000100000000000000000000001000000000000000100000000000004008020000000100000000200000010000000880000000000000000000000020000000004030000000000000000000002000200000000000000000000000000000000000000000008000400000008000802000000000800000400004000020000000800000001280020400300800100000100010000000040000a40000000000000020840000000000002000010000000400000000000000000000002000000000200800000000060080000000000001000000001000010060001000000000400000008000000000004000000000000080000010020000000010040000000000000080008004000000000000000010000000200000100000000200000000004000000140000000000000000008000000000000000000000008000040400000100000000000000000080000000040010000000000000000000000010000000000000040040000240100000004000001000000800000000200000004800000000000000000004000800000004008000008020000000002080000081000100000000000020000000000000000010000400000000000000000000000800c000000010000002420000000000000080011080000000008020000202002080000a0d00000001040080000000000100000080000000000000104000000200800400000124100080c0000100000000000100000000000002000000002000000000000000002001001001000000004000000098100200000000000000000000000000000000000000000000000000000000020800000000000000800000100000000000020000008100000000820000200000200000000110040000000010010000000000000000000000048000810000000000000000000000200008018000000000000000000000004000000000040001000000088004100000001000000000100000000000000080000080a000000000080000000a02002001001000000008000000200001000001880000040080000000000020000000000200000800002040000000010000000000004000000000000000000100000000004002000000102012000000000002000004041420800000480000000100110200000000810040020200000080000000088000200000220000000000020000088000200000000004400000000040080000010210100000000000060000000000218002000000040080000000000200140080400000000000000000000402020080000000010000000000000000000001020110000000001000000000000100000000810000000000000000000000000000000000000000000000000000000000000080020000000000000001000000400200040800004a200000000002000000000000000000000801040000000100000000000000000000000000800000400000000080000000000000000002000800000000100400001000000000800000000000000400400000000000000200000600800040000000000008000000000000000000000000200802200000000000000000100002000004000020040080180048000000000010000000000000008000000020040000000001000000000000000002001000000000400000080000000000000200000000800400001000000000004010000000422000000000000000000000000020004000000000000000110000000000000006008000000000000081020000000000040000020000000000000001000200200020001000040000408000111000000041000000000000020000000002000000000010000000000042000002008002000200001000000000000000000010000000000000002004000000000000000800080000000400000010000800000000000000200020020000001000004000000000020000000000000000000008020000000000002000000000000000001000000000000000000000010000000000000004000000000000010000080400000000400000000200000000010000000000000000000000000000000000000020000004002000000000000200800000408000000000040020000000100000000000000000041000000000000001000000080000000002000000000000100c000002000000000080000000400000000000000020000000000000001a00100000000000000000000000002004400000000000000010080110000000800000130400000000100000000000012018400000000000000000004000000000200080800000000401000000000100000800000200000000020000000000800000000040a00800000000000802000000020120400000104080200000000000000810040000000000000020000000800401002080010010000000a0000000000044001000000000000020000000000020000000000004000600000000001000000000000010050000000000008040000000014808000000000004000008280004000020000000000600000000000000000200000000010000000000000020000000000000000001000000000002000000000008800000001000020104002000004000000080040000400000000000400000008100000010000000000000000002004004400000000002100004100000024000000000000400000000000000000000000004000080086000000000400000000000110000004000010800004000000000000080040000000000000010040000000000000000000000104000420000000000800000000000000000000000000002022000000000000001000000000080000000020018000000080011000000000000008000000000200001000000000400000000010100000400000000000009082010100000000000000000000000000000000000200100280000000008004000010020000000000000000000000000420000080100000000000004400000000040084000000000000002000000000200000200000000002000000000002208000040000001084100000010000000000800000000400400401000001000040000080000000002000000000000000000000100000008008010002000000002000000000000040000000008000000004000000004000000000020030000000000002008002000040400000000100008000008020800000000000000400800000000000000000240000000000001040000000000100000000000220008000400000000000000000100000000000000000014010000000000021004080010000202001000000000000000000000000000100080000000000000000010000000002a0000000040000000000000080000100020000000000000000000000000400800080000000000000011000000002200000000000100000000000000000000000000001000000080000002000008000000000100000000002000000000420000000000000000000000000001000000000000100000000000000000000000001000080400060000000200000080080000001000400840000020000000000010000000000008000000080060000000000000010000008000400010000000020000200000000000000000002000000000800000201000000000042000000000000800000000000110000008000000001000000200000030080000000002080000000000010000802000000000000000001000040011000000000000000800000140000000000000420000440000000000802040000004000000004000000000000000000000000000000004000000080000000000000000040020200000000000008000000000000000000000000800000000000000000008008000000100000000000020001000000000000024000a00200000000000000010000000000004000480080000180040000400004004002000010040020000000000000001000000000000000000001000080000000000000000002000000000000000002000100000000000200000000000001008000000000000080000000000002080010200080400002002000000080004000000000000000000000008000400800400000004000000040000000000000000200000040040000000000000020000000000000000000000220000000000000000000000000000000000000000008008000000000000000000008080000020041000004040004000000400800000001000000000000001000000000000000000200000040002000000000000000000001000004000008000010000000000000000000000000000000000100200000080100002000010000001000000000200000000000000000000000000000000000800200040040100000000040000000000000000000000001000000000000100000080000801c00000000000180000010000000001000004004000000000000000000800000000000010040000001000000000000000080000000040802000002400000000000a00001080000000000000000002000080080000000000000000200000100000400100000400200000000080010000404000000000000000140000000000000000020000200000000000000804001000801000000000008000404044000000000000100000000401000000000004000010000000c0100000100001000000000000000008000000008040000000a000000400000000000041800008000000200000048000000000000000000100400000200000000000080000000008800000020800000000000008400000006000000000420000000080002000000000000080002000400800001000000000010000004000000200800000082000080000400000020000000020204000000000020000080000000004080000010000000000000000000000000000000000000002000000000440000000000200100000208040020400040002000000000000000100000000000000001000000000040000004040000000020000000000008004000810000400808000000000002000200000200600000000010000000000010000000004000000800000010040000000002000000000000800000000000000400000000000000000801000000200000000000000082000000000000000010040000000080080400000000000400800000800000000000000000000040000000000000000000000000000000200000010000000000000004000000000000000000000000000004000200010000000004000408400000000100000000800100000000200000000008a0000010400000000000000000800000000000000000002008000800000080040000000100000400000000000000000003000000000200200000011000000000000000000008040400400000004000000000000000000000000000020200000400001000000200102200000000800000000000100000020000000002000000044100100000000080001000000008000006000000000000000000000000000000020002002000000080000000000001000000000000401000e00000001000000000000000000000000000000000000000210000000000000000000000008000000000000000000000000002000200400000400000000000400000000004000008000000000000000080100100000020008000000040000000200000000000000000000004000000000000c0002000000000000000000000000100200000000800050000000000000004000000000100010040008000000000000000000200000001000000000000000000000000000000000000040000000800002000000000000000000040000000080000000000a01000000000000009000000005004000000000000004000000000002000100000000000100000001040000000000000008801000000000000040000000800000020000000004000010020000000000020000000000002000800000000004000000000000800002400000080000000600800000800000100200000001000000000000000000002400020000200200008000800800000000000100044040000200000200010040000000000000000400000000000000000008100000000000000200800000000000000000000000004000000004004000002000000000004001000204220818000000000000000000240000000000000000201000200000001000800020000004000000002000000000000001000100000000000010400000000000080000200000000000000000008000001080000000008200000040000000000000008400000000000080000000000400000000000000200000000004000000000012008011000000000001001000000400000000000000000000000000002040000000000010000000000000000000000000010800000000000020000000000000000008000000000000000001040000000200000010000000000000800040000008000010000000002000004000000008000000010008040004000000000000000000000000200000000000020000000000000000000000000000020000000000000000000000000000080840000000100008010000000000004000000000000000000000000000000880000000000400000000000000420400000010000400000000000000000000000000000008010000000000000000000000040100000840000000000000000000400800000080001000000000000000000403000000000000000200400080000000000000000000000000200c040000000400000000000000200000400004000000200000000000000000010000000000000020000000006002000000000000000000040201400040000000000000200004800000000000000040000000000000000000080000800000100000001000000000040000400000000000040000000000000100001000000000000000000000000000002000600000000000020011000000010210000004201000000000000000000000000800011000200010000000040000000000000004004000004000000002000006000000000000000000000020400002200000000000000000000000000200200000000000800000000000000000020000000200000000000000080000000010004000010000000000400000008000000000000000000000000004000000000800000100102000000002020000000000000100000140000000000000000000000000000000000000000000010000000000100010000000000000000010000000000000000000000000002000000802000000200000000000000000000000000044000000000000800000000001010000000002200000000020000000000000000000000000000000800040000200000200001000001000000000001000000022000000000000080000040a00000080004010040200800000000000008000000020000080000010002008000040002000100004002008200c000000000400800000000080004000020080204000000000040810000000010000000000000000200200000000000000000000004000000400000000200000044000000208040002008000200008080080000004000000000000040020210000000000480000000440010010000000000000000000000810000100000000000000000000000080040000028080000000000000000000000020000008010000000000004000000488000000000000000000000110000800000000000000040000000010000400000042000000000888080000000000000404002000080000000000080000008000010000011440000020000000000000001200000010004008000000c01800000000002008000000000100200007000000100008000000400000000000000000000000000040000040000000000000000000020002000000020000000010040000000000000004010400000000000020000400000000080000001000000008000000001500800020000000000000020001000000000000000000000100040000000000008080000200000000020000000000000000000000000000400000000000200000201800000000008000000000051980000000000200100800000000000000000000000000002110000000000000000004800000000010000000000000000000000000084000000000080a000000200800400002800000000000802200100000000000100000000000010000800101000000000000000000000002000000014200200000000020000004000040000000001000020000102000000008c1000008000000000000020000000800488020100000000100480000080000400000092000084000000000000002000000000000000080000000000000400800000000080000000000000000002000000000000000000000000000000000008000000000000800000000000000008020820022000000002002000000400000000440100020008400000010080000001000000000000080000008000000100000000000000000000004000000000000010008000000200200000400000000400000100000000000020000000000000000000000000012400000000000000000000000000090001000000020800400002000000000840000000000000000000000000200400000400000000000002000000000401400000000000001080200000000004000000000000000000400000008000100002000000000000800000000080000000300000000008000000001000000000000000000000000008000004020008800800000000100100000000000488010100000000000000200800000000000040000000001201000600000000000020000000000002000000080020000000001000000800100000000003020000020080400200000000000100000000000000000000000000004400000000000000004400010080000000000000000000000000002000000000000900000000000000000000000200000000000000000804010000000000001000000000022000000000040010000080000000000010000000000000002000001000000000010000101000000200000000000000001000000000000000020000021000004100040180000900040040000100000000000000800000000000000000100000000000082008000000000000020802000020000000000000000000000802000000000000000000000000000000000000000000000000400000000000000000000001080220000000000014000000000000000004000000000000000400000004000000010000800000000040100000000001000000000002000080000000000021000000000000000004008000000000000440000200020000000000000004000008080000000000180088000000400000400002080040004000008040000020000008000000044100200000000110000080040022210298000000000000400021000800400000020000008004000001000000000800000000000100010400000000000040802880000108000800000800000002000010000000400000000000000000000800000020800000002400008800800000001000020440000101000000000000001000000204100000000000000000000000000000080000000000000000000000100080000000000480600000000000040010000000000000000000000420000000000000000000000400000000000400400000100400008000000082002000000010000000000080000800002000008000000000000000008800000040000002000004000008000000000408000808008000001210000000200000000000000000000800040004000000000000000000000000000000080000000100000800000000000040010000000080000000000000000000200000080400000000008200000011000040100000200000080000000000000000000004000000040800008020004000000420010000004004000000000400000000000000002000000000000001400000000200000000200042020001000000000000000440012020000000010200000020200002000000000000000000002000020000000000000c0000000000100000000000000000800000400000002000200001000000100004000000000400000000100020002200000000008000880004800100100000000000010000000000000000000000000800010000010c00004000000001100000000000200000000102000000000010000000000002000004000000000000000800402000000000800000000000000010000000000000000000000000010200000010000006801000000000100200000000410000000000000000000000a0000000000000000004001000010100100000000000000000010000000000500000000800000001000020000000000400040080000800004000400000480000000000002100000000000000000000000000000000000400400020041000000000000000040820000000000020000000000000000000004008000000000000820000000000000008000000000000000000000100000140000000000000080000000000081000800000000000000200000000000000000000000000020040180000000000009000000000000001000002000000000020000000008080001000000000200000200002040000000000040000400000000000440100800000800000002100001008004400c00080980002080200010040000400000000000000000000400000024000040000000000008402800102000000000000000000010000000010800800000000040008000000008000000000000000000000000000000000100800000000000000020000008000400000000002000000500010004002000000000000000000800000000410000000000800200040000000000040000000000000000000000040080000000000810000004001200008000000000000820000000080000100000000040004000000000080002000000000000020000000000040000000000000140000008000000000000024000000080400001800000000000002008004800010c000000000000120000000208020080000004200010000000200000000000400210000100000000000800000000002000000008000018000000020001000800000100000000000020000000020800000200000040000220000000000000000000800000000000000040000000000060000000000000000000000000000008000000001000000010000100000000000000000000100000000000000000010000000002000100000020000000000120000100000000000000000000000290090004000000000000000000000000080200000000000000000000000010800000000002000000000000000001408000000000000000000000000000800000000000010410000000000000000000002800000200100000000000100000000400800000040000000000000000800000000000200000000090000000000000002800008000000400000000400004000000000000041000000000000100100004001020000020001000100008000000030000040000010000020000008000000000500000000000000000000000000004000000000000002000000000020000800400000000000040000000000400000800000000002000000011000000000000080000004100000000000000000000000002808080000000000000000000000000000000000000000000000011001802000000c00204000000030000800000000000000000200000000000000090000000000000001000400000100000201000000100040000008002c0000000800008000000000000000800301000000020200040000000000000000000000000000040000000000000000000000008000000001000000804120028004040101000000000400000048000440000c00000000000000000000000000000000040000000040000004000800000008000000010000000000008400001000000000000001b0000040000000800000000201000000000400000000000401000000000000200080000100000000820000000001000000000000000000000000000008008000000020002804000000000000100000000400000000000000002000088000208800000000000000084000000000000000000408000012000000000008000080200000000000000020000010220010001480000000008000080000200000000000000002000400010000000000020000000000060000001000000000100000001400000000000004000000000100a0002200000600802008000400001001100400020101500080002000002000000000000000000000001000008000000402002000814000000000200020800000040010000040000000000000080000008082040000000000002000000000000a000000000400050000000000008000000000000000000101000008000000000400002000000000000010008800000000000800000800000000000016000100000000400040010000000080002000800000000000002000000000000000020000000000000000100000000000008000004000000000000000000000000000000000000200000001000800000000000000000040000000080010000208040000001020000400400000010000003000001040000200012000000000000004000000000000010000000000000000000014080000000000000004c000000020000000000000000000000004004000000000001020010000000800000000000000000000000000004000000000000221000008000002010000000000400008000400000000000000000002000000000400040080000000000000000008000800000000000100000000000000000000201002000000000200000000000000042000004000000000040000400000000000000000000800004902000000040000000000000000001200000000000001800000200000102400010008080800020000000000000000000000000000100000000000000000000000800000000000200000800020080000000000000008100000200000000400000000020003000000000000200010000200080000004080001000800000602000000000060000000040000000000801000000000000000000000b000020000000208000100001841800001000000000000020000000002004080000000000000000000001100400000000400000000004000000000000000000000000000003000000000000000000000100000080800000000000000000000100000000050000000008002040400000020000040000000000000008000000800000040800000000002000020000000400000000000000001000000020000000000081000000000000a000200002000000000010200000404800302000000110000000000000400000000020400000000000000004800005000020004008084000000200000800020211804c00000000100000000001080000010000000000000000000000880001000080000000000000008800000000100002000000100000441001008000000000009000000000000000000002000400000880000000000080200000000081040001000084000000000100000000000100040020000000000000000100000800022020000408080000000000000200000000000040200010000880000020040000000008000100000000000004000000001000000800001080000000000008000000002000000001400000000000000000000000000000000000500000000000000000000000008000400000000001000000000002020000000000000002000000000000000000000000040000000004002000800004000000000000408002810000000100000400000002000000040008000010000000001002000000420000000080002000000001000028800002c000000000000002001000000000200000100000000000000000000400800000002200020000000000000000000100000000200000000000020000006200000000000000040000000000001008000000004000200008000000000000000001000000001000400000000000001000000200421000050000808000000000010000010000100a4000000000440000800800002000000000002000000100000008000000880040002000000000000000c000010000000000800000000000000000400000040000001000000000800200000080000010000002010200080000900000000000800000000000000000000008000000000890000002000000c000000000020001000020000000000100000300000000000000001000000000000000082002010008040000000000000000000080000000000000000000001001001000000008008050000001001004080004000000000000000000000000000000000000000000100040000088000800200000100002000000401000004100000000000000000000000102002002010000000008000000000002801000000000020000000800000000000000000100800004000000008004000000000000000000000000800400000000000000000008204a000200000404000000001400000000000000108000000000004100000000000000480000000000000000000000000200000000000000000000020000000080040008000500000400800800000000040004000800000000040001000200300000200004000100002000000100100400000040000000000800000002000002000000000000400100080000000000008a0001200100404100000048000000004000000000002000480000000000080000800000008000008000000080000000001000000040020000002080002000010000000000000000000000200000000000000a0000c00000000000a10008000000000000000000000000021001000000000000808000040000000002820003000000080000000000004000010000000000000000000008000000000080405000000000000002000000400000000000000000402001800104000800000000880200080000004000000004000009000004000002000000000000000010001050001000800000100000000000020040000000000800000000000000000000400080004000000000000000000000000008000000000000000000800a0000010018000000040008000000000000000040000020000000000040000000000080100000000200020000020000000080001000000000000021004000008010008800800000800800010000000000000010022000000000000200000000000100020000000000000012000000020001000108000000018020000000000000000000200c00001200000000200024000000000000800080110000200010000000000004004004000000004000000000000000000000400028002000080000000008012044004080004008000000000005000003404000000000001200480000800000000000000000040401802400001000800008000240000001000000004000000000000000004000000040000000000000080000000000080000000000000000000000080000000000000009000040024000200000000000080000000004020200000000000000000000000000000004400000000001000000000001000800004000002020000000000400000002000000000000000000000080800000001000000000001008004000000000400408000000000200000000020000000000804010000002400000000100000000000000000000000000100200000000c80200014000000000001001000002000001000000000080000008000200200000000002a400040000001800000000040000000002000000400004000001000003000000008010004000000000004800000010000010000020000000000000000200000000800000000000000000000000000000000040000000000000000800100000000000000000000000000800002004000100000008000004000000000000020000000042000000000002002000000000000000000000000000000000000080080000400000000000001000000000000000010000000000000008000000000000000200000000000000200800000000000100000010000000000100000800100000080000100440010000200480000000000001820000400000008000000000000000000800000000000040000000080200000000000001001000000040000020000000100000000200000000000000200000001000040020000000000000000040000000000080000000002200000008000000000000020000000040a2000000080000048000000000001400800000000000000000000000000000004000040000010000000000000000000000200010008020000002000004000000100120000000100400020000001000000000000800010000020000000000000000000c0108000000000000000000002000000000400080000000000000000000200002004000100000000060400000000000004000000000000000000000000200008000000000001002004080000c0000000000100000000000000000000000000000000001000000000000000000000000100000400000004010000000010000000808000002000210008000210000000000000000100000000000002000000001000008004011001000000008000010040800000800000004001000000000081008000042010000008004030000000000004000104900000000400000000000002000004200000000000000080000018200080400000000080000002000000002000000001100208020100900001040000000000000108000000010020000000022000000000040000000000080000000000000000000000010100800000080021000000000000000000000800020000000080000000000800000000000020000200020000000c02000802080040440220000008000400009000820000140000000000000000000000000000000800002000000000008000000000000000008000030000000000000000000000000000010010800008008008300000020000000000050000000000040004000000002100000180000000010050001a0008000001800000000010000000000000000000020000020010000000801000000002100000100004000480000020002000000012000002800800040280010000408000000800000000000880400000000000000008000040801000400000804000000008000010200210000001000000801000000002100000000002000002000220200000400000002000000000000000000000000018000000008400000000000800000008000000000000100020000200000a200000009020800000000000000000000000800000020000810000020000008000200000000000100019000800000000000000000000010200002000000000000004000000000000000000000000000000000000000000000000400000008800000000000080080008000000000000004000000004100400100000000020102000000a00000000800000000080004000008002000000001000040000000000000800000000000000080001000040000040000000084000200820080000800000000000800011000000000002000000000000000000000080082000088000000004800000002000000000000000000000000010009200000010801000000000000000000090000000000000000000100008800008000040002000001000000c0004008000010000000028000200000000000000000000880000040000002020080400100000000000300000004008010000004081000100000001200000040000244000000000000801000000000001002008000000000000000000000020000000000000080000008100010040401001000000000040000000000000000040008002000200001400002220002000200000000080602800000000000100008008000004810000000000000200028000001000000000200200000000000000000000100000008010000000020000000000000000088002000000000000008000000020000000000000000200020000004010120000084030000100000000008000000000000000000000004200200000080400000000000000020000000000000000000000000002000000000000208000000000001000000208000000000000000010008000010000000000000100000800000000002001000401001010200000048000080020000003200004000000000180002020000000c0000000800040220000020800040102010040000004400000800000018008800000002000000040000000100020200000002000000000000000004000200e00000000201000000400000000000000000000c0088000004000000000001000000000000020000000008001011000080040001802400200110000008000020000009010000000000008800000000000002000021000000400000000000000020000000004000004800000000000000000000000004000300000080010810000008000000000002084000000000000008004001000100000000020000000020000000008400001200004000040000010000000200000000000000000000084000000000002000000200000004000000080000000000008000000024001000000002041000000000001000001000001000004000000000000000100000008000000000000000020000000480800020000000002000000000000c00000000000000000004010000000008000000800000000000000000000040000080000000000000000000000000000100001008000004000040004000000000000000004800000000000000000000000000000010002000080000001010400000840000000004400020000800000000020000000000000000000002200800004000000000000001040000000010000000100000000002104000008000001280000000000000000000000000002000000000000c0004024000000000000a00000000000000000000000000200000000802000001800200000000102040040000000000000000000000000000482000000000001400401000000200000000001000000000044000100000000000000080200000000000040800000000008100000000000422080000001000000000000200000000000000000004002000020000010000001000402800800000040040000c0000000204040080000000000002020000000000400000000000000a000000000000000000000000004000400000000000001000000000200000000000002040000000000008000400000040004000400000000000008000000080040000000000000040000800008022400000000000080000008008000000040008000000800000000000000000040000000000008004000000008000010000000004002000001000000000080004100410120000000001000000000404040401000020400000080008000200000000000000500000804090040000000001000000000000000000010000000000008008300400020002000001000000000000202000000002000001000000800000002000000000000000000800000001c00040000000204c0000004000098202000044584040100000000000030000400000000080420000000010c000000000000000000000000400000000201000000880040000480004000020000000000400402000001c0000001000030800000008000000004000080100000000800000000000000000000000000000002004000000002000000000004000000000008000800008000000020000000000000010008000000000000000000020400200000000000000410000000000000000200008000411000000040000000008000000004001001080000000000000020000001000400001200000000000020100080100000000000000000040000000000000000800000000000040002000001000020000004000000000000008000008000000000000000000000100000000008000000102000a00000000000000000000000000000000400000000810400004000040000000100840000000042000200000000010000800000200008000002000840000000001100001000040000000000000002010000480200000000000000020010000100080000000400000040004020000001100000a000002004000000802000000040000000000000002000001000040000800800200000100000000004000000000200000201000080008000004440040000000801000008000000200200000000000000010208000a000040000000000000000000000210000000000002010004100208000000000000000000000000000000000040000009080008000000044005020000000010004004000002000a000000000000000000000000004040000002000000000200000000000020080000000000000000800000000104000080000000000040010000000000000001480000000000000002000200100000010000000008000000010888020000020000004401000000100012000010008000000000000088001000010000020040080000044000000000900004000000000000000000000000000001000000041000200000080000060000000000085010000002000a1000000040000000000040000000201000001010000044000000000008800000000000000000000208000000001000800000020000100020020090000000000810000000400000000000000400000000004080000200000000200001000000000000000000020000000900000100000000000001000000010000000000830000c0010000004040000000000000200000000002000040008002400000000000000000000002000000810000000400000000100000000000000080040000000000000000000000000400040004400010000800008000000000000000801000000000000000100020000000001000000000000810000000000800000002000082000000021000000000800020400100022000000000000400001000000000000080080000000000000000040000000000000180000080000000000000006000000000000000040000000000000000800000000000000400000000000000021400c00000000008000000000000000000000000400020000020080000000000000000000000000000000000000c000001000400000020000002204000000004000000040000000480000900000001001000200000000201000008000001004000200000000400800200000000000000000000000000020008000006000000000000080000880040000000000000040000000000000000800000000000010000000000000400000010000000000000000002000008210000000000421000000000000200000000000200000000000000000001100000000100000000000008000000000400020100000000200000080000008800000000080000000000000000000000200080000100000000000100400000200000080000410000400000800000000000000010000000000000008000000000000000000000100008020000000001000800000004000008020000000020000000000000080000100024002000280000000000000400000040000004010000281000000002000000000000000000000100080000000000000000000000000002000008000000020004000000040000000000001000000000800000100000000020060002000002000100000000010000000200000000000040000000000140000000100000004000010000000000000400000000040000001010080000800000000040000800000000000000008000820000004002020000400020000000100000000000000000804005000004000000010000028000002080040000000000010400004800000000002000000000000002300000000000020000000080100081000000400002000040040000010008000000000004002c000200000000000000300000000800000000000002000000020080000000000400000000000000800800000000000000000014080000000040002300200400008001020000120000000008000000008002000000000020800000000006020000000000000000080001820000000020000000000000000000000012000000000800040100008002008100010000000000000000040000008400000000000000000000000040000000200010008000000000010000000000040000000000000100041000000000000006000000100000018000000400002000000000004000000040904010000000000000000004000000000800012002800000012040000600400008000001000800000000200000000000000200100000000200400400000000000000000000000000000000000000000120000000050800010000100080010008800000410000000000010001000000000080008000000000000000008000001000000000001020100800000020100000000000004000000100200000000400002000080000000000600026000200000000000000000000050002010000000000140000000000000810800004000000000000400000000088000080000020020000000000884000000000010040000200004008000000800800000200904000000008040402000002000008000000004000000000000000200080000000000100000000000000000200000000000005000000000002000800000002004000000000000000800802000010000000000004000c00002000000000000000000004000800004000000002000000a000102000002000000040000000000000028000080000000000000000000800001000000000000000004020008000002000080008000000000080000000000000000000040002000000010001008000002000001200001000400000000000000000000004000008000900000000020002008000004000601010000000000000000000400000100000010010000000000000011000000010000000000000000008000000000000008000000000000010080000000000000800000000000000000000000200002040000004000000000000000400000000000000000000000c0000000000001000000000000048100008040010000000000080100020000000000c00084000000000810000010000004000000000000000000100000080004080000008000000000000000000040000000000000009000101000000000000a000000000000000000080000100048004010000002000000100000000000000000000000000000200000004000040000000000100000000020000004004000000002000000040000000400000000004000010000004000004000000020000000201000000000000000040000000000020000000008004000001048000000000000810000000000040000000002000080001000000000080000000600001000000000180008000001480000000006001000000100000000000000020000400000000000400000410000000000000000080000000000008000000000200000c000000000000000002000000000800000000000000000008000000440000000008400200000000100040080000040091000000000040000000000000080000000000000000000000001000000900000001000002000000000000400808800000000000004008800000000000000000000000000000400200040004000000008000000800010002000080000000000020000080000000000000000000002000080000000000000000000000000001000000000240000000040000800000100008004000000100000000002000000810000000000010000000008100000020000100080000000000801000000800000000020000000010000000002002000000020800000000200004000000000000000000000000400000000000000000010004000000800000000000000008040000000280000000000000800000000004100000000000001000000200000000040000800000000000000000020000020000200400000200208000000020000008008000100000000000000010000000000000010024000004000000110000000000002007020100000000040000000000000000040000004000000002002000001000000000c000040000000000408000008000010000000000000000400000000000000000000000003000000000000900000000000000000802000000210000020002000100000000000440000100000108200000000000080000000000000000000000002000000080000100080000040090000204001000010042000000000000000008040000200001100001000800080080020000000000800000200000028000000002040000000000240000000010002000000000100000008000000000000104004000000020000000000080000000000000000020000000800000000000010000000100004002000040800014004000020000002200010000020000000000000000040400000400000002002000000000000020000200000000000000000000000100000008000000200800000100000800040000000000040000400000000000008000000400020000010000000000000000080000001000000000000000000000000000000000000004000000000000000200000000000000002044000000000002020000800004000000804400000000000000000000000000000202080000000002004002000020000001000840000000000000200000080000000092000000000000000000000001200000000800000000008000000001000000040000080040000020000000010001000000000001200000000000000000000080000000000000000010000000000202000100000000000000400200000000880000410000000201000000000000000001140000004000000020040001000800000206100000000000401000200004004a002000000000000000804044000000000004000000000480000000000040000000000804000002000000000000008040080020841000000000000000000800000000000000000000000800040000000400000080000000000000000000000000808000001000000000000000000000000044000000000000000000800080000000000004000000000000004000401000000010021010000200004008000000000001000042000000000000000000000200508002000080000420000000000024000000000000000000000000001000000008000000000000000000000000000000024002200000000800000000000000000004140000000802400003000400200000000200001400000000002040020000000001000080800000000010000000000000000008080000000000000002040000040000000008801100000000100020004000000440040210000400000002000000000010000004000280000800000000000000000000000000000a0000000400110000000000000000000000000000008010001000000000000000800008000000015000004000000000080400100001008000000000000800000000208000000000000000000010001000000000000a0000000000000001000000000000000000020000008040000080000000200020801000020000000000000002080008000000000000000000004400000200000000480000000000000400000000000000000000000000804000000000000000000000004000000000000000000400000000042000000200240000000080000000000000001000040000000000100840000000800000000000001004000000000000000000000000040104100000000100002000000000000000010800800000000010800400004000000000804002000000000000000000002080000000000000000400080000001000000000000000011000000000000008030000000001000000000000000000002001000000210001000084000000000000800000400000c02800200010000000000000800800080040000002000000000010600020001100000001000000400000000006080000000000000000000000000000000000000004001810401000000200000800000000000000000020000000000400c022000002800002000000088200000000001000020000000000001000040000000000000008000000000801200080000000a000008000800000000000000088000000008010001401000000000100200000000004000001000000000000000440000008000000000800080000000000008081000000100010000000000000000000000100000000000000080000200200001000100000000000000005000000000000120000200000000000000000008020000000000000201000000000040001000000000000040000000000000000800010000441000000100040002000000000000000000200000000000000001000100110100040000000000000002000000000800000000000000000060080000000000000400000000000000000000000000000000000080000000000804000000000000800000000000000000022000000004000000002000000000000000010008000080000000100080000000200000000000000000008000000012000000000050000000000200000000000004000000000100000000800000044000008004004100000020000000004004000000000000000c000000000000028800000000000040080000000028200000000000804000000200000010020800000002002080040000000802000041200008000000400000000206000000000000000060000000808080090000000000010000000000000800000040000100040000000400010000060000800004000000000008000000000000002000000000010004800000008000000000010000004000008000004010000000100102000000000000100000000000000004000500000004000040040280000000000012200000000000240480000000000000004000080000004000200000400000000000810000000000000001800000000000000000000000000002001000000000012000000800000000000000000200000000000000000000000000410000084000001101004000600000000000000002008000040001000040000000000000080000000000400008004000000000000000000000004100000004000240008000000000100000004000030000010000000100020000000000000000000000000000000000000088200000200000001000000000080202000010000800000010000000000000000000000000000000080000900400000000000000008000100000000820404800000004000000000000000002000000008000000000402000000000000010004000800000000000000000000000000000000000000000000080200000400022040800000000100008000000000000000004100010000400100004000000000000040000000000000100000000000000000000040000000000040000000020020000000004004000004000800200000040000010030000000080000000000000800000000000000100000008002202000000000000000000000000000000000000002000000000210000000000000000800000000000000000082040000000000000000000000100000000000400000000010060010001000000000000800800000028001114400040000004000000010000000000000000000000000000005000100000000002020000200080008000280000200000002000008000000100000000000008000200040401010c000000003000004800080000080000000080001004002280010000000000000000000000000000000000001000000000006001040000040000004000000000400800080000000000000000000000000060000000008000100100000000000100000400400000000000000000280020004000100000000000003200008000000048100008000000002400000000000000400000000000008000000000000000000008000000000200010040000000001000800000100010000000100008000040041000000000000000200400000000000000000000000000a4002002000080000000008081000000001000000000000040000202001000080000082001200100000000000000000010000000800002000000000000020020040100000000000000400000180002280000000100020000100000010802000004000040100080002008002000000000000081000000020010000000021040000000000400000020080000001000000000000040400000002000000040020000200400000000000800004000000112000000000000000000000000000014480002080000140000000000840000000001200000100400000000400000008000020003040800001000008000080000000000000000000280000004000800800000811080100000022008000000004000010000000040000060000000000000000000000000000000000000000000029000020000000000000000200000000000000000000000000000000000000000020000000418010000000000000000000000000000000080000001000080000000000002000000000000000000000000001000202000000200000208000000800000200000000000000000000000000000000000002080000000002100000000000000000000000000000100010020000004002000200000000000800000000002000020000000000000800041004000000000000000000100080000000000010000000004204642102000004049000000004000200000000400000000000c000041000100000010004000000080840800800004000002000008000000000000000000800000800002000000000000001800000000004000010000000010000800000002000000004000000008800000000000000000000000000004000000010000000409000000000000000000000000020000000001000000400000000000040808000000000002000200000400400000000000000000000008000000000000100000000040000000000004000000001400000000040000000000000000000008000000020200000802000000040000000008002000000000000000100008000800000000000000000000008000000001000000060000010010008000000000000000000000000010400100000000000000000001000004002001000000004000800000000000000000000000800000800084000100100000000010000000000100000000048800000800000400001004000001000000000000200000000000000300000040000000000000008000000000000000000001000040010000080000000000010200600080000040000240000208000100000000000100100800000000040000040000020040000021000000000040000000000200000000000800000000000010000000000400000000000400200000800080000000a0000000000000000000000000000000010000000200000400000401000000000800000004008800000000009000000000000008001000000020000000000000000000010000000000000000000000000102000000001000000000400000044000000000000000000000000000000000000008000000000200000000000000000001000000008000000001008080000000040020000000080000080004000000000004000000000c00000000800002000030000000400400000000000000000000000010000002000000010080000000000000000000000000000000000480000000000000000000000020040002000000000000000000080010010100410000000000000000000020000000800000080000000000000000000000000080000000000000000000000000000000001000000000000000000000000000000000000000800000020000000000010000000000008000000000000000010020040000000000801000080000000000100000000008020000000000080000000400804041000040048000000000000000000000040020000010000000000010000004000000000000000000000004040008000000000000001000000000200200000000000002000080000020000000000020000000000000004000000000000000104000000100000010000010004000000000088000000008000000008000000000000400000040000000000804000820000000001800000000000c100000a0000100000002000000008000000100000000040000008000080000001000000400000000000000200000082000000000000002004002000000000000000022000000020000000800000010400000001000008008000000000000000000040008000000000000004000000004000000008c1000000000000040000000000000000000300000002000000080004004000114000000000200000000200000000000000000100800000040200080000000000008000000100000000000000000000000401001040004001002100000002200000000000000000000000000100a0000008000000000000000010000000000000000000000006100000020080000000000000000000000040000000000e4000200000200000000001000804004100000100000000020200008000300020801000000000000000000100000000000010000000000000000001002000000000000000000680000002000000000000400200000000000002000000004210000000000802004000000000000001000000020000000040000100000000000100010004000000000000000000000000000000020010800000000080000000400010008000004000800000000000000002000000000000080000001000000000000000000000000000000000000000008000000050000000040040000000400000040000000004000000000020400000080000800000000000a0000000000000000000000040000000000000080000010000010212800000000000800000000041000000000080000000000001a00080000000000000000002000100000000000000000004800000000000000000000000002000004000000400000100000000000000000000440000000000010000000000000a0840000000004a0000000008000120000300000040000000000004000008000001200001040000000004000000040001000001040020000400010080008004000048000000000000000000000000000000000000444000000000004000020000200000000010400000000000000000000001000000100000002000000080000000000000000400800000040000000008000010000000000000004000600000000000040020010000018000000001800000000000100200000000000001002404001000000000000000000000000000004000000004000000000200000000840000000080002000000000080400010880000040020000000400000000000000000000000000000100210102000200000000000150000000000000000000000000000000d0800000040a0200000010000000000000000000110000000400000003000020000010008010000000001000200000000200004000000000010000080000000000000000100000210028000800000020000000000000000000000000000000000040008004000000400000001000011020020000000200040080000400000080100000000000000100004000000000000000000000008000000820000000000000101000000000100000004000420008000000200001000400000000000000000002000000000001180000040000800000000000000000000000800000000000020400400008000000000000000000100800000000000020000000000000000000400000000000000000001000020000000000000000200008084000000000000000000001000000002000000002040000880000001042000000004020100000000000220040000000000022000020000000080000000000018000000000101000000000000000408000080000010040000000000000100200004001000000009000010000000000000000080000000000000000000002000000000000800000000040002201000000000400000004000802000000000400000008040820001000000000802200000000000000010000080000800800400000000000400000000000000000022000000002400000004000000000000094200008000000000400000001000000000000004000000002004800000200020a200000010000000000200008000000802100000040400000000000000000000040000000000000000000008040000000000088000000050010040000000000000000100000000020002402000000000000021020200000000000004000000000000800000100000000024000000011008100000000000400000000820000000000000000010102000000000100088000020000481060000000000100000400800081000000000000000000000000000000001000000000040000000000008000000000000001008004000000000000008020000080001000000000000000400000080000000004000008000026000300000002010000088020002800000000006000000010002100000088000000000040000002000000040400000000080004000000008000000000000000802080000040000000200000000000000a00000004000100100404000000008000040000000000400040000000800000010000000080101004000000280000000000040000020000800400000080000001000010000000200000000000400800000002058000000000001408004a000002000000001000000004000001008000000010000000000000000000000001020800000000000010008000021000000004000000000100000044020000000040000000000000002010000080000080008001000080000000443200004000000000020000004000a00200100000000000800000000000000000000000000080000040140020400082000000000004000000000000000000000000000000000010800080000000000000000020004000044000000000800080000440008004000000000020000040000004c0000000000000002008800000000000000100000000000080000004000200000000000800000000800020000000000000000000000000000000100000004001020001004000000000000080000000000800000000000000000400248180800001000000000400000000000800000000000000200000000000040001000000000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000001008000080000020180000000000020000108000000000010000804002000001000000200080000008200400080000200800000000400000004000030000000801004000000000800000000020000000040a0000000010000080000020000010000000004024002000411000040000000000818000000010040000000000000000000400000000002000000000100000408000000000000000000010000000000080002000920010000040020000000000000010008000402400000000000000000012000000010200040000000000008020010000018001000000000000000001000000000008000000000000008000000000000000000000000000400200000000400000000001000000000000030004001000000000004000000000000000008000080002000000000800020000240000000000000000000000000000008000000440000000000000000002000100000800000000000000000000000000002000000000000000000100008000800008010000000800000000000008000000000040001008000000001000000000000000400100104000000000801010081000800000080080002000010000400400000400008800000800042400000000001000000000000000000000000000010000003000000000021024000000000000000000000000000000040000900001000000000000004000000000000800010000601000000000200704000080040808000002000100000000000a002000010000000040200080000002004800000000600801200100001002800020000004000008400000800400000000000000000000000000000800100400100200000010000048000000080000000000828800000001000000000106000000408000800000800001000000020800100008000000000000004000100000000100000000000000080006000000000000000000000000802080000810100000200000000001044100040000000000000000100000000080020800000002002200000001010000000000000000000000080001000000000000200000200080000000000008000120000002030000000000000010000000000040400400100000000200000000000000000000000000000800000400000002000000000000400000101000000000000000100002000000000008000000004000000000240000000400000c2000000000000100000000000000000000010000400000000000000000000000000000000000100000000000000000000000000000000004000000001000400000840000100000000008000000800000000400100000020000000000000000000002400000000000008000000040010000200000000000000000000000040000001000000051000000101802000000080100008300000000000003000000000000b00000002100000200000000101010004001200000000000040000050000000002000000000800000000000000800300008020010020c25000000010084000000400010000000000000006000000000000000400000000000280400000000000000000000080003000801000000008000000000001040000000000008108000000008820000000000000008000040010080402000000000048000020000000000080001000000008000000000800000880000480020000020000000000000000c5000020000040200000810000040001000480400000000c000000000008000040000000000400002000000000000000000000080004400000000000000000000200000001000001000000004002002400000800002000004000020000000000000004000001000000000000080000008000000000c0000000000000000000000100000000001000008040000902004000000040000000002000008000008000000000000000004000000000300000000000000000000000000002040000000000000000000000800020000000000000020000000200090000000000014014200001000040000408080000600000002000000000000100000000200000001000000000000804000000820003000001000400004000000000000800000008000800000420000000000004000000010003000000000000020000020000000000021000010200004820c2010004000000000000000002000000000000000080000000000000020002001001000080000000000010004000000000000a00100010000000000004000004000000000000000000000000000000000008000000c0100000002000000000000000891000020000000000000000020000040002000000000100000000000022000000000000000100000000000000000000000000c010000000080020000000002002801000000000000004020000000000000000200008008400001000001000040002010000080000180840000000000004000000004000008000002004000c0001000000400000000080000000004000000800000500000000200101000000000000200000000000000000000040000000800000408100a00020400000480200000000080000000000000040000080000000400000000000020000000000000020000000000080004000000000000010000002002000008000000000000201000000000000000000000000000040002050000000000000200004000000000000040000004080000100402200000000042000000100000000000000400000000000080000000002000080000000001008010000000040000002000004000001000040000002000040000000000000000000000000000400000001000802000000004080200100400000000000400400400000000320000000000001000000000000000201000200000000000100000000000010000100000000000000000000001000000000000000020000000000000000000000000000000000000000000000000010000000000000000100000000040000000000008000400001001000004000000000000020000010000000000000004001000000004000000000080000808020000240000c0000000000002000000000000000008000c00000020002000100001000001002008280200000000020000000000000012000400000000000100000200000000002000010008000000400000000000002000000008000000000004000002000000008008000200000002001000800808004100101000010000800004000000000000000000000040000000000000000001000000000000000020002000000000000240002000800000000080000000010000020018000080000000000000000000000000000800000000000000000000000000004400000000000000004080000000000000100000000000104000000000000000000000000000200000008000080000000002000000000000000000000000000000a040080100000040000000010008000001000800800040000000000000000000100010002001140000000000000000000000000000000000000000000000400280200800000000000c0200002000000040000002800000000000080000000000000080020010180400000000000000000000000000000000000000000004400108000000000000000008000000000000000000080000200200000000020200100000002000000800180000240000000010010000008100000a000000001000000200000000000000800000008000000000000000000000080400000080900008000000001401002000000084004000000400000000004000000010000010050020900100c0000000200006020200040000000001000000000000000000024900040000000200000100000040000022000000000008000000000000002000000000100000000100000000008000000020000020000000000000000000000000000000000080000010001000800000000004000008241000200800000000100000000410000200000020000002000000a908000000000000000000000000000000400000000000000400000000000000800000000008000000000000000000080000000402000800008000000100000000000008200000001000000000018010000000000000108000020000000000080001006800002002400000000200002000000004400000000000001000000000000049001000002000004004000000000801800000004100000000000100800010000000084000000000000000000000001000000000000000000000100000000000004010000000000200000884200000000010001800000000000000200002000140000000100000002001000400000000000080000000000000040000020000040000440000000000000000000040008000000000000000080700000000020000000000000008001840200000000000000034000400000000040000000002000000000200800000000000022000410000000400100040000000000028204000000000000000100081400000000000000004000000800000000000800004440000002c00000001000000020820000050000000000880080104010100000000000100000000000000100001000000020000000000000000080080000800000208000000000060000080000000008000080080001000004208000000001001000000100000000240002000000100000000000020000040000020000000000100c000020000000000000000000000000000000000000020000000000000000000000200000000002000000000440010800400000000000000000000000120000000000000008000010000000000000000000000000000001000900000000000000000002002000000000000000000000002000000040010000020000000080000080004020000000000002000000000000000001400000000000000000000020000008000000104000000000000000000040000000000000000001002400040000000000000002000000000000000000000000040010000000000000000000000000180000000008100080000000010000002000000100000020200000000000000000000000000020040000000000004008000000001008000000000000040000200100009000000400000001000000008000000008000000000000000080000008080040000000800000000008000000004000801100000000000000000000000000481003100000001000000000000000000004000000000000080000004000000000000000040000000002000000000000000000001800000000000000012000080010000000004000000000040000000000000000000000010000000100000000000000480400000000000000040008000000000024000000000000000000000000000010010010000800000000208800400000000000001000040000000000000000000000000040000000000400000000a000040000001040100000000000000000000000000000009010404000040000000000000000000000000002001000080000000000800000000000202000000000000400000000000000000000000000000000000000008000000000000000000000000000001000100000000000000000000020000002000001010000010100000800040004004000000000800000000000000000008000000000011000000000010000000000000000000400000100000140010000000000000000000000400400020000000000000000000800000000002000080008004000000000000000000000000000200049000000000050000000000800000000400000000000002000410000080004000200000000000000004002000000048000000010200000010000010090000000020050000000000010000000000000000002000000000008000000000000000000000180000000400018000020000000000400000000000000000000000000000000000000010000000000220020000000000000000001000800000000100000010000001000004020000000000200040000000000000002081000200000000000000000000080000000000000000000040000000000000000000200080000000000400000410000000000008200020000001000000000900800000200000080000000000000000000200000000000000000000000000008021000800002000080000200000009040000000000000000200000000082000000000080000010000000100010000000000000000c4000000200000000000000000000008000004010008000000000082000008000880000400001000000002000200000002000000000c1000000000000000000000000080000000000000000000000000000000000000080800208000000000000800000000200080000000000004101000000000000000000000000180020008000000000000000400000000000000000004000000000004800000000001100040100004000040000000000000000000000000008000000000100000081000000000000000000000000580020000000000002002000000000000000420020020000000000000000000001000004000000020010000000200001000000000000000000000000000000000000000000000000000000000000000000000200001000004000000080000008000000040000008000400000000410000000010000000000000000009400000000000000000000020100000000000000000000000000400104000000020008010000002002002200000000000000000000000000000000080800002000002000010000000000000000000000100000000000c00000001000000000000020000000000000080008000200420000000000000000800400000000000001000010000000200000000000004100008280040020000000000000000000000000200200000840002000040000040000000041000100000000200020008000400000c00000000000001800000000000200000000010800900004000000000000400002080000000010000002000400000900040000000000002044000000080000400000002000200002000008000001100000000000000000100000000000000000001000800000000000000000200000000008002000000000000a000000040000000000100000001024008020000000004000000600001000000020000004000000000000800002000000000000000002008400000000000000000401020000000000000000010000200010000800000800000402040000000012000000000000000000400000080000040088000000000001000000000200000080210000000000000180000000020000000000400000000000000004000000100440001000000000000000000000000000010000000811000000000280000000404000000000100800001300001000000000000000002008100808000200000400800400000080000000000800000000000000000000140000100000000000000000000000000000002000000000000000000000100080000000000000200000000000040000000008004400100020000000000000000020000000000000000000000004100200000000004080000008200000000000004000000000000000000800200000000400800020000000400000020000000200000001040000000000000010080022000080000004000000000040000000000020000002003000080000010000010000000000000010001000000000000000100040000000000000000000000000002200000000000000018022004000008000004000001000020000000000100000000001000400004000200080000000000000040800000010000000000002000000100060000008000000001000000100300000200000400400000000000004000000008000000800000200010200800000000000000000000000000000000800000000004000000000000000000080000000088000000000000000000000500000000000200000008404000000000000000008100000000018408480404004000000000000000000000020000040008000000000000000000041000000000000100008000000000000000000000000000040000000000000020000000000c0100020008000002001000000000000000000208000045080200004000805000000000000882200000000000000000000000048000400202400000000000009000000000001000000000000000000800000000120020000400000410000880000480000800000000000808040002408000000400000000000080000000000080000000000000040040000000000000000080008040044000000000000100000000000020000000000040001000000000100000000400000000000800000000000000000000010000000000000008000002000800004080000000088800000004800200800001000400000000000090021002010000040201000000000080000000000000000000000008009000000000000020080000002004000000400200000000000200014000000002000000001800000001080000000000010000000000000000000000000000100000000000000000002000000000040000000000042000000010000010040004000800000000000000008000000000100000000000a0010000004000000000000000000001000000000000004000000000000000004000000042080040000000044000000000000400000000000000040000000020000000000000004400088020000000000000008004000208800000000000000040000000000000000000800200000000400000100000000000000004001000800800000040000200000100120040000000010000020000020000000040000000004000000008201014080000000000040020000000008400000000000000800800084062000000000010000000000802000000080100000020020000002100080408000220000200000000000000000000000000200000941000200000000000000080004000008000000000000000000000000000000020000200020000000008400000a000000000000000800000000004000000000000000000000000000100110040000000000800800000000000000080000000000004008000000000000001008080000400000010000883000000000011a00000000080000000000000000000000020008000800020001820800240000004000000000001000000020000000000004200000000000000400000000000000000000200000000002200080020200000040000000000000000010000000000000080020004000000100000200000008000400000040100000008000000000000002040000400000008000000000001020000000000008004000000000000000102001000000020000000000001000100200000000020000000000000000000100001800004100020220008100800000001000000000000000000000000000100000000018000000000000040000200000008000000010000000002000001020000000000000000000000000000000220000000000000010000000000000000000100002400000000000000004000020000000000000081040900404000000800000000001000000004010200002000000000000080014000000000204000000800840000001000000020000001000000000200000080000000000000000402000009000001000000000000200000800000004000000000040000000800000000000000000000000084000000000000000000000000000000080100000000000200000840000000000000000000000020000000000008000000400040000010000000000000400000000040000000000000000000000840010002000208000000000000000000000080000001002000200000000004000000000000800000102000020000800000000000000008000000000000000000008000000000008000020000081000000000000000000000000000000000000000000200001201002002000008000000000020000000040002000000000002000000100001000000000600003040000080000000000000040001040000000000000840080000000002000000020010400000000040000100000000080002004000000000000040000000880000000000000000000000000004001000000800400008000000004008000008000000000000000000000080000000000000000000800000000010300030000000001000000000000000000000000089014010008000000000400000000008000010001002002000002000001008000080000000080080100000040506000000000002000000008000100000000000000000000008000000800480000000000008404440000000000010000100080000400000010004000000000000020000040000000000002000800411002008000000000000010000100020008000000000000000000000008000000000008000400060000000002000000080100200040000000041020000000000040800000000000000020000000020000000000000000000000000000000000000000010000015800404000000040088000010008000200080000000000004040080004000800000000000000001020000000000c00000000000000000000000000000200800000000001000100000000020810020400800201000008000810800000000000500000000000000000100020000002400000010000100400020000000000000000800000000080000000004000200000c000000400100000004000000400040000000080000000000840000000000002000000000000000000000000040000000021000040084000000000000000000000004000208100080600000004008000000000000000000020008000003000000004000000000490010004000010042000000000c000000000100000000004100000000000000009210000001000000100080000000000040000000080000000000000202200000080040008a00080010000020009000000000000000000001000000000040000000000000200002000100020000000000000100008010000001000004000010000000c0000000000000000000000090000004000010008000000000001100000000080000000022000000400008000020000200000400000000002000000000000000001000240000008004000000000000800000000040400000000100000040010018000000000000000240000000000000000000000000000000000000040040000000080000002100000000000000000000000000020000000002002002000010200840000000800100000000001000001000000000400000000000000040000000000000000000100000081025000008000000000400000000020000000804000000000000000000008000080000000000400100000200010000a104000000000000000000000000000000000000410000200000000002000001000800001400000000010000040002800200000000000020a00000010000100000000000000000010000100000000000000000000000000020401004000800c00020000000600200400000001000000201080200700000000000000000080000002400000020000000000000000200000000080000000000000040001000100000100010000000020000000040000048002000014000400409000000000000000000300000100040010000000000080000000000800080090000000000000001000000000000000000000000000000000000200010000220000000800080000000009800000080000000000000000400000000000114000000001000804000000000000000020000200200000000200000008000000000800020000800002004000000800400000000000000200000040000000010000000200000000c000000000000400800000101000080000000041000000000000000000202010000000000000004000011000000c000000000000080010000010000000000000000000000000000004000080010000001000000000400000000000040000000000000000002080004000000000e000000010000000000000000000000000000000010000c40000000000000020000000000000800000086001000000000000202000000000000000004010000000000000208000000000200000000000208000000000000020100000000000014100000000020000610000000000080020000000001000000000000020080000180000000000000200000020000000100040000200000000000000008040000000002004000000000000040000000000000000000008200100020181000000002000040000000009000000000021004000000000000000000082400000000200000000000000000020000800800000000000000000000010000000020000000001200004400000004000004000000000040000000100000000000200000000000024000008000004000000000420200000000000000001000000000800000002800240000000400800001000080000108004000000000000001200000410000000200001020010080000202000000000000000000000000004c00020000100000008000000400000000120000000802200000000041000002808000400000000000000000000000000010024000200005400100028000000040020200000002000000000000400000000100004200000409c01000880000884000102000000000000000000000010002800000200000008014000100001800000000000820002000000008000000000008000000001208100000000001400000081101000001000000004004004400000800200020100000000000010000000002004000000002000020080000200400000000000000000000000000000000000100400000000000000000000000100002000000000040000000100000100400090200000000010004000000000000000000000000020c00000000000000000000008000000000000002000000000140010010000100802000040000000000008000000000000000002001a0000000800000000400800008000040000000010020000004000002000000000000000000000000000020000000000000000080002000200000020008000000000001400000000000000000000400000008000001000000400000a000000000200000400000000080000000000100000208002000000005002000000000024002000000800000200000000000400000000000002000008100200000040800080000010200060000000000000000200028000008800000000040008000000000000000000040040010408008000000000800400000000300010001000000000000000000000000000000000080000000000000000100000000309080000000204200000000080000400000000000000000000000000008010400000000000000000000008020000000800000000000500000000000000000000840000000012000000000002000002000080008000000000000400008080000000002000000000480241020008000040004084000000000008000002000000000000000300000000020000800004000000100000001000000004040000020001000000000000000000000001000000000400000800000000000052000040090000000000000000000000000100000000010001000000000000200000000000020000000002000000000000203000000040000200800000000000000000000000000000000000000000080000000000000400200100000004000000000000000000000000002400200000000000000000200000400000000000000000002000000000000000008000000000010000000000080000000000000000008400000000002180004000000000000000002002000000000000000800000000000000000008100000040000400000000000400020000008000020000000000001000080000000000000010000022400044800000000004080008100004040000020000000000200000008000000000000008040000000000000000000000400000041800000040008000000800811001000000000000080000008800000000040000000000c10000000000000800100100008000040004000001408000014000020000002400100000200000010010000000000000000100000000000000000002000000040000000000000000010402100000000020000000004000000010000000000002008080000000008000000000000000004000400100210020000000180004000000000440000000000000000080000000000002000100400000000000000070000000000000000004000001000002000020000600008000000011000088100000000100400100108000400000000000004002000008000100000000000009000000000000000840000400000040000200000008000400201000001000000000441000000000000000000110402000000000000000000040110020000000000000000020000080000000000000000002000000000000400000000000001020010200000800000040000000000008000010000000000001000000000100201000000000800084008000000000000000000000000008001020090000000200000200000000000040000000000800004011000000000000000100002000040800040000000000000100800000400000000001040408400000200000000010000400008410082100000004002000081000000000000200000000000002040043000040000000100000100080000000120080000100000000401c002001004000042000000100008040000002000000000002200012800020000002008080041020001040020000100010000000000040000000000000800000800000000001000000000000000000010000000000000000080000000030000000002000000000100000008000000000000000080000000080000000000000000000000200010000000000001001000200500000100000100000000000000000020000000840000000000000100800100000000000000000000000100000000000000000020000004212000001800000000000180080000100000000001000200000000200000100000000000000000000108000000000000000000000000000000001002200000040000202000800000008000000000000000000080002040000000100000000000200000201001000110400000000800000000020000000000210020000420000000080008000000000000000000000010088000000000040000000080008041001000000000100000000040060000001000000040000010000000000420020800000000000000010080120004100000040000000000000000400000000000010000080000104000000000000500800000000004000000000400000010000000000000200000401000000000000000001000000200000000002000000080010000000000004000001000200000000010000000000000000000081000400002000100100800000400010000404000000000010000000000000000000000000000000000000000000200000000000042002000000002010000000000000000000000200020000200000041000080000000000018204000000002000000400000000800000000000000000000800000040000080000000001000000000000007200000000000000000000040008400000200000a000000040020000000000000100000000000010000000000000208000000000000000800200000000000000000000000000000000000000000000008000000010008000000020080040000000000000010000000000000004802000000020000401000000000040000022020000000000000400010000000000001040000000000000000000000000110004000000000000000000000180002000001008000000022040000000000000000000000800080000000000000400004000000041000000000000004000000000080800400100000000000000021000008004400002000200000000420030000000000004000000008000002200000500042000000080000000000800000000000090000000000000000000010000000000000100000000040014000000010000003000002000000000000000000000080000000010008200000020200060100000000004010000000000002200000400000000002000000000000001000000000800100000000000000000000000001040000003004000000400000000000000000001004200010000100000300020000800000000001000000000000800040080000000040000800000001000000000000000000000000808000000001000000020000100002200080000000400010100000000000000000000000000800000000000000000000001000018080000000004000020000000002000000000000180010000080000000000000000000000400400000000080000002008000200000402a000802000000000100408002000000000000008600000000801020000000000102000000000000000000000000000001200040240000000810000000000120000000000000000100000000000044000000000000000200200c000000000040000000000000010040000000002000400000000000200000041002048004002000000000000000000080000200000200008800800000000040100001020000010000004000000000000801800000840000000000000000200810000000000200080000000000000000004000001001000010000000000000000100000000000000000002000000000402000000800000000000009000000000000000000000010000000840002000200000000000000000000080000000200000000402000000000002000200000060000002000000000000000200100008020000000002200000008000000c0000000000000000000008002000000000000010020000890000000000000000000000000800200000004000400002000040040002000000000000020000202000000000080800001000000800201060000000000010100002000000500410000120022002000200000008000000000000000800000001028004004800000000000210000000000000000000400000001000000000802100080000000008000008000001000000100200000000c00010040000406010020101000c0000400000808000020000000000900008010841000000000000000000000000020000000000200000200400001800000005080000000000a80000000020080000000000000001400000000004004000000200000008000000004020008000080040000000080100000000000000800400000200000000000000041040000000004000108000820000020000020100000000000000000000000000000000a200800000000000000000030000018000000000000008080000010408000000020000100000012200000000082000400000000000010000000000001000000000000000400400080000004000020400080000001001000000208000100000000000004100008080000010000100000000000020000000010008002000080008000002040000800000000100200050000020000001000000000000400000001001001020000004000020000080800000000080180200000000001020000008810418500000000000000000080000000000000002000000000000000100080400020000000808000000200000000000080000000000000000400000000002008000600000000000000000000000000002000001800002010300040000000000000000000003004000002000000800000000000000000020000000000000088100010c000101000000002000000000000018000008004010000200004800004001000800400000000002000400001000440020000000000404008000000000044000000100020400001000402000041180002000000100000000000000000004000000002000000000000000208000000800001200608008000208000040000040020000001000002400000840100000200000000000000001000008100404480000800000110000002008000800000400000400000008800000000000001000802000000000000000020080000000080000000000000000000400000008000000000010000000000000000008800001010000020200210000400000000800008c000001010800200008000000040000000000200004000001080000080050002028000000000000024200200040004000100000000840002000000002400000000044420000000000008000020000400000000000408000000040800000010400000000000040000000000000000010002000000000000402200008000001001020000000200000000400402000000040000000000000404000000000800400000008000000020000010002010010000020000100100000000041008000000022000000000000000000000000100000000080008010000000202001000000040100000000001000c00000002800400000000000004000000000800000000000080000000101000008000000000000000000000000000800000001000000008000090000000000000200000000000040040000000040800000800000000100002001000000000100000800c000001001000800000000200000000000000002000000000000000004000000800000000000002000000000000400002100000000001000000010000000000000000000400000000080000000000000000202000000000000000000000001000080010000000080000000400000040000200200000000000000000000000000000000000000000230000000000000a00000000040100000000000000000000004001008800000010100000020000000010004000018000040000000002049000040000008010004000001000000000000800000200080000000000000000000000000000000080000000000000000001c00100000000000000040000000080000000010000000000000008000000000000000000000000000004002010000c04080000000100000000000000000020400000400000040001000020000000004200000400000881040100080000200000000080004401000040000000400000008004001005000000001000000000000000000010020000004180002080001000000010000000000000000002000000480800000000000000000000800000000000000000000008804000000000004000008000000000000041004000000000a0000004000000800048000000000000000000000000000000010010000000041000800000200802000004000000000000000002000008000000000000800000100080000000202000400000000000000004100000080000400000090080084002000000000000000200000040000002000000000000200000000088000000000000000000202100400010400000000000000000000000400000022000000000000000800000000000000008004010000004002000002000080000000000000000002000000000400000010000000000001002004001000000000000000000202000200080000000000000004000000200000000000008000000080000000000010041000000000000200000002000010000000000000000000000200000000000000000000000000000100008000000400000000000000000008200002000030044000200400000080040000000004200000000000001400000000000000000000000000040000000000000100000080000228000020000000200000000020800000004000010000000001051000000000000100060080080020004400000000000000400000800200008000000080000000000000000400000000000000000100000044000000100010040010010004000000000000000000000008040000000000000000000002000000000000000001000000000400004001000010004030000082000002000010000040000000008000001000000001100000000000040000100000000000008000000040000011001000000000010004000000000000000000000000000000000020802000000000000400000001020000000001000000000801000001200000000000004000024040000000400000000000001000000000000000000000000001040000080000000000000000000040000400000008000000000000000000000000000400000000000000000000000000000010001000024002000040600000000001000008000000200000208000010100000000000020010000100000000020000810000000000000004001008010000000002000000100000002000000000000000000001000000000000000010000000080000000201000000000000006100000010001800000001000000008000000400002000000000000010002000000014000100000000000040000000000000000002400000080000800000000000000000000040000000020000400001001000000040001404802010000001800002001040200010000020000000000000001000000000000000000000000000000004c0000100081000408000820000000000000000120200010008000000280000200000000800040000000100000000000000000000402000802000000010010000000000100040000000800000000008000000000010000004000000008200000000000000004008040000000040000002000200080100100000110000000800000042000000000000000000000000040000000000200001000000000000000180000000000008080000090000000000020800800010000101200000000000000400000200000000000200421012080000000000000000000120000040080020001208010000000000001000000010008004800000040000804400000000400020000040000000098000080000400000000000010008000010000008000000000000000000800002040000000000018010000000000080000000000008000040000008040040000003000000000000010000000000000800006202000000001000000110401000000000410204400000000800800000080004000000000000022000000000000000000080000000110000000000000000000000000000000000000020000200c000000000080000002000002200800080000048000020000000800003000000000000080000000000000000000002000000000000200000010000000004000000002000000000000040040000000000000008000000000001000000000100000008000000000101400000000000000000000000004000022000000000000000210000000000020008004000000000000000008000000020044000000100004000a00000400020040010080000002002000000000000000801000002000008200000268020040400001000001000480080000000000010000008000000808000040000000000020800000000000002000000000000020000000204008002000800010940080000002000001000000000000004000000001000800c0000008000000000001200000001000000000000004000000000000000000000000009010000200000080000000000400000000000000400000000020000000100080000000000080000800000000000000000000001000040000080000200000000100084000000000000000200000100400000000008000000000010000000000400000008030000000000000000100000400000000000000004000010008000000000001000000000000000002000000080000020000000000000000000000000000000008000000000800000000000000000000000000000000010010800800002002040010000100000002040000000000000081000120000000000000000000000080000000000800000003005202810000080000000002040202000000000040106000000000010000400200000040000000400000000400002000000000000000000000000020000000000000000000000000080000000000000000010080000000000040004100000200000000000080000000004000000010000000000000000200000000000000080000000000400000000000000000000000000080000000201200000000000002020000000000200000000000000000000080500000000020002000000004000000000000000000000028001002000000500000000000000000000000000000000000084800000000000000000000001000000000000000000040000000001000200000448010000000004004000000004200050020040000200000000810800220000000000010100000000000000000000000000000000000004100004002040080400000802000000004000000000000000000000000008000000000000000000000000000000000000000000000000000400210000010040040000800000000000002108000000100080000008000080000000000800000000200000000000000001008000000000000000000a0800000001000002142000800008000000801000800002000000000000000000000000022188000000400000000001404000000200000000000000010000000000000020000000000000100200041000000000800000000000100000001000000000000000001200000020008000000320000000000000000040000100000000000401100800000000000400000000000080000000000000008080000000000004000000000000000000000004000000000000200000040040800080200140000400000230000000000000000004040008000020400000001000000004000000481000000000018008000010006000400000800010000000000802000200000000000000000001000000000080080000000000000000080000000010000000200000000010000000008000800040040000240000010000000010000100008000008000400000100020080020002204002001000000000000000010000000000030000006000000000001000000000080004000000000000c2000100000000000000000000000008000000000a0000000000800000010000000000000000000000100000800040000000000000000400000002000004080800000000000000060080200000000080000000080020082220000000000000000000000000000004000020040000002400000100004001000020084000000000004000000210000000000000000000020001000000180000000004000020000000208000040000000080000040010000000002000000000001001100000000004000000040001000000008000000800004020000000000004200000000000000000000020200000010000080000000001000000000100000040000000000000000000000000800000000010000000000004000000009000000000000000004000000000000000002000c000800000200000000000000000024000000000000000000000000000000000000000000000880644000000000008001000000100c4004000008000000400000000000000080120000000090000000000000000100000000000000000000000000800000010001000000040400000000100000000002000000800000810001000001010000000008000800400000000000000000000104408102000000000008000000100000000000000002000000000000000000000000000000000000000010001000002840240120000000000000000020000008400040001001000000004500008080000000000000000000008c0000080000008000000000000800000000000000000004000008000000000000400100040000000000000300000000000002000100004080000000000000800000001000000000000000040000000000008020000000920000000000900200000000000000024040000000000008000410000080000000108000200010000000040000000020000000000000000000000000800000000400000000000000020000000000000400000000100010021008000000001000000000000010000080000002000020000000008000003000000000080142000000000000000004000000020000004002200000000408010010001401000020800004400000000000820200000000000000004000000000000010080000000002000800000000000000000200010000080000008000000004001000400000000200000000000000000000000000000000820000000000040040000000000000400100081000000000100400000204008000002000000000000400100000000000000000000080000000000084280020008010050000000004002000000800000000000000000000000000000000000000000000000000000000000000002000004000000000400000000000000200000000000002000000000000100000000800000000000000000020000002000820040080200200020000400000002200400000000000000000000000000000000001000000080001040000010400000800000000000100000000000020000024000000001000000800000000000000000008000000001000002000000000000000010020000000000000000000000000800000040000008000000200000000000000000000000400000000020000000000000000020001000000040000000090000200001080000000080000000000000800001008012002000800000002100880000080000000040040000000100000000018401002000080000004000000002200802001000000000000000000000000000000000000000000000000000000000000200003040000800000001000000000000020000040002000000000400000000040000080000000402810000000000400000000100000020000000000000000040000000000080000000000080000020010c0000000201800000000000000000000000000000020002020000000000000000010000000000000000004000000000000000000000000082000008000000081000000000000000000000000000000000000002000000000860200000040040200000200001000000100000404000000000800000004000100002008000020000000002000000000200100800420000800000000000100000000000100000000000120000080100000000080808200000000000002000000000000000008000040000010100000000080000000000000008000000000000800000100100002408000000001000024000000000404000000010000000000000000000000020000000004000028000020000000000000000000200000000001000000800008000008400000000000000000040002000000000000000002000410000408040201000000000100a002200000000008000801400000001100010004000040000000000024000000005000080040004000080000010040800000000000000040000100000000002010208000000400400000010000000000000000000000000000000000000000000800000080000000000000000000000000000000000000008002000000000000000008000000000000804880800000010000000041000000000000000004020000000000000000400000000000000000080000000004800008200000000000000010000000020000000000000000000400010000000000000000000000000000000000000000000000108000010000000000004040000000000001800000000000000000000000000000080001000100000000008000002000000100000000080000000000004400000000000004804000008100000000050000000010000000040000040000000080000000100004000400000000000002000000000000000010000008028080000202000010000040040002000010000000000000401200000000000000800800000000010000002000000000000080002000100002048000001040000000000000604001004804080004000000002000000000000404000004000008020000000000006010000000000200024000000002800000000400000000000402000004000000000000000000000000200400000200200001020020200000200020000800002800000104000400400000800000000008000000800400000000020000000000000000000000000001000100000080000000000000001000000000000000000000000000000000000000041000020000000100000800020020000000000000100920080400000002000000012120800004000004000000090000090001081040000800200000200000080000000000000200000000080050000000000000000000800000000000000004000000000000140001000000000000200001000000000100100000000020000020000000000000000000000000c020000000000000040000200000010004000004000000010000000000000880000000000010000400000000000000000000000020000000002100000000100000400000000000000000004000000001000000800802000000090001000000000800000001008480880000000000000000000008000040000000000000100040000000020004040008000000000000800002a0000000c6000000000000004020010000000100008140000000000000080000010000009100002000000004002000100000040000000001000140000200000000000001000002220a0100400000000000281000000040000010000000100000040000009000048000008004000002001000c0000100000000000000000108140000000080040000000000004020000000000000000000800000000100110008000000000000000200000408000040000000000800800001000002002004000000000000000040000020008000000020000000000000000000000100000000000000040000080004400000000080000001080000000000000000000002000000240000400000000000100200000000000000001000000100100000100400000000080004001000000000000000100000180002000000000000000000000000100200000000000000010000000000000000000100000040220098000000400002000000404008000000000000020000040020004010001800400080044000000240008080000000000008000000200000400200000000080200000000200000000000140000000000000000000000880000002000000000020000000000000100000000000800000000000000000100000008000000000000000000200000003801108000100020000001000002000200500000400200000204000000020000008000000800100200000000080000800900000000000000000010220010000000040000200820008000000000400000108000000102001000000000000000000000000000000000200000000000000001000000000000000004404000028000000000000208800000000000000000000000000000800002000080000800002910000004000800040000000040000000000000000000000000000000c00002000000080040000008008800100000000002000000200040400400440040004001000000000000a00000000000100000000000000200000000000000800800000000100082000000000100400002100000000200000000000000001000000008400100000000000020100000000000000000040000000000000000200000000000000000000000000800400004000000000000240000000000800000000100000400000000001000000000000800000020000000000000080000008000010000000000008004000000000000000240000200200004000000000000000000000000100000040000000000080000010000008000000004002004000200000000000000008000010000800080000000000008000000000020001800400000100000000000400000000000400000000000400000000080000100000000180000100081000000000010100400002000000000008300080000000100800000000000000000000000000004000001000008000000000000000400000040000010040000000000000200004800000000000000200000000010000402080000002008000000000000000000000000000000000000000000000000000000000000000000000000000000200000000400020000000000000000020000000000000000004000000000000000000100080000200101000000000020000000400000080800000000000080008004000000000000000090000000020100040000000000008000002000000000400000000008000000000000100000001008000000400000080000000000000000000000000000801002040010000000000000000000000100000800010020011401000001010040400040000000000000100200000000000000104000002700000800000000000200200000000004000000000000000200000081000040000000024040000000100841000020002000000000200000000000003000000240001100000020001081004100000008000042020000100004200020000400000000300000080000200010000002000080000802000000400020000000000000000000000000000000000000000000000000020000000000000000000000800000040000002000040200080404000001100000000000800028008040000001200800600000000042000002000000000000000000000084000000100000010200080000102000000040000001000000200000100000040001000002800000001100880000000010000082000000001000000000100004000020000048000102000058000000000200000000020000800100000000000000000000001000008000000004102020003004800444000000000081000080001004200000200000000000000000000000008000200400400000800000000004000000000000000200010000020000000004004000000400000000000001000000040000200000000000000000000000002401000000120000000000000000800010000080000040000400000000000000000000000000010000000004000100008000000000010000400001000000000000000080000002001000000010000001000002500000004000000000000000000000000004c0100040000000200000000800040402000100010000000000000000000000000000003400000000004040014000000000000000000400000200002400000000060020002408000000001000000011010042000082000004000000080000100000000400001010020000000000020000241001000080000300000010000030000000001008000004400000000800000000000000008000400000000000000030020000000000080002000040000000400010000000000008000000000040000000800000000088000400000000000000020000000800000000000410004000000001000040400000002000000000000000000200080004000000400400000000000000040000020000000000000000001000000104000000000020000000000000000100000040000000010020000000000004100001000400000000000000000022000200400000010000000000002140000000020028004040000001000000000000000000000000a0080000800000104000800000200000000801000000000800000010008400000040000000000480100000001000000000000000400044020000001040880010010200000000000000020000080000000008000200000001800042000100000000000000000000400004800020000000182000000100020000000000000080000000000000000000000000800024040048000000003000008006400004010004008000000208200000010000000080082840800040800008000000000008000000000800000040040000100000000000000000000000000000000000000000000000010000000000000000004400000000000a0000000000000000000000010800020000800000080400200001000000000040002000000020000000000808000000600010010004000002000000001a04000000000040000000000000000000040020000000000000000000002000200000000008000000000001000000000000000000000000000000002008000880028000000000040080000008000000004000001000040000000000000000401000000000080000000000000000000000008000020000008000080000000000000008040080200800000000008002000020080000120000000010020000000000002000000400000000202001000000000000a0000040002000040000400000000040000000000000020000000800000800000100480020000000000000280000000000010000000000000004000000000000000002001200001000000000120008000000004000000000000010000000200000200000000000100000000a0000010002800000000000000001000800000000000000000000000440008080000000100000200000120020000000000084000000100008000000000000200000000001000000000000000000441000000000000000008000002002000000100000000040004000000000001800000000000000001100800000008000200000000800000000080000000000000009002002000200000200000280200000000001000010000000000040000000004000000000800000000000001000010000800840001020000004200000200000000008000200000000000010040000040000000000001000000022002000000000100000000040000404000800000080000000402400000000000000000001000000004004000000000000000000000000000000000000200000400000002200000408000048000008220000000014000000004160800000000000400000000000080060006000000000000000000000000000030401000000000080000400040000000000000010000000000000000000000000000040000004000000000008000000002000000100000000000008004200000000000000000000040000000010000000001000001000000000000000000000020100000004000000000020000000000000004000000000000000000000000000000000000001000000000000000200000000102000104000400000000000800001010000000000000000008000000000008000400800000000000404008202000000000000000000002000100000000000040000040000000000000000000800000000000000110000800000000000000020000000200002000000900000100000002000000000840000102400a000000000000000030000000001000000000000000000800000001080808004002000480000080000000c04000200800003020420000000001001000000002000222000004401000000000000000008008100000100000001008000000080001000000800000000000000010008000000000800004000000000020000000000000000000000000800000000000004000000820040000000001000200000000000000048000000000408000001040000002041000000000010010000000100001000000000000000000000000000000010000401020004000300000008000000000004006000000000000000000000000000000001100000000000000400000600080090000000000000200000040000000802000000080002000100200000400000000004010100800000000080001000000008004000004000000c01080000000000000000202010000000000000000000001010000000410000082800000200000000000000000800000000000000000002010000000400004000000000060010200010000000000000480000000009000020000000020022000000004000208000000010000000000001000000080000040000001000000400000004000004000200800400000000000000002000000000400042000000900010800000000410800000000000000000020000400000008000c004000000004000011800040100002000000000080000000100000000000000200000000080180000000000000000000002000000001100000000010104000000000000000000000000000000100000000000002020000000004000000000000410000000000008000800008000000401000000000200004140000040000800000004000000000000020080000020004000002000000000040000000000400000000000000002200000000400080000400000080080000000000000000000008080000000000000010000000000000002220000000000000200000000000000000000000140000000080004000000000000100000000002000200000c00001000000004000000000004000000400000000020000000000001002000000004000c000000400000000000000400000000020040000000004000000008000000000c0010000040000000000000000020020000000000800000000800100000080000000104000000000000000000008000000000000000008040000004000048000004000000010080000000004000000000000000000000040000000000000080040000000000000000000000001040000000008000000000400200030000020002000004400000000001000000000000080800002000090000048000100000000000000000000002100000000800010000001000000408000400000000000000000002200000000402040040000002c000000000440020010000000004000000008000000000100000000000000000000000000000002000108020000080000000080840002000000000000100000000040010000000000000010000104000000008000040000000008000000010000040400000000400000200000010000000000200000014000004000000010000001004002000000000c00000000000400000000000200001000000000000020010000801000000000000000400000000000000080000000000010000002000010000000000200000000000000000000008000000800000000000080000000000000000000000000001000000000000000042020004000000000001000800000820000000200800400000400002000000010000400000040000002000000002010000000000000200000000000000800000020000100080000040000100800000080000000000000000000000000000800000000000000000000000000000000003000000000201001000000000000000000040000000000000040220020800100008000000000040000000000010000080000000000880800000000000000000000000000002040000008000000001000000000000002008000000000000000000000000800400000080000000000000000000000100000000100408008000010000010000000000000000008000000000000000020000000000000000000100000000000000000008000800800000000000000000010000002004080100000000000000020000000000900000008400000000000002001010000400000040000000004000000001800000004000000000000800040000000010000000000000400000000010000040010000000000000000000000000000000000080001000008000000000400000000000800100000021000000000000000500540000000010000000020002000000000000000800002000000000008020000102000000000000000000010100000000000000000000000800000000000000000804000000020000080000000000000a200000000400400000302000040002000000000800000000000004000000000000080000000000010000000000000000000000880080004200000000000004004000000000000000200004080002000040000080010200000008000004800000000000100000000000000000000002004000008802810000010004000000080908c00008001000000020100000000010000400010002000001000040000000240010000000200010000000000000000000000000000000000100001800100002080000000200080080400000000400001000000000000004000000001010480020080804002010000000800020000000000000010000800040000000000000000000000000000040000000024000000000400100000000000000400000000000002001001004400000080000000000000004000080000000000000204000000000000000000000301000000000000200400000001020000000000000000000000002000000000000000010000000000000000008000000000000000000090000000804000010000200000004400000000000800000000000004000000401008040000000100008000010000000000000000600400080000008000004200080000000000100000000020100000000a0a00004a000000002001100000000040020040000000000000000000000000000000000002200000000000000000000200000002000020000000000000000080000000000000000004000800004000000003000000000000000400000000000000010000000000010000000000000000000000000000801400000000004008000000000000000800000010000000000800000104300100400000001000000002000000000000400000000000002001000000000000000000200000020000000080000004000000000004000200000000000000010040000000000000800000200000000000000000000202000000000000000000080000000000001100000000010000880000040000000000000000000000000000000000018001000000000000000000000000100000020010000000000000002000000000020000000000002000000004200000800000000400010010000000000000000000100002000000080000000000000000080000000000000000000008048000000000000000000000820000004000000000200000000000000000000100010008000000000000000000002000200060200000000000000000000000000000000000000000000000041050001008000002000000000220800000000000100088000802800000000000000100000000000000100002000000400800800000011000000000000004000000000000900400200000800080400400080000000800020000040000000000000110000000000004000020000000000200001000000000008040000400001000000000000002000000200008000802000000000000000001000002000000000004400200400800000000100000000100200c000000000000410000000200000000240400800100000200000001020000080800004010000000000800000020000020802000100000040004000040000000000000100000201020030004000000000040000000004008040100000000800000000002000044000200800080020000000000020000000000000000004000400000000c00400000100084080000000000100000000000000000000000000020002000000008000000200000000040200000004000000000000002000010080000000000102010000000000000a0000000100840000000000000400000000800004080100000040004000000000200000000000000000000082000100008010200000000000000000000000000008000180000000100000020000010001000180000004200000000000000100800000200500000000800002000000000080000000016000000000000000000008000000000000000000020000000000200000004002000000000000000040000008000004400002000040400000800000000010000000000001010000000000000181020008000010200002000002000000102000000000000000004000000000001005000002000000000000200000020000820000004822010000800000828100040000001000000000000000101000080040000000000410000000002001000000100000a00000200000000200400000000000000000000a000000008000000000000000800005000024400800000000000800000000000200200000000000000000000000000010008000000000000004000010200000000000000000400000000000000401002000000000000000000010000000000000000802000101000000000000000000000080000000000000020000000020008000000000000000410000001000000000004000000024000000000000200000000200600000000000000020800000000000002400000000000008000400030001000000000000000800000000000044000100000000000000803000000000000000040000000000208000280200000000010400020080000010010000000000000100004608000000088042000000280000000000000800000000000100000000000000000000000000000000000010000002000000100400000200001000000100000000100010001000000000000000040000000000040400000000000008000000000000080002000010000000000008000000000000480004801000800000000000000002000080000000001000100000000000000000004202100000000008000000000040000400000000401000000000000040801000000800000080002010200000000000040000000000000000100000000000000000000000000000000000001809400200000000400000100080200004000000000000000000000000000000000000000001000000004000000010000000000082000000000808000400100400000c00000004000800000000000000000000000000400000081000000000418020000000001040000000000200000000000000000000020000000004000000000000000000200000000820080000000000000000800000004020001000000000000400000080040000000000000010001000000000000020000000000006000000011001400200100000800001000000000000000000000002000004000000000010800000000000000100202000000000000000000008000040002000808000100000180800000400000000020000000101000010000000040000000000008020000800000000100000000400000040000040000008100000000004000000000004000000000004000001400002000020000000000000000222000002400000080200000104000200000000000040000000000004000008000008000880000002100000008008000000000004100000100040000000000000000000000400000000004000000080040010000080000002000200008000040000000000000000000000400000000000000100002000000000000000010001100000000000200000000000003000201000001000000000400004000000282004080000004040020000020200000001040000000000010000020000008880004200004000000000400040108000200000000028000000000040020040008000004000800880000000002400200000040000000000021000000000000080000000000210200000000000010000000200000048000800200000841008800000000000002000000000000001000000000000000100000200000400400000101001000000010000004002020000000800000000100420000001000000000000008020200100080000000008000000080101002000000004110002000000000000000000001000100800001000800000000200000080040081000000000400000040000200000001000000048000000000000800000000004000000000000002000000000000004000000000400000000000000200000000002000000080000001000800000001000000000000000000000406008000000000018030400008200000000000000000010000000440200180006000400800000000000100000010000010000000000000000000080001400000000020014000000020010840000005000000010000000010000000008000002000000800000000800000000000040040400080000002000000000000000000000008000400000000000081000c2000000820000020000000000020000200000000000000000000020000020000002084200000001040000000000001020000010400400100000000000000000000004000027000000100002080000080020010000004024000000000000000200000000000200011000000020001004040000000000800000000000000000000000000110000200000400000002000009000a000000000000040020000000000200000080000000010400000000000408022020002008000000000030000800000080000008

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
private def omitHi0 : List ℕ := [880884633,880884694,880884704,0,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0],[880884524,880884643,880884704,0,0,0]⟩,⟨61,[0,0,0,0,0,0],[880884237,880884585,880884704,0,0,0]⟩,⟨119,[0,0,0,0,0,0],[880883813,880884356,880884704,0,0,0]⟩,⟨348,[0,0,0,0,0,0],[880882995,880884161,880884704,0,0,0]⟩,⟨543,[0,0,0,0,0,0],[880880591,880883538,880884704,0,0,0]⟩,⟨1166,[0,0,0,0,0,0],[880877909,880881757,880884704,0,0,0]⟩,⟨2947,[0,0,0,0,0,0],[880873047,880880856,880884704,0,0,0]⟩,⟨3848,[0,0,0,0,0,0],[880865121,880876895,880884704,0,0,0]⟩,⟨7809,[0,0,0,0,0,0],[880858685,880872930,880884704,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0]
private def omitHi1 : List ℕ := [880858685,880872930,880884704,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [7809,3848,2947,1166,543,348,119,61,10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨11774,[0,0,0,0,0,0],[880850127,880870459,880884704,0,0,0]⟩,⟨14245,[0,0,0,0,0,0],[880831495,880864372,880884704,0,0,0]⟩,⟨20332,[0,0,0,0,0,0],[880801338,880851827,880884704,0,0,0]⟩,⟨32877,[0,0,0,0,0,0],[880776524,880834215,880884704,0,0,0]⟩,⟨50489,[0,0,0,0,0,0],[880743050,880827013,880884704,0,0,0]⟩,⟨57691,[0,0,0,0,0,0],[880694859,880800741,880884704,0,0,0]⟩,⟨83963,[0,0,0,0,0,0],[880660496,880778822,880884704,0,0,0]⟩,⟨105882,[0,0,0,0,0,0],[880604086,880766378,880884704,0,0,0]⟩,⟨118326,[0,0,0,0,0,0],[880524669,880722412,880884704,0,0,0]⟩,⟨162292,[0,0,0,0,0,0],[880425535,880686961,880884704,0,0,0]⟩,⟨197743,[0,0,0,0,0,0],[880254406,880623278,880884704,0,0,0]⟩,⟨261426,[0,0,0,0,0,0],[880082247,880515832,880884704,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0]
private def omitHi2 : List ℕ := [880082247,880515832,880884704,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [7809,3848,2947,1166,543,348,119,61,10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨368872,[0,0,0,0,0,0],[879982157,880451119,880884704,0,0,0]⟩,⟨433585,[0,0,0,0,0,0],[879869577,880415742,880884704,0,0,0]⟩,⟨468962,[0,0,0,0,0,0],[879750380,880338539,880884704,0,0,0]⟩,⟨546165,[0,0,0,0,0,0],[879617181,880296545,880884704,0,0,0]⟩,⟨588159,[0,0,0,0,0,0],[879121404,880205340,880884704,0,0,0]⟩,⟨679364,[0,0,0,0,0,0],[878573685,879800768,880884704,0,0,0]⟩,⟨1083936,[0,0,0,0,0,0],[878189807,879657621,880884704,0,0,0]⟩,⟨1227083,[0,0,0,0,0,0],[877861469,879416890,880884704,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0],[877275598,879329283,880884704,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0],[876664829,878831019,880884704,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0],[876186959,878718514,880884704,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0],[875411850,878353149,880884704,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0]
private def omitHi3 : List ℕ := [875411850,878353149,880884704,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨2531555,[0,0,0,0,0,0],[874702587,877943405,880884704,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0],[873911615,877643886,880884704,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0],[872874826,877152433,880884704,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0],[872135084,876607097,880884704,0,0,0]⟩,⟨4277607,[0,0,0,0,0,0],[870867427,876412691,880884704,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0],[869558240,875339440,880884704,0,0,0]⟩,⟨5545264,[0,0,0,0,0,0],[868827927,875103504,880884704,0,0,0]⟩,⟨5781200,[0,0,0,0,0,0],[868074797,874609127,880884704,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0],[866091543,874350374,880884704,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0],[862321817,872625873,880884704,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0],[859517157,870580648,880884704,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0],[858362636,869821213,880884704,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0]
private def omitHi4 : List ℕ := [858362636,869821213,880884704,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨11063491,[0,0,0,0,0,0],[857145729,869426127,880884704,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0],[855009270,868604306,880884704,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0],[853233824,867289668,880884704,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0],[850290835,866828860,880884704,0,0,0]⟩,⟨14055844,[0,0,0,0,0,0],[846169719,864346679,880884704,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0],[842772950,862707744,880884704,0,0,0]⟩,⟨18176960,[0,0,0,0,0,0],[839132767,860949910,880884704,0,0,0]⟩,⟨19934794,[0,0,0,0,0,0],[836594309,859067561,880884704,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0],[833880871,858411452,880884704,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0],[830375625,856354123,880884704,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0],[828180173,854906206,880884704,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0],[823450126,854158671,880884704,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0]
private def omitHi5 : List ℕ := [823450126,854158671,880884704,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨26726033,[0,0,0,0,0,0],[813164184,850176159,880884704,0,0,0]⟩,⟨30708545,[0,0,0,0,0,0],[804893763,843872729,880884704,0,0,0]⟩,⟨37011975,[0,0,0,0,0,0],[801914384,841905738,880884704,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0],[798818187,840893350,880884704,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0],[788794488,838809541,880884704,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0],[777128327,830869651,880884704,0,0,0]⟩,⟨50015053,[0,0,0,0,0,0],[766733683,827143380,880884704,0,0,0]⟩,⟨53741324,[0,0,0,0,0,0],[758660492,820475007,880884704,0,0,0]⟩,⟨60409697,[0,0,0,0,0,0],[754372677,819070189,880884704,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0]
private def omitHi6 : List ℕ := [754372677,819070189,880884704,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked

private def omitGroup7 : List Step := [⟨61814515,[0,0,0,0,0,0],[746977558,816187192,880884704,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0],[736087042,811675070,880884704,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0],[724643015,805296676,880884704,0,0,0]⟩,⟨75588028,[0,0,0,0,0,0],[714261306,800231043,880884704,0,0,0]⟩,⟨80653661,[0,0,0,0,0,0],[705258039,794914967,880884704,0,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0]
private def omitHi7 : List ℕ := [705258039,794914967,880884704,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7 : Saved := eval% run omitState6 omitGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge7 : run omitState6 omitGroup7 = omitState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood7 : Exact (referenceRun [1] [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo7 omitHi7 omitState7 := by
  have fit : fits omitLo6 omitHi6 omitGroup7=true := by decide +kernel
  have checked := run_exact omitGroup7 [1] [60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo6 omitHi6 omitState6 fit omitGood6
  rw [omitEdge7] at checked
  exact checked

private def omitGroup8 : List Step := [⟨85969737,[0,0,0,0,0,0],[695819255,791227776,880884704,0,0,0]⟩,⟨89656928,[0,0,0,0,0,0],[681973696,785476183,880884704,0,0,0]⟩,⟨95408521,[0,0,0,0,0,0],[669644877,777382217,880884704,0,0,0]⟩,⟨103502487,[0,0,0,0,0,0],[656551810,773147364,880884704,0,0,0]⟩,⟨107737340,[0,0,0,0,0,0],[0,764289150,880884704,0,0,0]⟩,⟨116595554,[0,0,0,0,0,0],[0,0,880884704,0,0,0]⟩]
private def omitLo8 : List ℕ := [0,0,0,0,0,0]
private def omitHi8 : List ℕ := [0,0,880884704,0,0,0]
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
private def omitState8 : Saved := [omitState8R0,omitState8R1,omitState8R2,omitState8R3,omitState8R4,omitState8R5]
private theorem omitEdge8 (k : ℕ) (h : k ≤ 5) :
  row (unpack omitState8) k = row (unpack (run omitState7 omitGroup8)) k := by
  have point : row (unpack omitState8) k = rankAfter omitState7 omitGroup8.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match omitState7 omitGroup8 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood8 : Exact (referenceRun [1] [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo8 omitHi8 omitState8 := by
  have fit : fits omitLo7 omitHi7 omitGroup8=true := by decide +kernel
  have checked := run_exact omitGroup8 [1] [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo7 omitHi7 omitState7 fit omitGood7
  exact transfer_rows (omitEdge8) checked
private def insertLo0 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi0 : List ℕ := [579661750,734417516,880884704,1024664492,1155557709,1283981312]
private def selectedState : Saved := onlyRow omitState8 2
private def selectedRef : List ℕ := R86RankSplit.keepRow (referenceRun [1] [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 2

private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  intro k hk q cap lower upper
  rw [selectedState, onlyAt _ _ _ hk, selectedRef, R86RankSplit.kept _ _ _ hk]
  by_cases eq : k=2
  · subst k
    simp only [if_pos rfl]
    exact omitGood8 2 (by decide) q cap lower upper
  · simp [eq,empty,expanded]

private def insertGroup1 : List Step := [⟨128423603,[0,0,0,0,13631614,1283457024],[547611728,708085353,862841119,1009308307,1153088095,1283981312]⟩,⟨130893217,[0,0,0,0,13631614,1283457024],[509159265,678504945,838978570,993734336,1140201524,1283981312]⟩,⟨143779788,[0,0,0,0,13631614,1283457024],[471197783,652939053,822284733,982758358,1137514124,1283981312]⟩,⟨146467188,[0,0,0,0,13631614,1283457024],[429476740,617664971,799406241,968751921,1129225546,1283981312]⟩,⟨154755766,[0,0,0,0,13631614,1283457024],[392757222,584232506,772420737,954162007,1123507687,1283981312]⟩,⟨160473625,[0,0,0,0,13631614,1283457024],[355052464,553230847,744706131,932894362,1114635632,1283981312]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi1 : List ℕ := [355052464,553230847,744706131,932894362,1114635632,1283981312]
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
private theorem insertGood1 : Exact (referenceRun selectedRef [160473625,154755766,146467188,143779788,130893217,128423603]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  exact transfer_rows (insertEdge1) checked

private def insertGroup2 : List Step := [⟨169345680,[0,0,0,0,13631614,1283457024],[305051592,524398144,722576527,914051811,1102240042,1283981312]⟩,⟨181741270,[0,0,0,0,13631614,1283457024],[252421468,486792862,706139414,904317797,1095793081,1283981312]⟩,⟨188188231,[0,0,0,0,13631614,1283457024],[198442830,440609699,674981093,894327645,1092506028,1283981312]⟩,⟨191475284,[0,0,0,0,13631614,1283457024],[131578539,389918114,632084983,866456377,1085802929,1283981312]⟩,⟨198178383,[0,0,0,0,13631614,1283457024],[63033780,329756922,588096497,830263366,1064634760,1283981312]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi2 : List ℕ := [63033780,329756922,588096497,830263366,1064634760,1283981312]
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
private theorem insertGood2 : Exact (referenceRun selectedRef [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo2 insertHi2 insertState2 := by
  have fit : fits insertLo1 insertHi1 insertGroup2=true := by decide +kernel
  have checked := run_exact insertGroup2 selectedRef [160473625,154755766,146467188,143779788,130893217,128423603] insertLo1 insertHi1 insertState1 fit insertGood1
  exact transfer_rows (insertEdge2) checked

private def insertGroup3 : List Step := [⟨219346552,[0,0,0,0,13631614,1283457024],[2701313,282380332,549103474,807443049,1049609918,1283981312]⟩,⟨234371394,[0,0,0,0,13631614,1283457024],[0,237072707,516751726,783474868,1041814443,1283981312]⟩,⟨242166869,[0,0,0,0,13631614,1283457024],[0,172238674,479239576,758918595,1025641737,1283981312]⟩,⟨258339575,[0,0,0,0,13631614,1283457024],[0,118836108,430578249,737579151,1017258170,1283981312]⟩,⟨266723142,[0,0,0,0,13631614,1283457024],[0,28633551,385559250,697301391,1004302293,1283981312]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi3 : List ℕ := [0,28633551,385559250,697301391,1004302293,1283981312]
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
private theorem insertGood3 : Exact (referenceRun selectedRef [266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo3 insertHi3 insertState3 := by
  have fit : fits insertLo2 insertHi2 insertGroup3=true := by decide +kernel
  have checked := run_exact insertGroup3 selectedRef [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo2 insertHi2 insertState2 fit insertGood2
  exact transfer_rows (insertEdge3) checked

private def insertGroup4 : List Step := [⟨279679019,[0,0,0,0,13631614,1283457024],[0,0,308312570,665238269,976980410,1283981312]⟩,⟨307000902,[0,0,0,0,13631614,1283457024],[0,0,242288365,615313472,972239171,1283981312]⟩,⟨311742141,[0,0,0,0,13631614,1283457024],[0,0,152970331,554030506,927055613,1283981312]⟩,⟨356925699,[0,0,0,0,13631614,1283457024],[0,0,91273751,509896030,910956205,1283981312]⟩,⟨373025107,[0,0,0,0,13631614,1283457024],[0,0,27543920,464298858,882921137,1283981312]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi4 : List ℕ := [0,0,27543920,464298858,882921137,1283981312]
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
private theorem insertGood4 : Exact (referenceRun selectedRef [373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo4 insertHi4 insertState4 := by
  have fit : fits insertLo3 insertHi3 insertGroup4=true := by decide +kernel
  have checked := run_exact insertGroup4 selectedRef [266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo3 insertHi3 insertState3 fit insertGood3
  exact transfer_rows (insertEdge4) checked

private def insertGroup5 : List Step := [⟨401060175,[0,0,0,0,13631614,1283457024],[0,0,0,428604095,865359033,1283981312]⟩,⟨418622279,[0,0,0,0,13631614,1283457024],[0,0,0,404298317,847226374,1283981312]⟩,⟨436754938,[0,0,0,0,13631614,1283457024],[0,0,0,379212759,841053255,1283981312]⟩,⟨442928057,[0,0,0,0,13631614,1283457024],[0,0,0,327441667,822140816,1283981312]⟩,⟨461840496,[0,0,0,0,13631614,1283457024],[0,0,0,274044583,789282163,1283981312]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi5 : List ℕ := [0,0,0,274044583,789282163,1283981312]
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
private theorem insertGood5 : Exact (referenceRun selectedRef [461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo5 insertHi5 insertState5 := by
  have fit : fits insertLo4 insertHi4 insertGroup5=true := by decide +kernel
  have checked := run_exact insertGroup5 selectedRef [373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo4 insertHi4 insertState4 fit insertGood4
  exact transfer_rows (insertEdge5) checked

private def insertGroup6 : List Step := [⟨494699149,[0,0,0,0,13631614,1283457024],[0,0,0,232334742,768743732,1283981312]⟩,⟨515237580,[0,0,0,0,13631614,1283457024],[0,0,0,203963312,747572322,1283981312]⟩,⟨536408990,[0,0,0,0,13631614,1283457024],[0,0,0,174727862,740372302,1283981312]⟩,⟨543609010,[0,0,0,0,13631614,1283457024],[0,0,0,129993783,718336872,1283981312]⟩,⟨565644440,[0,0,0,0,13631614,1283457024],[0,0,0,91787745,695638223,1283981312]⟩,⟨588343089,[0,0,0,0,13631614,1283457024],[0,0,0,68412701,680130834,1283981312]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi6 : List ℕ := [0,0,0,68412701,680130834,1283981312]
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
private theorem insertGood6 : Exact (referenceRun selectedRef [588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo6 insertHi6 insertState6 := by
  have fit : fits insertLo5 insertHi5 insertGroup6=true := by decide +kernel
  have checked := run_exact insertGroup6 selectedRef [461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo5 insertHi5 insertState5 fit insertGood5
  exact transfer_rows (insertEdge6) checked

private def insertGroup7 : List Step := [⟨603850478,[0,0,0,0,13631614,1283457024],[0,0,0,11712421,672263179,1283981312]⟩,⟨611718133,[0,0,0,0,13631614,1283457024],[0,0,0,0,623430554,1283981312]⟩,⟨660550758,[0,0,0,0,13631614,1283457024],[0,0,0,0,580551328,1283981312]⟩,⟨703429984,[0,0,0,0,13631614,1283457024],[0,0,0,0,571730997,1283981312]⟩,⟨712250315,[0,0,0,0,13631614,1283457024],[0,0,0,0,553841750,1283981312]⟩,⟨730139562,[0,0,0,0,13631614,1283457024],[0,0,0,0,526378665,1283981312]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi7 : List ℕ := [0,0,0,0,526378665,1283981312]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState6 insertGroup7.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState7C0 : rankPair (rankAfter insertState6 insertGroup7.reverse 0) = insertState7R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState6 insertGroup7.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState7C1 : rankPair (rankAfter insertState6 insertGroup7.reverse 1) = insertState7R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState6 insertGroup7.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState7C2 : rankPair (rankAfter insertState6 insertGroup7.reverse 2) = insertState7R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState6 insertGroup7.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState7C3 : rankPair (rankAfter insertState6 insertGroup7.reverse 3) = insertState7R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState6 insertGroup7.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState7C4 : rankPair (rankAfter insertState6 insertGroup7.reverse 4) = insertState7R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState7R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState6 insertGroup7.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState7C5 : rankPair (rankAfter insertState6 insertGroup7.reverse 5) = insertState7R5 := by decide +kernel
private def insertState7 : Saved := [insertState7R0,insertState7R1,insertState7R2,insertState7R3,insertState7R4,insertState7R5]
private theorem insertEdge7 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState7) k = row (unpack (run insertState6 insertGroup7)) k := by
  have point : row (unpack insertState7) k = rankAfter insertState6 insertGroup7.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState7R0.1,insertState7R0.2⟩ : Window) = rankAfter insertState6 insertGroup7.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState7C0.symm).trans (unpack_pair _)
    · change (⟨insertState7R1.1,insertState7R1.2⟩ : Window) = rankAfter insertState6 insertGroup7.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState7C1.symm).trans (unpack_pair _)
    · change (⟨insertState7R2.1,insertState7R2.2⟩ : Window) = rankAfter insertState6 insertGroup7.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState7C2.symm).trans (unpack_pair _)
    · change (⟨insertState7R3.1,insertState7R3.2⟩ : Window) = rankAfter insertState6 insertGroup7.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState7C3.symm).trans (unpack_pair _)
    · change (⟨insertState7R4.1,insertState7R4.2⟩ : Window) = rankAfter insertState6 insertGroup7.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState7C4.symm).trans (unpack_pair _)
    · change (⟨insertState7R5.1,insertState7R5.2⟩ : Window) = rankAfter insertState6 insertGroup7.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState7C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState6 insertGroup7 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood7 : Exact (referenceRun selectedRef [730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo7 insertHi7 insertState7 := by
  have fit : fits insertLo6 insertHi6 insertGroup7=true := by decide +kernel
  have checked := run_exact insertGroup7 selectedRef [588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo6 insertHi6 insertState6 fit insertGood6
  exact transfer_rows (insertEdge7) checked

private def insertGroup8 : List Step := [⟨757602647,[0,0,0,0,13631614,1283457024],[0,0,0,0,498148033,1283981312]⟩,⟨785833279,[0,0,0,0,13631614,1283457024],[0,0,0,0,488564811,1283981312]⟩,⟨795416501,[0,0,0,0,13631614,1283457024],[0,0,0,0,429211816,1283981312]⟩,⟨854769496,[0,0,0,0,13631614,1283457024],[0,0,0,0,408708511,1283981312]⟩,⟨875272801,[0,0,0,0,13631614,1283457024],[0,0,0,0,377264699,1283981312]⟩,⟨906716613,[0,0,0,0,13631614,1283457024],[0,0,0,0,334030873,1283981312]⟩,⟨949950439,[0,0,0,0,13631614,1283457024],[0,0,0,0,277835717,1283981312]⟩,⟨1006145595,[0,0,0,0,13631614,1283457024],[0,0,0,0,231113863,1283981312]⟩]
private def insertLo8 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi8 : List ℕ := [0,0,0,0,231113863,1283981312]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState8 : Saved := eval% run insertState7 insertGroup8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge8 : run insertState7 insertGroup8 = insertState8 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood8 : Exact (referenceRun selectedRef [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo8 insertHi8 insertState8 := by
  have fit : fits insertLo7 insertHi7 insertGroup8=true := by decide +kernel
  have checked := run_exact insertGroup8 selectedRef [730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo7 insertHi7 insertState7 fit insertGood7
  rw [insertEdge8] at checked
  exact checked

private def insertGroup9 : List Step := [⟨1052867449,[0,0,0,0,13631614,1283457024],[0,0,0,0,170445164,1283981312]⟩,⟨1113536148,[0,0,0,0,13631614,1283457024],[0,0,0,0,120052546,1283981312]⟩,⟨1163928766,[0,0,0,0,13631614,1283457024],[0,0,0,0,81150189,1283981312]⟩,⟨1202831123,[0,0,0,0,13631614,1283457024],[0,0,0,0,41280701,1283981312]⟩,⟨1242700611,[0,0,0,0,13631614,1283457024],[0,0,0,0,14155902,1283981312]⟩,⟨1269825410,[0,0,0,0,0,1283457024],[0,0,0,0,0,1283981312]⟩]
private def insertLo9 : List ℕ := [0,0,0,0,0,1283457024]
private def insertHi9 : List ℕ := [0,0,0,0,0,1283981312]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState9 : Saved := eval% run insertState8 insertGroup9
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge9 : run insertState8 insertGroup9 = insertState9 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood9 : Exact (referenceRun selectedRef [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo9 insertHi9 insertState9 := by
  have fit : fits insertLo8 insertHi8 insertGroup9=true := by decide +kernel
  have checked := run_exact insertGroup9 selectedRef [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo8 insertHi8 insertState8 fit insertGood8
  rw [insertEdge9] at checked
  exact checked

private theorem bitViaTerminalSlice (w : Window) (mask a width i : ℕ) (target : Bool)
    (inside : i < width)
    (computed : FourthExchange.GlobalLow.slice w.bits w.offset a width = mask)
    (exactBit : (expanded w).testBit (a+i) = target) :
    mask.testBit i = target := by
  calc
    mask.testBit i = (FourthExchange.GlobalLow.slice w.bits w.offset a width).testBit i :=
      congrArg (fun bits : ℕ => bits.testBit i) computed.symm
    _ = (expanded w).testBit (a+i) :=
      FourthExchange.GlobalLow.bit_slice w.bits w.offset a width i inside
    _ = target := exactBit

private def terminal : Window := row (unpack insertState9) 5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_exact : FourthExchange.GlobalLow.slice terminal.bits terminal.offset 1283457024 524288 = modelMask :=
  by decide +kernel

theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = R86RankSplit.branch 1283981311 2 lowWeights highWeights (1283457024+i) := by
  apply bitViaTerminalSlice terminal modelMask 1283457024 524288 i _ inside mask_exact
  have clipped := insertGood9 5 (by decide) (1283457024+i) (by change 1283457024+i≤1283981311; omega)
    (by change 1283457024≤1283457024+i; omega) (by change 1283457024+i<1283981312; omega)
  have lowOrder : [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] = lowWeights := by decide +kernel
  have highOrder : [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] = highWeights := by decide +kernel
  change (expanded terminal).testBit (1283457024+i) = _ at clipped
  simpa only [selectedRef,shared_reference,lowOrder,highOrder,R86RankSplit.branch] using clipped

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro i inside
  exact HighBand.result i inside
