import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private abbrev ceiling : ℕ := 1284505599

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
private def modelMask : ℕ := 0x60100000000000180200000000020000880002010000100400000000100080000100010400000000000000000000000800000060000000040000000000004000000000108000000000000000000000000080000000000000200000000004008000080000000800000020000002000000210400000000000000000000000008040000002000000010200000008082000000000000000000009040000000000000c0000000100000002000020000060000000080004000018800400044000200000080000000010000201000000000040000000000000000102000010000030000000000000000000000000020000000204000000000000000000000800000200000000000000000800002000001000000040000000040004000000000000010000481400000000180008020010000000000000000000000000000040000000000000000000010001000000000020000000008002040000000008200000000000000000001000001000400000000000000200000000000000000000000004200000002000000000100000000000000010000010000000010000000000000000000000000000000000100000000000000000000200006020020001000000000000002000000040040000000000000400000400001002000000000000000000000020800000004000000110200000030001000800004000020100400000040000008000000000081002000000000000000200000000000200001000002000000002802000100000000000000000000000000000000000020200010000000000400000000500000000000000000000000040000408000002000000000000600000000000000000020000000480020800800000000080000004002010800000180000000000104000000001000004004000000000001008000000000000000002000000000000101000400000000000000000000000000000000000000000000000200000000000000000000000000800000400000000000000800000000004000000001000000000000000000000000002002000000000000000000000000000100000008000002000000000000400000000080000001000000200000000000000000000000000000004000400400000000020000200100000000020001000000000000000142000000000100000100000010000000001000000000000000010000000002102002000202000200000001000012c001040000000000024000000c0080000200001c0280000000000440000100000080000000860040204000000080101400000010400000000000000000000000000400001202000001004000008000204000001080000000002000002000000800000000400000000024000000000000108010000000000001080000000000000000040001000000000000000000800000000000000000002000000000000010000000000000000000000040001000000000000400800100000000000000000000000000000002000000000000200000000002000500000000101000040000000000000008000000002000400000100000080000020000880200000000000000480400000004000200000000000000801000000000108000000000000000000000000052000000001000000000000000400000000000000000000000000000808001000080000004002000000000001000000180200000000000040100004200880012000000000000000000010000000000000000010000000200000000002000000000102200000000000000000000040400000000a00000080000000000400000080000012000000000000040000400800000000002100000000000000000000820200000000000000000000000002000001000000008001000000000000040000000000000840000002008002100020000040008000002000000000000001030090040010000001810000400201000000000000000000200000000002000000000000002040000000000000000000000040080000000100008800040400240082000000000000800000010100000000010000100000000200000000100000100000000008000000000404000080000000000020001000000000000000000000000000042200000000000000000000000000010200400002000000000000000000020000000000000200000000810000000800001000040000200000000800502000020008010000801010000000000000400000008000000000000100000000000000000000000000000000000000000000000200008000000200000000410000000000000100000000000001000000000000000002000000006110100000a00200400000000002000008000000000000000000000000000440400010000000000000000080000002000200010010000001400204002000000800000400000000000000000040044000000000000000200000000000000000008000200000400000000000000000001000000000480000000000100200011041000000000002000000000800000040000000000000000040000000000102400000000000001000002080000480080000000000000000004000200200050000000000800000004000100000080000000000000020000001001000000800042000000010000204006000000002100000000000020008000000000000000020001008080000000000020000041008002400000000000000000000000000000000000000000000000000000000000000081000040000000000008020000000801000100000080000000000000040000000002000000000000104400000000080000000000008000000000400000000000000000000000008010000200040000000004080000000000010000000500002000000000400040000000200000000000020000000000000008201100000000000022881000000000500000000000000000002400000000000000000000000001000000000000101000000000000000200000000000000000008000010800000400000020000000000000040000000800000000000000100420000000000000000000000820000040080000000204020000080200000010000008000000000040000000000000010040000000004100000000000000020000400010000000006000000000800200000000000080000000000000000001008080040000020010010003000010000010440000000000000020000004000000009000808000200000000000000000000022180000000002000000001482000100000200000010000000040000800000000000000000000000800000000000002400010040000420001010008000000000000100000000004000000000001020000000008004000001102000004000002200000001080004240000000000000000000800000000000000000000400a0004000000000010004000000000000000000000000000010000001000000000200000400400201001000604002400000000000049000000000000020008000200004000000010000000000000000002000000402000000000010000000000000000000000002000000400a800000000800000000004000000000210000000000000000000000400000000000001000000000000000000800000002000000001000000020000100000000000000000000000000000800800200000200000000000000000000010000000008000000012000010000000000008000800000000208000000000000000000000000000000000000000000002000000a00000000000000000000040080a40000000200000000a000004001004000000000001000800080000000000000000000000000000000000800000000020088000000000000000040000000000008000000080000000000000000010000000004018000000000000004800100000200000000012040000004800020100000200000000000000000400000004100000001000002040c00004040000001000800000000a20020000000000000000000000020000000000000000000000000000002010000400000000060800222000008000004000000000000000000000020801000000000000003000000000000000002000000200000000000000000000000008000200000000000080000000000000208000000000000000000040008c0000000800000800002020000000002000000200000020000008000002000000000200000000000000000000000200000000400000002000000000000010000000040080000800000000210000000000100000000000002000008000000000000000000000800000000000000000040020000000408000200000000800000000014020000000000420024000000000002010400000800000000000000000000400000c000200000000004000002088010000000400000000000000000000000000000000040000000000000000000800000000100028800000000080020000000000000800000805c0000002000010800000001000004000020000000040020000000000000000000000000000008000000002000002000022000000000000400000020000004000800080004000000000000600004000000000000000000100000000000000020002010800000000000800400000000020200000000000000000000000000000a000000008000000010000000000000080000a000040200002000000000000000000100100040000020000040020001101000000000000000000000000000000008000000000000000002400000080000000000090802000000000010001000000048000080000060000000000400080000000080000000000004000000000000000000001000000000000010000000001000001000000000000000000001000000820000000000008800000000000020000000200004200400000002000000000030001000100040000004000000a03000000000040040000000004000200000000000400000000080000000000040200000000000002000040000004000000008000800000001000000100000000000000000000000048100000000012002000000000000000020000000000000000000002000000410200000200000200000010802000000000000080000040010040800200002000000000800000000000100001000100003000000000000400000104040010000400000000000008200001a00001002040000000204200000010020800000000000102000800000000000000040000000000400020000060001000000004200000800480000010000000000000000010000000000000004001010910000000890800000010000000000000000000000000040000400001004100000000000000000000000280000000084000000000000002000000000000001000000010002000100008000000020000000000000408000000021000000000408000000001000060000000000004000000000200000180000000000080000000100020000000000000400000000000000000000000200000000000000000010200000000000000001001000000000400000000000001000040000000000008000000000104000000100000000040000000000100040000100020000820000000020020004000800000010400100000400002000000000000010020000008000040000020000008000000000000800000005040000000000000000000000008000000048000000002000082000000004000008000002000008000000100002000040000100000000400401010040000200001010000010101000000000080000100400002000000820004000000002000000000000400000001000000000100001000000000000004000001000000800100000000000000000000040004000000900000000000000800000000000000008000000080000000024010000000200000000800000000000020620002000000000040000100000000000000002020002400000000400001000100000000000000000000000001000000000000000000000000000000000020080000000800000000000000010000022010000000020000100000000080000080000000000000000020001000000000000000010000020018000020000000100000800000000001000000000010000000000000000100000000010000000000000014000000000000000000000082102000000000000000000000200000000000000008002008000000800000000000000000020000008040010000000000080000000008000000800000004000000000000000808000000000040002004001040040800000000000000000000000000000000000000800000400000000000000000010044080100010800002a000000002004400000400000010000000104006200000000800000200080000000000000000000080000000000480000840000000200000010000040010000000000000000402000000000020001010000000000000000040000000000010020000020001020800000000000080000100000000200002200000000000000010010000000000000100800020100040000200000000000000000002000000000000020000000000880000040000000200000000000000000008000000000000008000000200000008020000000000004001000090000001000000000000000200000000000000000004002000000000000000000000000000000000000000000000004040000008000c200000000100024000000800000008100400000000000000000000200000000001004000000000000000000000000000010080003000010000000004000000008000040000020000000000000000000000000000000000008000000200000000000080004000000000000010000000000000000010100810000000400000000000008000000000000000000000000000080000000000000000000000001000000000000000808180018002000000000100000010800000000080002080000002000000000028000020002000120000004000005000220000002000004044000000000100014000000000000042000000000808110000010020002000008000000008200000080001000000004000002001000000208000000000000000000000000000000000000000040441000000080000004004200000000c000000000000000000000400000000100000000000010080000400000000040200008010000000000040000000000000000000420000080002000000800040000000008000000020008604000000000400000082000200000002040000000000040000000000000000000000000400010080000000200000004200000000000000410080000a80040000000000000000000000000000200800804000000008004080040000804000020100004080012130000000000000000002000000000310000000040b0001000000000008003000080000020400002010004000000000400a0000000000000080000000000000002004012504000900a0000040000100000008800000010000000000000000800000000000000000000000000044001001000000000200000000c0400000010000800000000840020000000000000000000000000004000000000020001000000100400010010000001000040800000200108200002000020020000000000000040000000000000000000000000000000002000080010001000000000040000000000008000000000400402000000400400000000000004000008000044000001080000000200000000000800000000044101000000000000400000000000002000008200000000000000000000000040000000000000800400000000020000000000000000000000000020000000008000040000000000010000010000080008000000002000000000020000010008000400000000810800040000000080000000081000010020000080800030000000000008100000000000220080050000804000008000040004000000000101100800004022002040000000000000000a000040000000000000800808000000040000010000000040000040000000000008000000000000004000000000000010000000000402000800000040000080000100000040800400000000000000000000002000102000000800000040020008004000000010000000000a000000001000200000000000000100000000001008001000010000080000000000000000000000000000001000005000000000020000040000000000000000000001000000000202000004000000000000082000000004000000000000000000000000000000020000200000000000000000200010000000000800000000000000020000000000000000000000000001800000200a0000000200400000000002000000000000000000000000800000800040000000100000080000000000040020000000000000208000008800000000200004000000200000400000000100000000000000000200000000000000000100080000020000000000000200800040000000200008000000000200002400000000000000000000004000100020000000000008000000000001208000000020401000000000001000010000000024000000000000010000000001000000002000100000000000020080000102001000000000000000000000200000000000000000000000480000000008004000000000000000000000000000000100080000000002000000008040000000000000000000008000000020000000000000000000000000000000000000000000000800080000040000000000000000000000000420002400000440001000008000000000000000000010000000000000000008040020000100000040000020400100080100000008000000001000000041808000000200000000000000000000000000000000000080000100000004000000000004000000001300000200200000000000000000000000000000000000000000000010000000000080000002000000000000020010000000010100000000000000000400400000000008000000001000000000000000004400000000000200200200000000000080800000200100180420000020000000001000100400088001000000040000000000000000000000000000000000000020000002001200000000000000002001000000000004000000000800000040000000000048000018000000200008000000020000000000000000000000010000000800000000002000c000000000200000000000100104090000000000000000005001000000110800000000400000000000000000000000002040000000001000400000000000000000000060000000000010000000000000000000002400000001040800020000000c2000000008800010002080000000000000000004000000008000000000000008000000010000000000000000c0800080000000000000000000000000000002000000000000000002000000000000002000000000200000000000000000000000000000010001000800040000020000000000000040000000000000000c002000000000200000400000002000140104000001000002500000100001000048000000104000000060000800100000000000040100100000000004000400000100000000000000000004000000000040000000400000000000000000000002000000000000000000000000000000400000000000000000000000000000000000000000100000002000000000022400000000008000000010000000002000000000010800000000501000000000000000010000010040000000000408000000000120010008100000040008000008000000000000000000000000000800000000000000000000000000000000000000000401800100002000000000000000000000000000000000000040061000000500080018000000001280800000000040800040000000000000004002200000000000020900000000000100008008400000000000080000001000040000800004000000100000800040004000002008000000000080000000000000040000000000000000c000000008000000200000000008000000000000000000000000000004004002000000c01000000020000000000000200000000000100000000000000000000000000400000000200000080400000000009001002000000000002000020800000000000000000000000020000000000000000000004808000000000000000000000000001000010000000600000000100000000001000000800000000000000000000018000000802000100000000010000000800000000000000000080000002400000000002000000200000200000000000000000200008080000001000000000000000000000000000008000004000001400400000000004000300009000800026000000000000000000000840000000000040040102008000000000048c00004000000000000020000008000000440120000000000000000000000000400000000000200a0100040010000802000000000000000000000000000000000000048000000001000002000000044000000000080000004000300000480004010000000200030000000000082000000000080000000000004000000001000000000000000000000000000000000000000010002000000080000000000400000000000004004080200040804000004000080000000000008000040c0000000000000040800080200000000000004080110000008000001000000000004002000100000010040040000008000000000000400040000000100010c00100008000000000000000000001100000000000000000000000000000080000000010000000020203000800000400003040402000010000004000020000100020000010000000000000044000020000008000020000000000408000080000040000000000080000000000000000080000040000800000000000000000000000000000021010000000000000000000800041000000180010000004000001000008004000000000000008000000000010000a0000010004001008008000010010020000000080000000020000000000000000000000000200000000400000100000000200000000001000000000000000000000002040000002100000000800000000000100200000050000000000040002000000000000000000001000000000012200000001008440000000010000000000222100004000000000000421400000080005004000000800010800801080002000080008000000008000080000000000020000000001004000004000001000001000000100000000800000000000001000000000002000000000000001000008000000000000000002000000240000000000000000000000000000000000000000000044000000202000000000000011080000010000000010000a0028000000000000000000000000090001108000000800000000040000000000000020000000000000000100000000000020480200000000000002000000000000010000000000000000000002000001000000200040000000000400000000000000001000100800804002000000000000000008000001000008000000000000000000100000000400050000000080000200000080000200080040010020000000002000000000000202000000200000000000000010000010008000000104000000000400000840080000010000000000000010000004208004000000000000000000020040000000000003000080000006000080040000200000000000000000000000000008080000000000080000000000040000900000000008000000000800000000400000400000200000030000000100000000000006000000000000002000000042000001000000000000800040040000000000000000000800400000000000000000000000000000001000000000000008000400000000000000000001000000006280000002000000000030000000000000000000000000100000000000100000000000000401000000000082000000000000000000000000000000000000000000000020080000000000000084000000010000000001010000000000000000000800200000000180000000000080000000000000000000280000008000000000004000000000000000000000000440002000000000040000000000000000020000000400000000040000001000000000000000020040005001000000000000000000000000000000000800000000008000000002000002001002008000020004001000000400101004400000800000040000010000000000000008480000000000000086000000008000008000000000000008000000000000000010000004000000004000000000000008410009000000002000000000008000000010000020010200000005000000400000000200000018000000080040000002000000000000000800004000004082000000000010400000001000000000000800100000028000100000000001000000040000020000400002000004000000000800000000020000000020024100000040000001000000000000000000080000000400000000000002000000000000009000000100001000010020000100000100000000000000010001800000001000000000800020010000000000000000000000000000000000004010080800020000004004000000080000000000001000002000000000000808000000020080000000000000000000000000000000200840001002000000000004808040000000000000080000100010000040020000000000008000000000000000000000004004000000000000500004000002000000000002001000000000010000000000000040000008000000000010200000000000000000000000000000000000006000098000000000000000000404020400020000086000200000000200220020000000001000000000400000040000240102000000000001000004000000000204000400000000020101000020080000200000080000000000090000000000001000000000000000000000000000008004000000000000800000100004000080084000000002000000000000000000000000000800000000000000010000400000800000000400000000000003000000000410400000000040050800000000000080000000000010000104400000000000000000000001000000100000000000820000000000004000000020200204000000000000000000000000001000000000040204400000000000000040000001900000000020000001000000000080000001000000000000001800000000000000408004010008000040502000000404000240000000000000002800004002000008080000240000000000000000200000000504100040008000010000007040000084000010140800800102020080200000000080000804000000000100000000088c200000000000400802000401000100200000080002200800000000100400002004100000008800800080000000000000080000000000000400002004000204000000000002000000040000004000000000200080a00004200000000801000000a0018000000000000000000210000400000002000080020000000000000202000a00000000000000008000100000004020804000000004000000200001000000040000a2008800000000000000000000000000000000008000010000000000000000000000001200010040000000000400020008000000000002000000000000000000000008000000000000000800080040000000000000000080208000000000000000000421000082040000000001000000800004000000000000000000000000000000000020000820002000010040080000000000000080000000000000000100008044004000000000000000000000400000000000008000001408005000000001000000000000020001000000000000000408110000000000020000000000010000008000000000000000010000000000000080000001000010008000800000000000000000000018000800000010000000000000000000000000008000000000010000800200080000000402001000800000000004000400800000000002000000000000000000000000480000000100000000011000000000000000000000000000000000000002000000000022000000042000008000000004008000008000000000000c040400001000040000000081008000000108408000000001000000000000000000020080000000001414200400000000010000040800002000000802000000000300408000000800000000002000000000000000080000000200004000002008000102000000200000000000400000000002001000000000000000000401000028000000020020000048000001200c000000400400000004000000044000000000080000000000002000000000800000000020000000000000000000000000000000000000200008000000000000000000000000008000040001004800000000040100000020010000000000021010000600000000000000000000000008000c0000000000000020000000000020000008000004001000000000000000000000001000200108080000820000000000000000004000000001000000000841040000000000000000010000000a000000000000000000000080000008000008800220030000800000004008000020000011000020040082100000100100000000000020000000000000000000000004000000000004000000000000404000000000000800000000040000000000000000000000080000000008008000080000000040800040000200000001001000000000004000000000020088000000000000000000040000000004000000008000000000000008004000000000000010000400000402000100000000000100000000000002000800000400000000000000000000008000000000000000000000000040000000000000000000000c000400020000000000000001000080000000002000000001000000000000000020000004000008000040810040000000000000000040000040020000000000000000000001000000100001000100000a000000000801000004000000000000008000000000000811000204080000000000000000000004000000200000000000001000200800020000000012001010004100480000000400000020000000410000000000000000000004100400000000000000000000008000000001000800000000000600000000000000000000000004000000000000280008000000000200000000000000000000000000000000000000000001010004200000000000080000080000000000020000001400000000000000000000000000004001000000400400000000000000000000008000000000080000040000000000001000000004000280000000000000000000000400120000010000840100000000200000001000000000000000000100010000008028001000000000100000000008000000000000100400000000000004000000000000010004400000002008080000000010000000000000002000000001000000000000100000108000000000000012000000000000000000040000000002000000000000000082400000004040000000010040000001000000000000000000020001005001002000000004000000000000802000100220000000002000000000000000000000000000000000000c00000000100000240001000000000080800000200800000800000200000000000000000000000000000000000400000100000000000000000800000000000000000001000000040000100000000000000000010020000000100000000002000000000000600000000000080808001000100104008010002100000000000000000020000008000000804000020000000000000000100010000001000000000000000000200010000004000004000000000000000000000000040000000004000000010000400000000000000000000000000000000000000000002010400020000000000000000000000000002000081000000200802021000080000000004000000000000800000088000000000000000002000000000000000000002000020003010000020000000000020000100000000000010000000000000004000080000004000000000000201000000000000000000802040008000000000000000000000100000010000800000001000000002008000001009100000060003a00000000010000000001002000000000200000000088000008000000000010000080800000000010000800000000000800000010004000000002000020200002000081000000000080000000000000040000000000200000000000001000000100000004002000100000802000000000000000000000000000000000000100000000000000000000002010400000000000000020000000210000000000000000010000000000000000000040000000000000000000000000000010000000000100001000400000000000000386000000000040000000002004001000000000000001000040080000040100008000004000000400400000400400400020000014020008001000000088001000000010000008000000100000000000000000000000000000000000000000002000000100000000000020000000000000000000000000800000000000400080100408000010080000002220000000100000000000040000010101020000000014010000000000000000000088014000000000212000000810060080000002000001200000400800020000010000880000000003801000000200000010000000000001040000000400000400000000000080000200588800002000400000000000000000c800a0000000020000000000000800020000000000000000000000000000001800000000000000000000000000000800000000001000000200000004000100000040000001800400000000000000000200000080000000000010000400000000000000000018000040000000080000000000000000000000000010000000000000000000000000000200024000000000000100000004000002000000000040000000000000000000400000000000000100000001000000000010018000000400000000000000000000000020000000000440000000000410220001000000000009000108001000200000000002000080000000000000040000204001000004000000000000008000100080040000000000800100004000200820000080840806001000000c0040000000008000000a0000000000000001004c0040010000010000000040440001400000040000000000004000081000800000040200000000000040000200000000000000802000000000100000000000000000040200000004400002040100000000010002800000400080004000000400000008000000000000000000000000004000000000000000000008004281001004000000000000000000000000080004000000081000000000000000000200000000000440000000080000000000000000000000000000040000000208001100000000001000000000000088002000000000090010000000100000000000004120008800000400008300008020081000400040000000000008000400008000000000200000000001000800000080100108000000060000000002000000400000002000000000400100000004000000081000000000010000000000020080000000000000004000001200000084000080080008004000804000000200000000000000000000100008000000800410004080080080000000200000040510000000000000220004000802000310000000000002020000040004002100000008000000000090c000000000000018000000001006800000004000000000010000000000000000108000004000000080080000240200000004001021000004200000000000400090000000102402000000000411100010002000000000000800001000000000401000000024200000800000000000000000000000000000000000000000808810400100004000400000400000000001080000000000000000000000800020000000000000000000020000000002020200000000000804000080000000000100000004000000000000000000008000820000002004001000020408000000000001000010000200000000001080000220000000020000000000000000000200000000000200008000800408100000000000002000000000200008040002000000000000000000000000000000088000000100000000000000100000090000000400000001000000000800000000400000004000000000000000401000040100000000080000400000000000000020000000000000000000000004004000080000000000000000000010000040020010800802000004080000000040000000000000100008000400020002480000000080004400000000000000000081410000000000810000000200010000000000800000000000100008000000000020000808200000000010020000000000004000000000040004000000000000000000000000000000000000000000080000040000002042100000008048400000000801000000000000010000100000000000000000800000000080000000020000010000000001000000000000010000000000000000000000000200400a00000001000000000000000000080000000000000008100000000000000000200010001400040000000000200000004000000104000000000000800000000080000004000400000020000010000400040000000000004000000000000000000000000000000080004004010000000200500000000004000000200000040000000000064020100000000100000000021020100001000000000000000010000210000008000000000084000000080000802011000000002100000008000800000000080000000000010000800000000000040000400000000000080000000000002008400002810200000080002000000042200400200000004000000000400c8000004000000000010000000000000000000080000000000002000000100e0000800000000000000000000022040000000000004000000000000000040000000000000000001000000000000000100000000004000000010420000000000000000000000800000000000001080204440000000000000000801000000000000000000000010002000000001000000040000000000000000000002000200000000008000020001000020020000000004000010000840000000000000004000000000000000000040000080000000000000020000000000100080000800000010000000000000000000800000100000000000000000000000000002088000210004000001000000080000000000008000000400000000000040200020000000000000044000000000000000040020000000000010000000000000000004800000200000000000000500000100000000000000000000001000000000400000100000000000000000040000000080102000000010011000000010000000000800000000000000000000100000000020100000000003000000080400001000000800010008000000000000000000000000000008000040000000008000004000208000000000400000080000400000000080000000000800100400040001001000040000000000000000020000000002200000400000000000081000000000001200000000000000000000012000800000000008000000200000044000020001001000000002000800000000000000100000000080000000000000000220000010010000000000020000000080000000800000000000000000100010002000000000000000000000400000000000000000000001040000000000000000000000000000000800000000000000202100000000000000010c0000002000042000000000000021020000100000500000000000000000000000020000000040400000000040000000010000210000000000000800000200000000000800000001000000004000800010009000080000000009000041c02200008004000000000000000004002000000808000000000000000000080000200000000000003000000008000000010000000000000000000004021000000020000000000088100100000080000000000000008040800000000000000000008400410011000000000000200008000200000804822000000000020020000000008000000000004024000000000404000000000100000000000100100000000400000000001000000000200030000000000801000000100100000004000000002000000000000200010100000040000041000400000008000000000000000000020000000000000000000400000100400040000000000000008000000000050000000000000000800000020000000000200408000c0008000000010000001000000000000240080000010440000000000000000000000000000000004000008000010000000000000800000000000028000000010000001000800000100040000000000000000000008000001020000000000000e000000400000422000008000004008000000020000000000000000080000000010000040000400000800000000200080000000000400200000000000004000000000000080040004001004808000000080000000000000000000000008400000000020000100000000080000000000010000000000000800090050000000000000002000000040000001000002000010400000012000000100000100000000000000000000000000000000004000000000000000000000000000000000000000002000201000000020000040000004000000000000000000000000008000000004020000000000400000000000000000030000000020000020000000002020000000000008804000000101080000000200000000000000000040000000000000200000000800008000400100008000040000000100000002000000080000002000000000000000048000004000000800080000000800004020002000000000000000000004000000000000030000000202002000090000000004000000000001000000000000000000000000000100000000000800000002000000020100000100000000004000000010000011000000004000000000000000204000001006000800008000020000000000000000001000001400000400000008100000000108100001800000002000204000000800000800000000000002000040008000000000500000001008000000002000000000800000040010100000100010000108000000000000000000000200008000000000000004000000408100000000080080000405100800000804000000000600011000000080003000040000010100000000000000000400000000008680840000000000002000000000022408000800000000000040000002000000004010000000000000040000000000040000000800020000000080000180000400004010000010000000400000020002000000000000400200000000080000000000000000800002000000000201080000200000100c0000000000040000000000000000000000400000000000000008000000000000004004000000000000000100001020000000008000000000000000000000100000000000000000000000000000000000008400000080000800000000000000000000000000000000000040010008001000080008800000000020000000041001000000000000010000000000000000200040000040000000000000000400000100000000008002000000000200000001000000100000800004002080000000004100008400400000044000000010000004000200000000020008000000001000000000004000000000400000000000000000001010000000000100000000000408220000000000004000000a000000000000000000000000000000000008401010000000081000000000000001000000800000000000000200000000000002040002000000000000000000001000100c00008000001200040040000000000000000000010008000000100800000000000000000000000000000000000100060040008000000000000020000000001200180000000000000081000000000000010000020000000010000000000000000002001000002000100000000004000000000000000000000001020000000014004001400000000000048001000000000000800010000004000000000000000000080000020000040000000000020000000000004000000200000000000000002000800080000100000000000102810800000000001000000000000028000000000000000000000000000808000000000000010000008000000800001002000000000000000000000000000000100000000000000000000000000000000030000000000000200080000000000000004000100000020800000004000000000000000000000000000001000000000000000000000000080000020000000000400000000000000000000000040020080000000004004080000200080000000080000000000004009000400000200000000000000002000040000000000200000000002000000008000008100000801c010000000000000008400100002000000400020400000008000800420000200000000000040000000000000001009000c0000000000000000000000102000000000002020000000000000800400000000000000100000048000000040404000000100000000000020080000000804001000000000000000100000000004000080012000009200000032000400004000000000000010400040000000000008000008100000020000000000004000000000020000020000000004000000040000000000000000400000000000000300000000000000000000000040000000000000000800080000800000100000000000020800000000000802000000000005000000200000100008000000000000806408000000000000000180000000000001000800000000000400000120100800000110000000000002000000400000000000040008000000000000800000000000000000000000040000000000006000010000200000000000000000010000000000400000000800040000000000000000204000200200000800000200000020000020408000000000001000080000020200080020002002800000000010400000000001000080001000100018000000000001000000004000000000000000000048000000000001000001000000000000044000000000000000020000000000800040004000000000002020001802000000000100000000000400008000000000080004000000100000000001000000020c00000000040002000000000000002000000000000008000000000001000000000000001000400000000000100000000000000000020000000000000009010200600800000004000000400000004000800000000240208000000000000000000000000000000000000000000000000000000000000020001000080004000000000000042000000000000000020400400000000060004008001000000000000400000b000040a000000000400000820080000082000000000000000000000000000284400800000004810000408000102000000000880040000040840080200000000001001000000000000000010008000000000030000000000000000000000080080000008000000000000000000000008000010000200030000000000004000000000008000010008000000000c480000000000000000000000000800000000000000000020000000000000000001000040000000000028800001000004000000000000000000000000008400000000000000100040080400000000040000000048000004000000004020000800090005000000000000000000000000000000000000000000000080000000000000000000000000014000004000000200001200000000080200000000002000000080080000000000000010030000000800000010020000040000000000000200000008008202000000004000000000000000000000000000006200000000102080001000040000000000000100000000002202800000000000000000001000000014000000000040000200040000000040000040000000100100000000000000000000000000400002002102800000000000000020000000000400000004000040000000040000000002000000000008000001000000000008000000020000020200000008000c000400000000000000000000040200000200010000000000802000000000000000020000000040000002000000040400000004044000000000008024202008000000000000000000080000000018200000020000000020000000000400004000000020000002000000010000000000000000000042000010000000001000000008101000000080000004020000000000820000200000000000000000220020000000000000000000000000000008018004000000000000000401040000000000000000000400004000000000000804000000011000080000040000000800000000000180602040000000000000000000a08000000000000400000000000002002000000000000020104000000004100004400288010008000200002001000000000002000000020000000c00000000000040000000000800000000000000400000000000000120000000100000010000000000020040000002000001000001000000000008000190000080002000000100000060000000800000000001000000000000000008024000080000000010800c000000000000002010000008000100000000000000000000000000090400040000001880004110008004000000080080000200000010000000020884000010000000020400000000000000000000000000005000800011000000000008040000000000000020000020c00000000882000000000000208001000080001000000000000010020000000000000200000000000020010000000224000000008040000001800400008000008010600200000000000000008000400040000000000020100000008000000a80000000000000000000000000000028000400000800000000000000000004000000000002000000088280000040001000020003000000800000010001000000000180004020040000800000100100008100000020000020000000000008008000000000000000100000000000000000000008004200080800000020000000020020008000000000000000064080080000008001000000000000400000100000000120000000000000011000000801000000000502000000000000000000000000000400000080a00000000040042000000002000400000000000000100040010000000000008000000000000001200000008000020020000000020000002000000004000008000000070080000000002011000080400000040c0010000000820000040000000040000010008011000000000000000000000000000000000000000000201000000000040100008000000000000800000200000208100000000000800000000000102000000800000404400000000000000120000000000000028000000040800804000000100008000000400001080000000000000010000000000010040000001400408000001000000000000010000000000020080000000044010000000044040000000000000000000400000000000200000000040000000000080000000400000040002000008000004000000200002000000000000000008000000000001200000022000000000000004000009000000000000000020000001100000004000000000004000000000000000000000000000000010004010002000001080040000000000200010041000404000000000000200000001000020000010000000000000000000000004000008000000000000000000100000000040008000000000000410000200410000000000010000001000000000000000020110000000000040000100000000000040000000000000000000000000000000004000000000000000000000000000000000000004000000000000001001000100000000002000000100000100000000008000041000000000408000200400000002004000000502000000000000000000000000000020010000200000000080000c040001000001002001000002000000008000000c000000100000000028000002000004000a000000000200000000000000100000000000000000000102000040000002000000040020000004000000030011000010000004800800020000400080000000000000000020000000000000002000080000000000008008000000010000000000000050000000000209000000000000080000000018000000001000000a20000020100020000100000100800000010018400001000000000240000510200000000800000000000000000000041000200002001010400000810000000004000000000000000000000000004000000000200000024040408000000800000200001001000000004280000000040000000040000000010a100004000000000000080000000400000000420000000000200200000002200000000001000000000000000001000000001020200000000000000040000800000208000000000000800000000000000000000000000200000400000004000040000000000020000000100000410000020000040000000000000081000000000800000000408002000000000000040000000840040000000200000000000800000004000000000200000000002014000000000088000000000000010010000000000000000004040000000000000000080010030000000000000000010008000000001000000000002000002001000400000000400040000000044401000000000100000000000001000030100004004800000040800800100008000401020008040004000800400020400018000000800000000200400000000000000000002000000802000028c00404000001004000020000040000000000010000000000001001000080004004000040000000800000000004000000002018020800200040000000000108004000000000000000080200000002000000001000000000000000000000000200080000000000008000000002200000000010200000000020000000000000001000001040000000000040000840000000000000000000000661000000200000000000008000202000500080000000008008000808088000000004000200000020000000400000000008000800020000000000000000000008000001000000400000000000000010000105000000000200000000000000000040000000010000004000108240000000200800400000000080800000002800000040020001000800000000000000000000100008124000900a0100000020009000400000001024080000000000808000000200002020000001010004000200000008200200000400000000200080000100004100000040000008000004000200000000040000000000000000002400002000002000000000000000000000004000040000000002400000220400080000000000010000000000010080000008408000080000000000208400000000100800000000000100001000008200080000000000810000000020100000000001004800000080800084000000002000404000000408000000000104001200000000000000000000080042800101008000000000000000010000000c0840000000008880020000000000000050000000800241000000000000000001000000002000000000000c0010000000000000000000000400002004000000000000000000000000d080000002c0048020000000080004000002000002000040000020008220800800100002000004002000020000280008000000001040000000000082800000000000000001000000800000000000080000a2000000000000208000000000041080080000090000001000000000008000400008001000000000002000000000004002000020000088010004000000000000080000000000000000000040014000002800000004200000000000000000000009120000000000000000000001000040c000000040000000002008000200000401000008100008100000010000008000000020000200000204400228020000000000080000001040020000000800000000010040000c000000100000000080000c0000000000008000000000000000000008000000801000000000000000000000000000020000000000000000000000000000a0000408100000200000000400040000200000000000120800020000008000000400000282000800000000000000030002001000008000000a00000000000101000000080000000000000000000100000000000000000000000000000000010000000000000800020200002000000000000000000000000001000000000000002000100000001400000800000000000000000000000000402000000000000281201000000c000000000208000000000808a04000000000000440041480400000002087200000000000a000000000000028c8000000000004000000000080002000100000000000000000000000004000800000000010000000000002000000000000000004000200010000800020043040040000000000000000002000008008000030100000000080000000000000000000000000000040002002200000400282000020000000200000100000040000000000000400200000000024200402000400000000000800040040000400000000010004000000002200200000000088a00044000001004800000008000000004002008000000000401000000420000004000000000c0000002000401000000000000000010000000000000000000000000000200000000002000001000140000000000000000000020000000000000080000800000020010000000200000084000300200000000000000000000080000000014000000000000040000000000088220000000002000000000008000000000000000000100000040000000000000000000000000400000001000000002010000000012000201000100000000800000000000000000000000000000000001000100000000200000001002001020080008000000100100000001100220000000000000000000000901800004000000020000401000000400000002080000004000000000800010100100100040000008100000000010000000001040000080000410000000404001000100004002a0001000060800002004420010040000004020000000000020000000000010000000400000000000001000001100000200002000000000000000000000000000000001000000000000000080000040002800008000010000000800000000000000000010000000010400000000000000904800004080000000000000004000000002000000200000000000002800000000004100000002800000000080000000100000000000006080100000200200000008000100000002202000000200001000041000180000000004000000000000000200100000000200000000000000004000000000100002000000004000020000040040100000080000008401090000000080020008008c0000000000880002018000000000000200400000400000000040000000002000100040020804000000040000000000000000000000000000000000000400000000000000000000000000040000800044000000000000020000000000000000000000800000004010000000010000400002200000000000a80000008000010000041200000000000000840000000080010000000000000000000000402000200000000040000000040000000208000000000000020008004020004000000000800000000001000000000000000000000000000208000002000201000000200080010800000040000000000640000038000000000000004000208120000800008000400000000000080000400080000000000020000000000000100000000000000010040000000400414080000000004000001010200000000002000020000000000002000000000000000000010000002000004004013000000000000004200000020000c0301000810000000000001000280100080000001800000000000100000110040000000000401000000000080000204000000000000000000020000806000001000000000000000000000000804404000010000001000000100010000000018000080000000000000000000020000000000090000100080000000000000000002040400000000000000000000000000010000000000000008000041000400020000000080000000000000000000008000800000000000004000000c00800000022000600040400000000000080100000000024022400000000800248000000000001000000800000008002000000000000100000000008030000000000000080000800000012040020030001040000000000000000008000004000000000000000010010002010000000080800040020080000008000010000000000001000000000000004000000000004000000000000000000000000000000000000000020200000000000000000000000000240002000000000000000000040000200000000000008000000000c020000000002400000000000200000000050000021000000000260000000080000000000000000000000000000800080010080000000000400000500000000400000000000040000000000000000010000008804800000100400000000000008008010010002000000002808100008000000000440010002000000000100000000020000000240000080200000000000a02000800000044000001000000000000000000000000000000100000000000000020200c000000400800000000040000f0002000080000000000000000000000000000000000000080800001000001000040000020000600000000000000002010000000000100000080000004000800000004000240000000200004020000000000000004000000000000000000000000000000020000000000000002009800000100000040000020001000000010000000000004430000040008000000000020200000000000100000020000000000000201000000008000800000200000100000001040000000000200000000020800000080004002000000000600400000000000000000000000400010020000000000080840000200000000004000000020002000000000000000020000000000000000000000400000200000000000000000000028000000c0002000010000020010000000000000000401000000000000080800000010000c00000200000000002000080000001000000000000000100000001200000080080000000000004001011000000000240000000000000800000000000000800000000201004000000200000000000000000000000000000010000000000000101004000000200400000403020080000008000000000000000000000040400000008088008000000000008001000000800000000000080000020000000000042000000000200100000000000021000000000040000008000000100000400000020100008800000200400400000000080040000000002000000000001000000100004080000000000000800000000000000000000000000000000000001000000800000020000000081000000000000000001000002000020008000200000020000000000008000000020200000200000000000000800000804000000000100080000000002808100000000000000420000800080084100100400002080000040020000000000200000001040084020000010000800000000000000000022000000000400001020000000010040800000000040000002020009400000800202000000040000000000004000000000002000210000002028000000182000000000000c0000000000008000020100000000000000000000000000202000002040006020000000100800000200020000000000000001000000000000408000000000000001000000c000100000010000040200400000000804000000010000000000120000a0000000800000000000000000000000000000000000000040481000000000000004000000000010800000000000030000000000008902108000000000000010000000000000008000400300000000400000000008000000000000000000000002020000000100002082000200000002000000800000000000100008188008000001000000000000000400000400000001000000000400000000100800000000000000000000000000000001000240000040000000004000080100000482000000000000000000010000002020100001000100000080430000000000002000000000088000001000000000000000000000000000001000004050200000100021000000000000000000108010200800080010040000018000000000080002000020000800020000000080000000000000000000001000080100000010000000000c0008000020800000804000000000000000004200001000000000900000100000021000000000000100000000000000100000020000000000000480000000002000200000000000140000000000000011100000000020040000000000009000800000001000000000000800000040000000000000020200000000200000000000000000000004400000000100000000008020000000000080000200000008000000000000000400002010000000200000000000000000000100000000000000008000000020000000000000000000000000000000000000000000000001004000000004000101404000200010000000000200080000048000000000000020000002000000000080040000000000000000000000000000000030010204400000080041800400000008000000048000000000000000000000000a600000000000000000000010000000000000000008008000000000000802000000440040000402808000002000400220088000800124000009000000000008002000000000080000000000002000000000080003020000000200010000020240000040000000002000100000000000424004000001000004000000000000000040000800000088000000000000000004000002000100080004000001000080000000000010000000000000001000000000000000100400000010000005000000000000000000000000000000000000002000000020000008004000000000010081004000000000020000000000000202004800420000004000000040101000000020000400000000000000180000000400000008000000000000000000020000000000000000400000000000100000004010000020000032000000002002400000c00000200000004000200000000000000000080000000100100408000002000810040000400000000000000000000002000000000088001000080001208020020808064020080004410004010008000000100000001000000000000014000100004010804000000000000000000008000000000000000000002000000000004400008000000021100000400008000000000000000200000000000000000000020200000000020000000400000000000000000000000000000800004010008000000000044002000000008000010200000200001100000000000100000000000000004400000200000000046000000000002002400000001000000080000000101000000000000000008800000012000000100000000000440000000000000100000000080c200010000000400000000080000004000000000000000200000000000001000420040000000000800000200000000000000000400000000010000000000800040000000400000002000001000048004000200800000080000000000000000000000002000000000000400000400002001000000000000000000000402080000000000000008040800000000008020000000000000000000010000000000800000000001000000000000000000000000040000080000800000000000000000000000000000200500000000080000000000000000000000000000200000000000000800000000000000208080000020200000000000000000000000000000000010000420000000000080040200000008008100001000000000100014000000000200000000000500000800000000010000020020000400001000000000000000000000000000040008000080000011000000000000040000008000008008000004100000000000000000000000000000000000000000080000400000040000000000020002000000001080000040000000000000000200001000400000000400000020000080000000000000000c0000000040000028810101000000100000000200000000008000000808000009000000000000400000000000000000000000000000000040000400000000000000000000000000000400000000044000002000000000002000000001000100c0000000000000000600091100000000000208000800040400000000000000000010000100000000000000000000000040040800000104020000000000002800000000000801400000000000020800000002000900040800000000000002080000000000000000000000000200000841800001000010000200000040000800004800900000000000020000000000000000000200000000000000004000000000000000000402000000000010080020000020000000000000008400000000000000000000000200200000001000001000000080010000000000004012020000000400000800000048004000008000040000000002000100100400000024000000000000000000000000000000000000000000400000021000000000000000000400000000000000000020000008000800000200000000000000000000002000100000000000000000000820000000000000000008000000000000040000000000011000002008000404000000000000000000000000000000000010000400080100000000000000080000000000000002000010800000000000200000000008000a0002000000010004004000048000000040001200200000000000000000000000000000000000000400000000008000000020000800000000000400000000040000000208000010000002000000000000000000000000000000010000000200000000400000000000008000000000400000002000200100000000020020000000000000100002200800000000000001c00000000000004000201000000880000000100800001000000084000000010000000000000000000000400800000000002000000200000000100000280000000000000000000000080000000000002000000020020000000000000000000000000000000000000000000000000800000000000000000000000000000040000000000000400000022000000000000000000001000400000040000000020000008000000000004300000000400020000000001000000000000000000000020000000008008000000000000001000004000000000000000000100000000000400800040100000000110000000000002000001000000000200200000000000000800010000000000000000000240000100000000000000000000002108002000000000020208000000000010000000000a000004000000000000800001000020041060100000000600102000000000022000000000000008000004100001100000000400040000000000000000000010400200000000000400000000000000080000020000000000100240000008000000004000000000000000000000008000000000000000000000002000000000000020002000081020000000000000004001000000000220000000000010040000000000000821000000010100081000000000001004000000000000000000000000002000000041000000240800000000000004000042200000000000000200180002400000010000000000000000002000000000000200000000000000000010040800000000100000000200000000000000000004004000000000002000000000000040010810020000000000000402020008000000040000000000000000000900000002008000040000000000080000000000800200000000084010004000000001000000000002000004211100000000000000000800000000000400a0000100000000000001800000000001000000000000200000000000000000000000400080000000002000000000000000000400800200200000400010000000000420000000004000000800000000000000000000000000000000080001200000000010000040000000000000000000000000000200000000408000200200402000000000400000000000000884000000000000000000000000000100002000000020000c000000000040000000000000022000044000000000000000000900004000000004100000000000005000002001000000000000000000000000000201000000000000000041400200000000000000000004000000000000000000000008000000000000008040000000001000020100004000000000000000000000200000000000028000000c0000000000002000000000800000000010001000000000000000000000008000000003002000000000000000080020020110000000080000004040005000000000010000000010000000000000c0000000000002000000002040020000000040200000000001400000022000000000000000000002040020000000000000000000000000000000000000000000001802000000000000000000000001000090000400000000084000000000000000000000000002000004100000200000201800100000800000040000000002600000001000000000004000001000400000000000001000011000000280000000000000c0000000000010000000000002040100002400040800000000000000080000010020000000000002000000000000000010000000040000088000100000000000000000001020000000040200021000000000100000040000000000000000000000000000000004042a0104000800000000000100000040000000000020000002002000000000000000000010000000000000000004000000000000000000000000000080800000004000000400000000001000000000000000000000040400000000000010000000001000000000400000000000820100000000000020000020000000000001000010000000000100001080002000000000001000400000000000000000000040000000800000000000200000000000000000006000000000000001000800000000000000440000000000000000000000000040200000010080010002000802000800900040400000000000000000000100100000000000400040100000080000000100000000002080000080000000000000000000000080000000000800200000080000040000000000200000000000000000000130000020000080000040000000000000000000000000000020000000001880000000000004000000000000000000000a000004000000000000000000000800000000010040000c000000040000004018000000000040000000000000000000000000000000000000408000088000010000000000000000001000200000800000000000000000000000000040000000000000001000000000800022000000000200040000000c00040000000000000410000000800000000000000020000000000000000008000000000000800001000008000080010000000000000008000102402000000000000000000000000000040000080040000004004000060020001000042010200000010400040000000080000000200020400008880000400000000000000000000000000000100204000000004000000000000000040000000000000000000040000000400020000000080000000000001000000000000004000000020000022000000080800000210410040100000000000000000000200040000000100000000000000000000000000000000000000010000002008800800080000000000000a0900000400004000200004000000008000002000060000000000100000800000000040000000000000000000001001004000000100000000000000040000800000000000000000000004000000002000000000000001000000000000090100028110000000000000000000004008000000408200000008000000000000000000100200000000000000000000002000000000084000000000040040005000820000000000000000000000000000000020000000000800020000000200000080008208000010000000002000000000400000400000000000001100000402000a00440000100000020000810000040000000000000020000000000000002100000001000401000080000001000000040000000000000800001000000200090a00000000000200008200000002000000000000000200000000000000000000040000201000001000000000008010000000000020000000000400080000000000000000040000000000800c00000900000200000400000802404000000000000000000000080000000080000000000200401000000000000000000000000000400001000310000000000000000004002000000900000001000000000000000000000040000a001440000000000000000000000000000090000000000000000000000000000000400440000000000010001000002800000000000640000400000100000010000000000000200000000000000000000000000000000100440000100000040000000000000000400000000040010000020000000000000000000000000000000000000108000002000000000002008000c0000120000000000000000000000000010000400000000000020000002000000000000000000800000002000000040000004000000000020000800008000000000020402000008000002000000080000001000010010800000000000004000200000000080010840000000000100000801000800000000000080000000400008000008200008000400070001002000004000000000000081008000004000000000002010018000000002000000000000000001000000000000010000000001000000000000004000000000002800000002000100000040000002000000000000401000000000006008002000000000000000000001000000400100000000020000000000000420000000040420000000040040000000000000002000000000800001100001000100000000000000002000000480000000400a000200000000000000000080000114008000000000400000000004000000000000004040000000000008002a4000000000000800081000000100000020001000000000000000000000000000000020000080000000000000000000000000000000000004000000004000001100000000008100000240000000000000000000800000000000042000000000002000400000000008000100000004000000000000080000000000000000900000000000000000000400000000000000000100000000000000020000040000000000000000004000000000080000000004020000001000020400000000000000000000000020000000000001000000200000000000000040000000000000000100000000000004002080000000000000000000000000100000200000000000000000050800000800001014000000010202000000002200000002000000040000010000000008020000000804020000010000000000000000000000000003000204001000000008000000080000002008000000004000100000000000000000000002c1001000090000100000480002000000000024000000801000020000040000200000000000000800100000000000000800000000000000800000040000020000000000080000000000000000000000000000000000020000005800000010800000000000080400000000800000000040000004000101000000000020000000000000000000000000400000000000088880004a0040000000c0000000000000000000200000000000000000000000000004000000002002000002020000000000000001020000004000000000000080000000008000000000000000024000000000000040000000000400000000001004000000000000000002100c80000020008800004002001100400020000020000020002000000000400020001000000000000040000000200008000040000000400000000000000020000000100000000000000000000000000000010000000000020000000400040000000000000000900020000002000008000100000000000000000000000000000000000008000000000000000000008000000000002000000040000040200084008000008900000000000000800000000806000000000000000400001000100000000000188000000000000001080010000000000001000000004000010100001000000300000100600008800080000000000000000200000000080001000800000000000000100000000008080000000000000004020002000000000000000800000000000000008000600004c0000000000000000000000000000000a0000000000000010400000400000880900002008000000080040002000000080000000000000000000080000024010000000000000000100000000020002801000000000000000000000000c00040001000404000000800000000000000000000000000000000004000000004000100000000000000000000000010000000000000000000000008400008080000000004000200104000000040000000000000000000202012000000400000000000000000000000002000008000000000800000002200000000000000000000000000000000000500200200000000000000000000000000000000000000002000000000000000004000080204000000000000000000004000000000000001000000000000300000000800000001000800010000000000000000002000000200000004800200000008000000420000000000011000002000000200000000200000000000400000000000000000800000000000020000000004001000000001000000800000000000010000000000000200000c00000000400000000000000000400008000000000000800080440000000000000410000000000000000000104000000000000000042000000004000100000000000220000008000000010001000000000004000000000010001101041010012000200100040000004220000000000020010002001800000100000000000000080000400000000004000000000004000000000000000000008000000200000000000022002020000000000018000000021001000000400000000000000004010020004000000000000000000100080000000000000000010040002100000000000008000000800001006000000000400000000040000004000100400020000020000000000000008408810020000000802000100000000000000009000040002410600c00000000000100000002008000004000000000000000000000800000000000000004000000000400400000800008000010100000000000004000100000000000000000000010000000100024000080000000000002210000000000840403080880000004000000800000100000010000004000200000000000001000200000002004000000000008800000000001000000040000000000000008400000000000080000000000001002000030000000002200000000800040400000008000000022040000000000200c000004000000000800002000000000200000204000020000080000000000000000000000001000000200008000440000010000000000000400000000000000000c000000000000000000010000000000000000014002200000000080000000010000000800000000000000000000000400010020000404000080000100000000000000220000000000000001000041000000000000000000000000002020000000000400000000000088200010000000000020000000800000100000440000000800100800000000008820000004000000000100220000001001000108000000000008800000000080040000000202008000000801000000080000000804040202081000002040000000002020000010000000000408020000000000000000000000010050000800000000200000008800000020000020008000000000001500000000800080000400000001004000000001000000500080000000000002000000000000000020040000000000000020080010000400000000400000000008220000000000000000000000000000c0200200000002000002000000400000000200000000809000004100000000400000000000000200000040880031040000080002000000000000000010080000000000000000020000000800000080000808000010000082000000400000000080000000000200008020000000000000000010004000000000040020000000000000000000180800060400040000000000000000000000000008000040000000000020000000088000000010000000000000000000020000000000002001080000000000000000000002000000001000000000000000400000800000000000040000000001000000000400010080800000000100000004840000000000000000010000100000004000000000000000400401030000000002000000000000000000020200080100000000000000000000000000081000420000000000000000200000000000012000000000000010000010000000000200000002000010000000000000090000000000820010000000000000000008100000001000000200001000000000000000000004000102004000000000000000000200000000010000000000004000000000000d008440000000800002000000000000040010004400000000000800230000000018000000000000c000000100000000008000000000000010400000000004000000408000400000010000000000000100008000000000002000020004000040000000040044000000004000008100000000481000000000000020010000000000000801000000000000000000400008002000000010004000000000000010000000000800004000000000110000020100080001000000000800a0000000001008000000000020000000000000000040000000002000004100000200210000000008000100000000004800000000000000000080000000000280040101400004000000000000800000100000000000001000000000001000000008000000000000000104008000200000010000000001000020000000000002800002002001000000000020000000000100042000000002020000400000000008500020000000000100000000000001000000080004000000000000100000000000000000000108800000080000800000000000000000040000020000000800000000000400401004000004000000010040000411000000000000000000000000000080000000000108000000008000000000220000002040082000000000000008100800000010000008000000000000000000800100004000100000001100000004000000000000800820100000010400000000001000000040000000000010000410000001000180000004000800200100000100040004000210010000000041000000000000010000400000101102024000000000000000000000101002800000008000000000000100000000000000000000000000004000300000200000000000000400000000000104900000000000000020000000020000000480408002000000008420000000000000000000000000000080005000000000000000008000000000000800000000000000000000000040800400000140002200000000000440000000000000020000000003000000000000000000000010010000001000000000200800000880000000000004000000020014400500000002000000000000000000000000000001000200002000000000000000000008000040000000800404000010001000000000000000000002040010020400000800000000000202000000010000001000008000000030000000000000c00000000000020000000080000000000000000000020000100000000200000080000000000000000020000000042000000000000020000800000000080000000000000000000000000011000010000200040100040200000004000000001000800004000002000000000000008080000000000000200000000800002004200000404010801000000004000300000000010000080000002400011000000000000000000000000000000000000000000800200000000000000000001000000000000020000018000000000000400808000000002000000000000008020000020000080000080000000008000001000000002200008000008040080000000004000040100000200000104009200000020000100401000000000000000000000000000002000200000010000000040040000040000008800400000000004000000000000000008000000000000000200000080000000100800000400200098000800005000000000000110080000000012088800000000008080800000000000018000000004000001000000000800000400000000003000000000404000400020009000000008000220000400400000000000100000000000010000202000000000800000000801000000000010000000090020408000000000000200000000200040000000008000000000022000002000000000000000000800000100000010200000410000000400080000100000000000000000000000040008080800820000800000200000000c000008000000000805000010202040001420800800000000800900000000000000002002004004000000020000800000022080042000000010000502000000000000000000000800006000000000000000008800010000000c8400000000048000000000040100000000000000000000000020009001000000800000000020000000000000041800040040000000000000000000000000200000010002020000000042000000000008082000000000000004000000000008000000408000000000000000200080000000000000000008000000000000000300000000000004800000000001100120000000003000200000000000000000800002000000000002040000000024000000000000000000000000000010000040000001080000000000400000000000000004000000000000000001000040000800000020000000000010000000000000010000800009000000000000000208004000000080000000400200000000000082004800000000100010040200020002000000000008800010080000084000010000800042000400000000000000020000000000002000008001000001000040000080000000002000002000000004000000000000000000020000020000000000020000000000800000008000204000000000000000010000000000000000080000000404000600000001000802000000200100800040010060000000200008000000000000000200008000000000000000000000002004000400000000000000200000000000000000000400000000000008000000100000800007000000000000002040000000000000000008002000001080080000020000000000000000000002000000000000020000800000000020000000c0000000040c0d02001000000004000401000000000200000200000008100000004000100000000000400400000002000000000000400000080000040000000000000000000020000000000000000000000010008000000000000000000000840000000000000000000000008410000004000000000000010000000000002200000000400800080000080000000000000000000200000000000000000000000000000000001000000800400000000000000000000040000000000040004000000000000000000000000000010000400000000011040000000000000000000000400000000000000008000000000800000400001100000040000000000000000000000000800000000000010000000200000020000800000000120000000000000020000000000000000000000000a000000000000000000000040000000002000000000008000000200020000002000020000020010020000000002008080000000000010000000000000000000000000000800000048000000000000000008000000000000000200004000001040001000000004010000002000000200000000000200000000000000000000040000000040004008000000000000000800000002000000180000000020000000000000000001000020040000000004002000010000000000904000000000020000200000000000000000000000010202000001000000000000001000010400000002000000010000800000000000000100000400000442000000000001000200000000001000000000200210000008004000081000000000100000000a30000080000000020100000030004001200004000010000000000002004000000a000000004008000000000100000200000000000000001000400000000001000400008000000000211000000100000000000000000300000a800408018000008040021000000000004000000000008000000400100000000004000000080002000480030000000000a00000000000000081000000200000008000000000000020000002000000100000000000080008002000004000010800080100040090000000020020000000000002000100000200000000000000004400000000000010020080000000050020000200800001000000010000000800000000000000001004400000400100004000100010000000000000000004000000000000000000000000100200000000000000020000008002000000010000000000000000000000000000000000801000080000000400000c0200020000000000010400000000000000000008000000000000002000000000000001000000000001200000000000000000400080000100304000000020080000000008000040000000000000000000010180020008000000004000000000040000000000000080206080080000000040100004000000000000000000000000000000e00000000000100000000040022000100800000200000008000000000010000000000102000000000000000000000000010000400000000000060000200008020008100000020002000800008000000000000000000000008000200000109000000020000000000000000000000040100000000000000200001000040010000000000000000000080000001000000000000000120400000000200c000000000100800000000000000000000000400000001000100400000000000000080000000000000200008000880840000084000200000000000000800000000002000000000040000000110000000000000000000002000180000000000000000000008040002800000010400000000000010000000040004000080040001180114000100000000000000000000000000000400000000020000000004000000000000000000000080200020000000000000000010000000400000040000010000008200000000800000004040000008000000008040400002000000000420000080000000000001000000000000800200001000000400000000000000000000000000000840000000004142000000048200400000000000000000000000000000000080002000210000000000010080000002004010000421000000000000000100000000010000010000200020010000000000c0000000000810000000000000000100000000000000000002002000000000000001000000000000000410000000000020000080008000000400000020000002000200000000001180000080100000000000000020000000001000000000000200000002000002000000000800002000000000000010000000000020000100000200208000000000000000000000108000000000000004000100000000020080001002000000000000000000000200020002000002000028000014000000000000002000000000000001040000000010000000000000000002000200400000000020400400008000000200010000000000001000000400200040000002000000000100000000a000100010000000000040200000080000000002000000000000008200400020000008000010000000000000400000000000000000000000000080000000004080200000000010000000000002000000040000001002100000008000000000000800180000000000000000000800040004000200200000004001000000000000000800000020000000000000000000000000002000100000010010020000000000000000020400000020000080000100000102200000080000200000000000400020400008000202000200000011000000000000000000004000000000020000400004000080000000020000000000008000c000004000100800200000000000000000000000000020000000c01000000200100000140800040008004000000000001000000000000000424002000022008000004000200000800000080000000000001008800c1000104040000004200000800040800200000000000000000100000100000008000010000000000000100000000000000000000000004001000000002000000000004000000000000000000000200800000080000800c1008000040200000010000040000000000000011040000008000000104000120000021000020080080000000000020000800000004400002000000010010400009002000050000004000000800000000008000000100080000000000000000000000000080010001000100000201000000800000000000180010000000000000004020000000000242800000000002000000002000020000000000000200000020000000101008000100008000000000000000000000000000040000020000000208000200080000001000008080000020002000000080000010000004120200040002000000048000000400800000000000090040400200000040001804000000000200800000000000000000000800000000000002000000000001000000000000000000100400c210000000000280040004000002002002400018002000000002102000000000008008000000000400000000000000000000100080004000008a0000000400000000100001040004000008200100002500000000000002002410404000000800800000000100000000000000000800000000008000080200020040000000000008000020802000008002000000010004000800000000000000000100400000020010000001000041000809200000000000020100008000004000000000004100000000000010000100000000000000000000000000000000001000000000000000200404000000000080000000000000000000000000000001000000000000000200010000000000000000002000000000040040002104000000010000800001000000000010201000c0000004800000000002000080000000200100000000400002000004000000200000008000008012000000000110000001000000100000220004000000000000004001000000000000000000000001008000001200000000081040001000010000000000000800001000400000020010000000000400000000000000040002000000000000000008000000000000000100080000000400000020000010104001000040000062000000000000400020042000000000000000000000000810000000000006000000000000400020000008000000000000000040002200000000000000404000040040000000800800000000800000004080080000000000000048000000000000800000000000040004000080020002000000000002004000000000000010000000000002000000000000002080040008000200000000400800000000000000008000000000000000100000000020000000040000002000000000000c00800000000000000000001008000000080000b40000000000200000020000000100011200008020040000000000002000000000040010000000004000020040040020002080004000000000400000400000080000020018100010001008040a2000000000000000000004100001000000000200400104020000081040000000101a001000000000205200000000001000000000000004000008800000800000000300200020000000000000010008000000100000000000000008000004000040000080000010000e000001200000800025040000003000010020004420000000080000000000010000000002000000200000100105000000000000040200000100000000002100100080000000000400002001000000000008040000080401010000a00001800000000042000000000000000000000000000000000000080420000000001080000000000000000000000000000800000000000030000000000000000000000000100010000000020000008000000008000004000084800000000600000001004000000000080000000000080000000080000020000000000104000002000000000000008000100000801000000011000004210001204191040000000002000002040000000400000101080000000002000000000020000000108200000000000060000000000000000200080000002000100044004000000000000000001000400002100000000000000000000000000000020000000001000000000000000000000802000000000400000800000000002000008000000004100000000000000000028800040008000000000000000004420080000000000000001000010000000000000000000000800000000810000000800000040000800000008040002000000004000400000000040101000000000010210000400008040040000000000800001000000100000020000400040000000000000020000500000000400080000000000000004000040000008008000000000001000000040000030000020000020000000000020000000000000080004000200000200002000000000010000000000004040000000000500000400400000040000000000000000000008000000000000000000001000000020000000000000000080001000040008000400010080000000004000000000080200000080000200011000200004000018000000060040080000000200040000800000000800000004000100000000090100800000010020800000000000001400000000400000001080000000000010000010000000000000204800408000000000000000000000200000020800880000040100000000201020000000000000008000000000800000204000000008004008200000802002000000000000000000000000000008000000000000000c0000400000008001401000080000000000080000001000010000000060000000000000080880000008010000000000000000000000000c100000000000021000000020008000000100200000000000800000010000000000009008000001004000000000000000000002000410000000000401000000000000200010400000080000000002000000800140000000000100020100010000000000000000202000000000020020002000000000808000000000004000048000000000400000000400000400001000020000000000000002000000200800400000000001204000000000880c0040000001210000000000840004000000000000000002002000000002000000000000000040000000000000000000000008000000000000080000001800000082000000010000000000000000040000000000000200010010400200000000000002000004000400000000000000000020020800808206004000000020900000000004000000008000000000000000000008009000000000000400000000000401010004100000200040000000000080000000100010200000022006002000000080100004000080000000000000008000200000000001000000000000804000000000004800000000400000000000000000000004500000000400080080000001000000002001204800000080000000000000000002000000000000000000000000008002028100020000008004004000801000000000000100000000400004210000001000000000000200000000080000000040000000000000000000000000880000000000102004000000000408040000800002200000020000a000010000000000000000020000000000000000084000040108000000000001000040000011000100000000000680000000000000000040002000100000000000010000020001200000000080000000000200000000000000040000000000002000000000020010000000800000000000009000020000001800003000000400003040800000000004080000000024000000000000210000080200022000000008002000000000000000000000000000008000040000008000000000100000000000100000080400000008001000000000000000000109100008004400001000000000208000002000000000000003024000801000002040000000100020000400000000000004480800004810000000000002040000020000448000001000000000000020400000000000001000104000402e0001000000000000000000000000000000400800000000000000010000000000000c00000000000000080000000000000000000000200000000008440000080000008000000040080000000004100008000020020000002022000000000101000000000001000000000004000000800000000000004010000000208000a0000000000008020000200004010104000800000200008800000000000000000404000240000040000000000000000000000000000400000040000880100100010006000000000000003100000000000000000000000020444000800000000000400080000000000000000000200080080008010000000020040040001002000008000010000c00000000000140004000000000100000000180020000020000002000020040000001008010000000000000000000000000800000000000010010004000000000000020000000000000000000000080000000000000000000000000000000000020000800000000080000000410000000000000100080040000020000000008000104040000000800401000401000800000000000000000080000000000000000000008004000000400008000000000000000040000080002008000010000000001000800000000000400000000000004000000000200000000000100000040000000000000820002008010080008030018000020000000004000100001000000000020000000000000008a0000000020080200800000000008000200000000001100000000000200000001000800800000000400090002020000000000000000200010000000008000000100000000000080000000000000000000000000000000000000200100000110004000000200000000000002000000000000000004000000001080004040040000000004000000800000000000100000004008000000008800220108000010220080010000000010000000000000000000000200000200000000010200200000004000100000400100000000a8000000000000000000010000000000004000000000000001004000000000000042004000000000000002000000080020020101000800802000800402800008480000400000000000020000008000001000000000042000000000004000000004004000018040000000000000001000000000108000400200000000100002800008408000008000000400101000000000000800000020000004000000010000000000140000000000000001000040000480008080000000000002048004000000000100000000000800000010000000000000000000000000008000004000000000000000000008400400002000000000000000000000000002080000000101010000000000040010004000002010000402400000000020100100004800020000000006000400000401400000040210000000010000c80000000040100000410008000000800000000000800000400000000000040400000000020400000200000002200000400040010840040004000008000000100220000000000000008000008000009800000000000000000220000200000000001000000000000000000004100200000002010000800100002008000000000800000000000001000001000000000100000000020000180020800800000000001000080000200000000000002100000800010000000580080004040004000000000204009000000a00000004240000000084000004000000000001020000000000000000000000000000000000000004020000000802040004000104000000000000000000000200201020444020000000002002000009000040400010000001000000008000000000000100000000600000008004000000000000000000000000020000000000000000000000000000000000001000000000440000000080000000000200000000800000000002000000000001040000000000600000020000100000002000400000000100000240000040080000010000208000200080000140000604200020800000844000080800100000004000000000000000000000100008882100000800800001020000000000000000100000000000100080020000000000200000c000004440000000000000100000000000402100000004000803000840000200002100080004088000000400012000000002000200400000410000001010005001000200000201000082000040010000000000401018000020000000000000004000000000020404000000000000000000080000000000000000004018004400400000000020000000000004000000010001040800000000000081400000000000000000004010002000004040000000400000000000001000402000000200080022000100000000000000200000020000000400000000000000000000000000022002000000000040011024000020000000080004000000800000020000000200000000020000002000000000000002000000004000410200000000000000000000208000000000000002000804004000114000400000000000000001000011000200000000000000000100100000000000000040080000001000100000000000004020000000000420800000040000180400010000000004001001000000000040800000004000400200008001000000800280000000420000100002000000004000000200000400000100200400100000000001000480800000200080300000000000040000000000000000800a00400400000008020000000001002080000000004000600000010000004020000000000410000000000000040000000000038000002002202000082008840010008000000000000000000021000800000000040000000000000000004000000000000008000000010040000000000011000000200000000010000000000000008000000000400210000400000000000040000088000008080400000008000200000000040000000000800000000000080800000200400000000004002000000000000000000000000000000020010000004000000000000000020000000000200000000402002000000040000000000400000041000000000040000000000000000005002000000000004400000002100800000010000000041000000000000000000000a0040000020001000000002000000000000000800000009081000084000000000000080000000000004080000000000000000000000000200000000000000000001000000000100000000010001008000000000000000000002000104000021000108000000000010008000000000000200000020000400002001100000000000000200400000000000080102000000008800001100000880000000080200020000010000000008010000080000020000000040000000004000000000000000011020001000008000000a0000200000080400000004000000820000000000000080020010000000000000000000000000000000040000028400006000000008400001000080c00000000000000004000000000000000122100800000000008000000000001000000000000000000000020000008000810000000000800000300080040000010008004000008010000000a000000400000000000082080320000808020002000000000018000000882400000008000002000000010000000000120040000000000808000000800000004100000000080800000000000008000000000000000000100000004020100040040100100180002400204002000000400000000000010000008000800000020200000000800000000002008000200000000008840004000000000000010000000000002000000000400000008084000000000000000008080000010000020000400200000010000000000000000000000000000002010014000100000000000000088000000000000020009000800804a0020008002080000001048000001000000040000010000000000000040010800000004180004800010020000002000000000000400000000000008000002000020020001000480004008040002000000000000000001000800000008000000080082030080000200100000c000000000000000080000000100440040002088000000000000000001440800010480200080000000080000020108000220000088400140000010000008000000000000420008102000004008010000000000002000200000000000800000100000080002000000000000000000080000000800100000100000000000000400000000000000000000000000000000000080021000000000200000000004040000040002000000000000000020000008200000000008000000080000000000200000000080000001a0000000080000002002200008802001800000140000060280000800000030000000840000000001000040000100000000200002000000100000002000080000000080000000000000041004000000000040040000200000020004000400000000000a00440000000000000000400208010000002000000080220000008400000400044000000000080180000000000010000000000000000004000080000000010000800002002080000000008002004010000420000040000004800000000c0000022000001000000000000000001000000080200100000020000000000000000000011880001000080000000004000000000200000000000000000100000010002000000400000400000000000000000000000000000000400000000000000400000000000002000000010000000001000000000000000210000000000000080000000000000008000000000000810000000000400000000040104000100010000000800000002001000008000000040000040000000010200000000002000200008000000408000000402000804004000000080000000004000000000810000000000000000100000000000010012020000000080000000400000000000140000000110400000000400000000100000010000800000000000104000000000000000000000009000000000102000800000002002000000400003000000401000000800000100000082000020000000200000400000040000000000800480020100102020001000000400000a0000000004002000008000400000800200000000000000000010000084000000400000000000028200008000000000800004000000100200000000000000004000000000204004000000000000048000000800204000000040000002100000000200009000008200021000000c0000000000000000000000000000000000080000200000000020000040300240000000100000000400020040000001000800008840000000000400000000000000000000000000010000000020000020000000048000012000000000000008008000208000010002800000000200000000000000002000004008000050000000000000102100800400000000000400000014000001000000000000040080000000401000000100048000300000000000020000000004000080000002800000000000000000000008000000000000000004040000000000040040001004000000000000000001000000000000100000000808000081002000000000000000000000000000008200000000040000000100004000000000000000000080000000000010000400080800080000000000000000040401000000010200200000010200000000004802000000000000000008001000004000000000000008800000100100060008000200004002000000000000000000003020000204000000080000010000002100000000010008000200000000000000000000000000000000100000000000000000400001904004000008008410000002000080000000000010000400200001080000004012000400000000000100000020020000000000000100080000000000401000000000080004824010000000800001000000000000020000a0000100010020880040000610c0400000001080008000000018000002002000000002000000000000800200010080002001080000000400020000000000000000000024000280100000000000030c040000000000824100100000004040000000000000000020000010000000000800000040100048000000000080002000000000210000000000000840208000000008000010000080000000010000000000000000020000000000000010000800000000000200000000000020000002000000280008000000000000000200008010000080002000000000100000020000c0002008004002000000080000000000000000000002000008400600800000000000000004000000000000000880040000180002000004200002000004400800000000001300000000002000000040100000000400100000800080020010000088000002000000000100008000000000000000004000000004000000000000b0000000020000000000000010000000400000000008008000800000008000000001000020000000000004000000000800000100001000000000000004140001000005800000000000000010000000080000400000000000002000020400000400000000000011100000000800000000000000008000002000012000000800000020800000000000000040000000000000000000000000000080004000004000000000000020000000000002080000000004000020000240000042000080840000000020800000000000108004000000000080000000080000000020000000000200000000000000002000808000000008000001000411010080020000000000020000000000001000000148000002010100000000000002010000000000001000000220000000100000000080000000020000020000240001000404080002010200002800000040000000010048000000303040004000000000000000000011000000002000000000000000000102000000000004400000040000080008040000000002100000000000000000000000000802100000008000000000000000000800000000000000418000000040018000110004000400000000810000200420002000202009400008000400200000000000000100000400010000040000001000000000020010000020004100102000000000000000000000108080000000000000000000000000000000000000002000000000108000000000801000000000002000008000000800000000000000008080200000000002000000200000000000400000000000100000000004000000000000040000008000000000800048020001000000000011000000000000200020000800000000080200400008011080020000000000002000000002000000100100080000006000004020000800000000008000000890000000001000000000000001020000000404024000000000000800001800104002000001000000000000000000000000000004002020010000000000000008000000800000004400000000800800602000000000000000008000010000000000008000004000000400000000000001088200000001202000000000000020000000000000002000200400000004000200000000000c000000000000000002281000000000000000000200001000000004000100000000400000000000000000000000000000000000000000000080040000000000000000420000500080000000000000002000010000000000000100000208038000000440000010000000000000000000000000204801000010000000000000000000000040000000000640000000000000800400000800000100000000100000200000000000000000100010000000000020000100000000000000000000002000000000124000000010000000000000000000004000000040000000000000000000000112004040008000000000010000000000100040000080001020000400000000000080000000080040001080004000000010000000000000000000000000000000000040100000000000000000400000020000000040400000000000040000008080800000000100000002201000000040000000020000000000000400000040000400000000000000000000000000000000010000000000421300400000200000080200080001800000000000000008000000020080084000280000000000000000000000040000000000020000008040000200508000100000000080080000000000000400000800000000000000010000000000002000000000001000000000000000004000000004200c440000000001000000800000000040200000000000190000100000420000000000000000000008000010000000000000100000800000000000000040000201000040000008000080000000088000000c000000000200000000200108000400300400020100040000004000110040000000200000000000100000000080000002082000200200008201040000000040400000000000a00000000800000000000001200000000000004000200500000024000000000000010000200000000000000000100080400800000000000000204004040800000082004000000004000009001001000000000000000000000020000000000008080000000008010000100200000800000000000000000000020100000000001020000000000000000004c0020000000040000000000000000000004002000100000000000000000200028200000000002000000000000010810001000401000000000000000000000000000000000200000000008000000000080020020040000000000001000000080004000000000000204010000000000000000000040000000001040a200000028000042000010000000000001000010201000000000000004000800040000004180000440004000000000000000000004001004002000020000000008004000000c010002010000000000000000400000800000000000000000001008300040001000000002000100000000000000000000040000040000000000000008000200500000000280000000000000000000000020000000040000088000080000010000000040000101000001020400800000000000000080000000000000000000000a000000200008020000000000020800000000200000000040000100000100000020001000001000000000800000010000080000101000000000000000000400000000000000000400080000040400010004000000000000000000000000020004000000000000000000400000020020000010000000000000020000000100000000001000000000000000000800000000000000000004000000000000011008000040000100000000000000000000002008001000040000000000000210000004088000000040400200000000000040002000800880000000000000000000000880000000000000000400000000800000001000000400000400840400000000000000000100200000000000100844001400008100000000000000000000000000000000000000000020600000000240000000000000000000000000000804000000000010000000000004000000000104400000000040202000200000000000010000000000000001082040000000000040000100000000000000000000020002000000000000001004804000001808000000000000000000010000000000000000040000080000000008000000000800100000000000000000000000000000020000000200000000040004000004020000000000202100000010200000000000040000040002800000000010000000000000000000080000002000000200004000000420a00041210001044000000000200080008800000100000000020000420000000000000002000000000000800280000000100000000040020000000000000000010000000900000000080000000000000800000802004000011000000000000000000000000000810000000001004000000008400800000000100000000110400010400020000000000000000000000000022100000008000000191000040000000000008000002003000000000000000080041000001000000000000000200401001000000000084008000400010000000000000000100080420200200002000000000800000000000100000000000004040000000000100044400080400401000000000880000010000000800020108000000001000000000020400000000000000000200000000400000002000000400000000000000000080000000010020082000000000000000000000000001000000040000100000400000000050000020000010180000004002020000000000000000000402000000000000080000000000000001000000100010000000200000001000000000000004200002800000800000000004000400000000200040000000000000000002000000000008000000000400008108000000002000000024000001110000400000000400000000000000004401201000c00050300000200002000000000800000002200000040400400800010000000000000000000100000000004800410000000000000000082000000000000008000000080000000400000200c008040800c000000000000003000000000040000000000040000000001002000000000100000000400000000002000001800010082080000480802000000002002000000000400400000000000100000000000000000840000000000000000000000000000040200000000000000000000000000004010000000000000000040000008100080010000100080004000201808000440000000000000020000000000000000800802002000000000000000001000000000014014000000001000040000000000008000000000000800000000100000000000000000400100002010438600000000300000008080000000000001000001000602100000000100800000000020000000000001000000000000008000221000000040100804000000010100800200800082000044020000040800000000000000400900000020000001008000010020008100000000000000000020000000000401848002000000000008000024080000200604410208090000402044000040000021000008000400040004004008000000000c0c0000000000000000001000000008000000200088000000004810000000000100000000000000000020000020000000000004400420000000002000000000000000000004200000000000008000001000000000000000008000000000000100000020000000000000000000000000000000100000000010080000001000000000400020000004000000000000408020000000000200008000000060000000000000040001000000000000000000000000040800000000000000004002000000840840000040080000002021000000010000000000022401000000000000000000004400001000400000000000000000008030000000000000000000010000200004000000000800000000002100000080000000000004000001000000000100100000444000080010000042002000000004c00000000000000000100800000000000000008204000000000060000000000004000000000000400000000000001000000800000200030c0000000000010008000000000000040000000000000000000000080a040000100000040001000000000800040000080000004000000000010000000040000002000000000080000000000002000080000000008100a00004110000000000000008000000802001000000000000000000000000000000004000000000000000000800040200000000000800001000000000008000000000020000000000000000100004200000000008000010020000000840000080000000040000010000000000008000000000200020120040000080010008000000000000000000000080000010000000040000000004000000200000008000002000000200010000808000000000100000040020000000024000000000000000000000000004200100000000010022000000002000880000010000010000000008000008400290001000000000000000048000000000000000000100000000000002000480000000080004000400000080000400080000000000000000000800000000000000000000000010000000200000001000081100000000000000000000000000000400001000000440010080000000020000000000008000008000040000000800400001000040000000000400000004000000000400000000000400000000002a00000000100000000000000000100000200000020000040400080000000200800000000000001000000000000040000004000000200200000001020800400004000900000000000004000002000204000000000020100000108000000200100000020000000008000080000000001800000000000008000000001000000000000000000000000000000104000008000000000021000000002000000480000020002001000001000000000000000100000002000004000008000008000000000100002800000000000002000000000080400000000000000000000080000000000000000080010001000000800840001000040000000000000080000000120000200000000008000001000000000000000000400000000100000000010000000000004000800040010010200000000002000000000000000000800000000000000000000000000000040000101200810810080000000000000000000000000000000000000010000000000000440002042000000000000000040000040040000100400200000000400000080000000000000000000000000002000400000000000008002000080000004000002000002000080004200000000000000000010001000000800300000004040000000200000800100000000000100000000080020000000000000040000000008000000000000000000000000400004000000000000000020000024401000080000000000010400000800000088028008100000000000000024000000000000000000008010002000000200000000000022000000010000020000000001000080008000000000000020200000000004000100400000010000000000000000000000000000000000000000010000800000800000000200000050400000100580000000000000000000000000000000004000100000820000000000000000100400000004020000000002002000000000000000000100000020000000004000002000000200080800440000010080001000000000000000002002004080000010008081000000001000000000000000000000000008008040000000000000000000000480221000000080000008000080000000001000200010080000000020000020001000000200000000000002010008000000008000020000000050000000100000008000200000000002000000000800000000000000100000080640000000000000400040020100000000000080000800400000000200000000041004000002208000080202000904000201080000000040000000000000000000100010000030000004000000000000c00020000000000400100000208000002000000004000000800000000000000080000000002000800000000000400000000800800000000000000000280000000004200020000400000000800100000000000000000200020020440004000000208800000000020000040000000800000000001000002020002000000a00000408000020000001000000000200000000020000000000000000000080000000000000000020000000000000010000000000020000000000000000000000002000080000040000000000000000000400040000100000200000200000000000000000008200000000000000000000000000000000000000000000004000000000000100000000000000000000020000000804020002000000000000000000000004000000800000c00000002000000000000040000000000008000004000090080000000004108000000008000100022800000000100400000000000041004010000000100000000000024000000022000001000800002000000000200000000400000000000180800000010020010400001000008000000400000000000000000000000000040020000002000000080000000004000000100000004000000800000100000000040000000500000000000000000000000000000100200000000000000800040000000000000200080c00000011800000010000000000000000001100000000000040000000004010000002004200000000000000000000000010000000008400000000000008000004000000008800000800000200008000000000020000000000000000000000000000000144000000000000000000000804000000000400000000040000000020000000000000000020800100000000000000010340000000000000000000000000000000002c200008080220010000002080002000000000200000000000000000000020000010010080200040000040800000400208400000000000000000020000004000000000080000000009081000000101000000020000000000000004000000201000200020100041000004110004100010000000020002020008020001800040040000000040000000000020000000001020000000100018000201808000000820040000000000000000002000100000000080040011400000200010c0000004000010000020000101000000000008000000000800001002020000000000210000000000000000009000000000001008000000000288000400000000200200002010000400000091000000008100000040040000000004000200000000800020000000000100000002000000000080000000040000000000040000000000000040000880000040001100000000000000800000002000000404002000810000000000002000000000000c00000000000100180020000000000802000000000080100000000000000000000000000000000008100000000010000000000000000000000000000000001000000000000020000000400000000000000000010000000400800400000000000008000000800000000000005001010000000010041a000000400040000000000000008000004000000000000000000000000000020000000000008080000000000200000000004000000020000000008000008000000010040040001000000000000000060001001001000000002000000000000000020000004000000080000000000090000000000000001400400002000000010000000200000000010000000001000000000000000000000004100000000800002080000000004000000800000100000000000000000000000040000000008800200040000000800000000000000010000000004010010000000000400000100200001000040800800a000000200004000000004120010000000200800002000204002000000440000c00800000014000000000020800000000000020000000000002000000008c0000000000000000000000000000000001800000000008000200000040001000000000100200c0000002000000000080000080000000000000302020010800040000802000200000000000000000000000000000200000004000100000001000054001080000000000101000000000000000000000000000000000000000000000020000000000000040000000020000000000020800000020000000000200000000000000049000000400000000000000000000000000000000000000000000001000040020000010644010040000000000000000000200000000000000010000008c000000411020080000000000000000000000402000002000004000100000000880080000000088000000000000020000000000000000001000000000082040000000000040000000800000000000000000010000020000001000000000020000004000004000000000000000000080000000000000000000081060002000000004200841000040080000030000000000c0000000000020401000000000000000000020000020000000020000004000000001000000000000000008000400800000000002000000100040400040000000000000080000c00000000040000000040008000000004000000002210000400000000002000002001000001008000000000000001200000000000040000000000000800000000080000000000004000000010020000100040100800020000100000000080004000000000001020000000000040000800008000c0000000004000020000000011000000000110000000001020000000040000001000020000008000400000102000021000000100000008220008500000080000201080000000020000000002000000080000000000210002800000400000000040030000000000040001100004000c0000000000000000000020410000000000000400000008040000000001100000000000080000000001000810001000004000000000000000000000800000000044000004030000180000002000020081000000000020000010000000000000000000410000000000000802000000800000000008000000400000000000000000000880400002008000000800000100000020400000200004000000000000440200000000002000810000000410300000020000800000000000110081000000040000000880000100004800000000011100001000008040080041000000000000000000000002000220200008009080000000001800000000200000440000000000001000110200400080000440000200000088000000020048000000000000800c100000000000004200020000000000000000000000000000000200000100000000024000000002010000000000000001002000600800000408000800000000100000000000002000000000001000020000200000000000000000402000000000101010000200000400200000080000002000000000000800000100000000000014000016001000000000001000000000010080000000080100000000000000000020200100000000000000080040004100000000000000400000000000000000010000000000010002002000200040080230000008000001000000000000100000000002200080600040000840000003000004100000000000020020000000000000000200000000002000100020008000000400000000004000000001000800000008000000100000000000000100080000000400020400002000100400008000000010000000000000000000000000000000000000000000000000400000000800000000000000002000000020000094000001000008000004000002000002000008400004020200c00000000000002400000040100004800000001000000002000000000401000048000000000000000000000000000000001100040000100000400000820000000000000280000410000200020080000000000001000000004000000100000002000000040001000000400600000e000002000000008000000100000011600000000004142000200000008400000040000000020000000810000000004000000000008084400010000000001200000008080200000000000004000000000000040000000000000100000800004820000008080400000080000020000000001000002000000400400024000200000001000000000000000000000000000000000c120000000000000080000000800000000000400000200000800000001000000000000000004080001000000000000000000010002400000000000011002800008000202c0000000000000000000000100200010002a00000020000000000000000000400000000020200000000000008000000000004010000000800000000800000080024010000014000000000400000000000000400000010000000208000000020a2010000000000004000100004000000004004000900000010000004001008800000000000000000200000400200002000000000400008800200200001000000000000040000000010000000040000000000200200008000804000000000205000000000020000000000008000001000000000000001000000000000000001028100000000008040000020800000020010082000020000000520000000000000000000000400000400010000000000000000080000000000004200000000000100080000010008000002000002024000008000004000000000000004020004000800000082420000000010200080000010000800040000080200000000000000100210000000200000800001000000104000000000000000000000040004420200000000000010020004200008001040010000000000000000000000000820004000000413220a000000000400200000000080000400000010008000000020200008001400000000022004000110004000800000000402402000000000000240020000000000200010000000400001084000000000000040400002000000000000040100090060010001080000001400800000028000000000004080000000000013240000000000000000400000098040802000400000000000000004000000000000000000000000000120880000100100800000000000000000000001000000000000010000000040001000000000100000810010020000000000010000000000000000000800400000000000000400001020802000200000000000000000000000100000000000000000000000000001000000000110004080000000400c80008010000000000000000000000000000000000000000800000418000000080048400000000000000001000000008000000018000000400008000002000000100008000000000002000000000800c8002000000000404001000800001000000004088200000000000000020000000000400008000000020000000000000000100000000000000002000000000000044000002000000000c0000010000000000000000000004000080000000000000000800002000200000000000000004200003200008004010000080040000060001000000000000004000000104800860000200102000020010021000000000000000000000000000000800000000001000000100000000010020000000000000000000000000000280000000000000020000400000000004000000000880400000300000300000000000800400080004100080100410000200000020000000000000000080010210002000000000200000048000000000004220000080200024000800008000002000010000020000000000004080000000000800000080000010000100000000001002000000000000000100000000000004000310000080000040000000808000000000000040000000000100000020040000200000080004010020004008000000800002010000000000000000200000000000002000200000004000000008208010008000000002102005000200100000080008000001000200200000080400000006000020004000000800000000100040008820000000000082082000000000400000000000000000000000060000000080000080200000000590000000001000020000001000001000800000000100000040000000810400000400000000000000100000008008100000004080400000000000004000000000000000000000020202000000000008000000000000000000000000000000000000000010a000000000010400040000100080000010000000000000100000000010402020000000008000010200000000000000020000080000000000800401000040000100014000220000000800000210000004040200040001000000008000000000000a000800000000200000000100000000000000000000000000100000000000002800100080008001000000400800000000000008001000000040000000000000005100000000000000804000008000001000000000000000000000000000010000104000000040000000000800002000000000000000010000000000000080000220110000220081000000040008000500000000020202000000200000000200000002000000400100000000002004200000180000000008000001002000410400200000001000020040000100000200000000442000000000080400000000900000000420010000000400080000002002010000000000000801000000000000000000010000000040000000000108000000100000020000000000010000000000000040202009000000000200000000000001000000040100000804000000008000000000020000000040002000000022000000200000000000008000000000000000000000020400000000000000000000000000000820000000000000010000040000000000000000000000000040000000800102000000000000000000000000010000000001000000002000000006000000000000080022800000000000014002000020800000002002000000000000000000000200000000000000000040000200000000000000000000000008000000020000048000042100088000420002800000000000001002000200010040000000000000000800000040000000000000004000020000000000000402800800010000400002000200000200000000000040000000000000000000000000020200000000200000040040000000004000040000004000240000080000000000001004001000000200000000000804020800000000800000000000080030200000000000a240000040000000000000004020000000000000000000000000000000000000032000400000000080000000000210000000200000000000000000000000100000008002082004104010000000000000000000400000040000000800000000100a00000040000000002000008009200001000000000000081008400000402001000800001000000000000200000002202000010020020020004000000000108010060200000000005000000000008006000000000004000000008000040000000100080000000000000008002000000000000008000080000001000800000000400000000000000080000700000000000000040008000000048000000000020004000108000010000000240002000004080000000001000000000000000000000800920000004000080008000010000010081010000000000401000040040000000000000000200800000000000002080080000020080000800100000000800000040000000440000000200002040800020000040100020004010030009000000000240000000000001000000000000000000001000000000400000010120000000200000080000000000000000000000880000a0002000000000008000000000020000000000000000001000000241a000010000000000000040100000000008000002080840800200000000020010010001001000000000200000000000101000002008800804000010108000800004000100000001000009001080100011020000200000000000040000000080000000001000000000000000200000004004004200000100000000000a000002000080000001000210000000000000080000000010000010001000000000000004008020000000810100000000000000000000400000000080000000000020000840000008000000400000020000004000004000000000000000001000400000000000000100026000000080000080800000020008000200080000000000000001000000000000004510000000008000004000001404000000000000400040000400080000000000004000000000080000000020000000000100000000000000020000000008000000000001000000002024800400000400000000100000004010000800400000000000000000018000000002200040000000400108000000000000800000004008000000000000000000010420000010080002000000004a0000100040004000000000810010000000000000200000080080040000041000000000000000000000000000002000000400000840000000800000500200000000020000000000000000000000000000000002000000000000100800001000000000000000800000000000000000000000000000080000002000040400000800000000000180200000081120000000000000000000000200000040000020000080010000000800000000000000000004003000000080040000000004000002001040008280040080040000000000000000000408100000000080000000400100000008024410000800000000000080000020800000000000000000000200008090000000400000010018000008000040000010000000000000000402000000200000000000000000000002002000000000000000000000000040020000000040000000000800000001000000020000080000000000000000000020400800000000800000000000821101000008008000000000000080000000000000000000000000000120000000000000040000000104000004000000000000000200000001000000000000002040000080100001000000040000040001040000000000400808000000000000000020000000a0000000000000000000040000000002500000000000001000080000110200000000000000000400000008090004000801000000200080000000400000000000000000000000000000000000000000018000000000000000000000a000000000408000000000000000008000010000000000000080000400100000200000020000000008000000400000800000080000001000000000000000004000000000000008000000000088000400000000000800000000000202020110000084000800000000000000000000000000000000000002000000000000800000000081000000000000000100080000000000000810000000040000040200000040808000080000000000400002000000000000020000000000000000800000000000000000004000001000040000002004400020000000800004008000000400020000000040021080000002000000200800000100000000000020080000010000000000004400000040000000000000034000001000004000100040000002000000000004000004008000000002000880000000000000000004000000001000002000000000001000000000080000000000000002000200880000200000408000000000000000004000110000000a0001002411000010d009000410000500040080000000000000000000000002000000008000c400000000080022000000240004004010000044021000000000000220010000000020000010002000000000080002000000800000200000004000000100400400000810000042000000000000040000800200000000100000000014000000000000003010000000000020000800000100080000401000010001400000000001000000020000000200000000000200004001000080000000200000000c000000020000000010000400200000100000020000000001000000000900004000000004040800000200020080000000008000200200020020044000000000028020000010410000080000000000014000000020002000000000201200000200000000001000000000000000000080000000000002400800000020200140008000000000000000000020000000420000001200000000000008008000002000000000000000000000000000000000000000048004000900220000400000000200000000001040000000000000080000800000000000200000000010200000200000000000000000000001000000004000000000008000000000001000000000010000200000000040040000000800000000000000000000000000000000000000000004040000000200400002000000000040000000000024100080000200000000040000000100000044000000000000400402000000000000010000000802000005000000000000080000020000004004000400000000820090100000002400000004000060000100000000100008000000020200000000014000018000000020000000000000020000400000800000200080000000000400040000010040404000011040000200000008004000000000008000000000100000002022000000002002018000010000009000000044200000000000030000000200002000002000210010800000802100000000000000000000010000000000000000000800000000000008004000000000000000000800000008000002000000002000100000000000000000400080000800000000d0000000000004000008800000000000000010000010400008000110000002000000001000020000000800008000028008001000204000000c0000023002400000480200000000004020880000400028000004802400080010000200000800040000000000008000008000008002000000200000010001008804000000000104000400000000000000000000400000000100010000000200000000000000000001000180008004000420010040000020000004000400000000202000000100000000800200000048000000000a0040040020000204010000000040000240000100002008004000001000000000000000000001440000000802008100080000000022040200000000008040000000001000000000000000000080000000000000104000400000000080000000000000200020000000400000002100000201000010000000000002010000020000000000000000000000400000000000048002202010000020000100000006000100000000000000008000000001000001000000000001004000000100100800000000000000000400000000040400001000000000000000000004000000014000000000008010000000000000200010000400000000000008000000220100000004001100000000010200080200002000000000000000000000000000000100200240000100000a000020000048000000000000000400001800000102008300400000000000801000000000100000000000080000000000080000002001000000042040000000000000000000008001000000000100c01000000000000100008000011000010000802000000009002000800000008000000000000810000000000100000000001004400824000024400000040000000800000000000006200048000004040000100880004011000000000000800000200000180001008000042000080002000308800042001003184100040800000041000000000000000000000000000000400008040000000000000028200000000000000000200000000000000000000200400000000000004100100002000110000080020002000000000000000000010800020000000002800030041040c0001000000000000000100000000000001000800000122014900000060000802000010280000400000000200001000020000002408000084220000020000004002004001100200004008000000200110000000000020008000018000001008000000000100000000100410000000040004004000800000000400002000000000004008880000040000000000000000000000000080000000000800000400808000000000010000020020400002100800000000200000400800010004003000008010212240000842002000000010000000010000000000001001000020026100004000000000000801420000020000400000010000800000080802082004400040000600000000008040000008000000000001804000000000000000000000002800000010200800000000400080080004000000020062101000000082000000000000000002000000000000400000000040000000004000000080200000000000002000000000080008000402000000080000000880000000000000040000000000404000100000000000000001090000000400000000000000801100000000200000000000020000000008000020004800000000000014000000008000000000020000004000000000080000080000000000000000000000000020000000000400090002000000000000000000000000000000000080000000000000000008401000000040020000014000804021000000000000000084000100000010040000000000000200000000000000000000108000000010000080080000020000000200800000044000000000000000000080000100000100088000020000000100004200000100000000000000000000000000000000000010000000000020400001000000000000000000000000000020002000008000000000030000000200001140000000021008800000001000000000020000800002000000000000000000000000000000000000800000000000002c00000004000420000000000000822080000011000000000000000000102001000000000000000002000100000400002000800024202400000000800001000000000008000000000000000000800001000028200010100000042800001000004100100800d00200000401100000000001001000000000210000000000000000000120000000000800000004000002000000000000400800400000000000000140024002000000000000000010400840001000004000200000408000060000000040000000000000000000000100000200010000000400000000400020000020000010000000000000000000000000000242000000c0000000000000000000000000002000001000000000000000000200020020080000000004000008000000000000000004180000000054002001000000000000000000280800000000000000000000000000002000840000000008800000000001000000000800010c000000000200000000000100020004000400024000000000044000080000000000000000000010000000000000400000000002000200000044050002000000100000002800030400000000010000004008000002000000020000000010004000000002400000000000000000040000000000000010000801000802000000000010008420000000000002000000000400000000000400004004000080000000200002000000000000004000000000004000008000000410040000040000008180000000000020020000000000000000000000000000000000000080000000000000000008000400480c00800080000000000000100010480000000000004000201000008008040001000000000004000000000000000000000000000020060001080000000000000600000000001002001400010020010004000000000000000440000010000080004000000000000000000000000000000040008000000000002300a40000000040101000000001000000200000000000800040000100040100004000000000000000000000010000001000000001000000000020000000000002000008000000000000000000000000208000004000200000000000000010000000000000000040008000000800040000480048016000000000000000040000004000002000000000000020000100102200080000000000010000000000100000000800000100000000000000004441000000000080000000000000004000000000000100000500000000000014000000000000000802000000002004000020000000800002000000008000000012000022000000000004000000800a00001000000000000000000000020000008001200005010000000000000002040000000000400004200000020000000000010000140004000000000000000220800002400000000000400000040800800000004000010200000000000400010000000001000000000100200400000000000001840424000000a0002000000002000000600000000400000010002000000000402000000000400000080040010001800040000002008080000000000120000000000204020000101000800000080000100000000000402000000000000000410010800080000000008100200000010008040000000000000000008000800000000004800002000000200000000088080000000000000000000200001000000000000000000000000000000000000020000000000000000008000002080000000000100000000004000000000000200000000800080000000180000400800000000000002004200000000008000000000001000000200000800000000000040080400000000288018000000000001000000400400000000100000000000000000020000000000000202000000090000000000000000000200000000000000000000002000000000800001100002000080000000000000000000000008000000000020000000000000004000000000000000080000020000000000000000000000000080020100000000000000000002000000081000210000020000000000020000000000010000000000000040800000400100000000000000000000000000000200000120002020000000000000000000000001000404000000000006000000000002000000004000000800000000000000000000010001000000000000000000100440000000000000000000000200000008000080008000000001000000000000000000004000000004000000800400000000000000000000000000000000400000800020000080000000200000200000014000c008000000000000000004000000c400000100880000000020000000204000100000000000000108000220002000020001000000008820110000080000080000000000020000800000002000000000000810040000000008000000000000000000100000000000000000000000004000800000000000000000000000000080000001000000400000000000000300c0000000024020000800000000010000080000004010040000000000000000080000080010000000000000000000000000000020000004000000010000000000080400000800000300000001040111008080004000000000202002001120000000000000408440000000000000008000000000000002000100000000000040000004000200000000010000400000002000000000000004000004000000010200000000001200000000000000004000000008800000001800100000000000000000001000000000010000100002000004200010000002000200002400080800108000000000000084000000000000200200000800040000000004000000000000000000002001100400800800000000000801000021000020000201842124000000000200010000000000001100000040000020000004000000800000410001000000108200004000000010000100000004100000000000000000000000004200110000000000000400100008000080000408000000100002000200100000200000200000000000000800005000040100040020000000808800040000002000000200110000005000050080002000001000020080000000000080000000000000000080001200000000000000000000040002000000000000800000204000000000000008840000000000200000000100000000000000000000000000002000000002000000000000000020000000000000004040000000200000000000000000400400001000000000000000010004200040010000002010000000100000000000000009000000020000000002000000001040400000040000000000040008000020400001000000000001000040000800008008004000200000002102408000400800030000000500001000000000000000100004080000000008800000000004000000080000001084000200000000001040000000000200104000000000020000000000000010008000000008081000202000002802000008000000000200008080000000000280000002000008000000200000001000800004000040000010000000100001400000000400000000002080000800000000000010000000008000800800000041040002010000000000420002000000008600000000000010020004010000008002020000600000001000608000000004000000400008800000000000008400008080000000000000100040000000000400000800000000000000004002000000040000800000000040008000010000801002082000000002200060004000000000000004000000000000000040000000010000000000000000000000000000000000080040000008000220400000000000000000002000000000000000000004200000400800400100800000000000000000800002000000000080000000040000000100000040000000020000040001000410000010000000c000000000080000000000000800000000000000048080000100000002200000022000040000040000000000000002010008000000400010000000000200000014000001000100008800000000000000000200000404000000800000100000900000000000000008000000100000000000000010010044010000200002800004000000400200010008000000002000800000000000080000000000000040000800000840001101008200080000000004400110000000000000001000000000000000000001000000000000000800000038000001000042042000000000000000000004000000088c0000002001000000000100021000040000000208000000001000000000204260000020004000008000800008200400000000020048006000000008000100000002200104000100808000014000011400002000000000000000000000000000008000000400000000000000300200000000040c00000000000300800800040500000004100000108000000004048000800100400000100000000000000000800404008000000000014000080000000000000100000000000000008402000020000002000100000000000000000000020100000080000000000001000100000010000000000040008000000000000000041000000000000100010004020220008000000000000800020000000800000000000800000000004000000000200000000000800000000001800000000080020000000020040000000000000400000000100040000100000000010400008000002000100000000000080000202000000000002080000080000000000000000000000080040000500000000200000001040002000000000100440000000020000028030000042000020840100004000000200010002000000002000000000800004000000008000200000000008004010000000020800000000408000002000080000000008000000000001000000010800800000104040000200040000000c400000102000000024000000000000020000400000080080000000c00100000080000004050018008000000040800640000408100000800000400000104040000000000000000000000108008002000000400000000010000000000020000800000000000100200420000000000808000000000008000020000000000000200000800000000011900c00000000000000000000000000080000200008000000000000000080000000000000000002000001000000000000000000000000000204000800000800040080000000400200800008800080008800000010000000c2040000000200000001400000000000010010020100000012044001100400800000000010010280000000400008000004000000020080000010004000001000000000000000000000000000000000000010040008000040010500000000000060000000000001000000100000010000000100000100030000000000000001001000004000000000000001600020000000000000000000000000080000400000000001001600080080010000000000020040000000000008010000000040000001000008000000001400000000088000000000000000080000000000000120000000000040000002000000200010100800400800000100002040000000000200000000000804000000001100000000000028120000000000000000800000000000400000000000088000000000000200100000040042100000000000001008080000000000004000040800004000000000000000000200000002000000000840000002000000000010000000000040000000100000210201000400400008000084011004000000000200000000000000008000041000000000084002800000000000000000900004400000000000000000000000004001000400000000004001000400000000200002000200000044000000800000080000000000002400000000020080040802000010000000408000000000000000000000000000000002000000000000000000000040100000200000000000800000002000000880200000000000000010008000000008000040000001000010088000000000000000002000000000000000100000000008808000008000008000000020008000000804010808000a00000000002000000000000000020000000000000000000000080000100080000000821000000000000200000000400000000004000040000000000000082000080000080000020402001000000000010000000080000000000000000000008000400200000000040b0008000000000000000000002008000000000000008810040000000001052210000008108000000020090000000200100104000400000000000002002001000022000000000002001100010100000000000a00002000000000000000100000040004010000000000000100000000000002000020000000020000008100000000000000001000040000020008000004004008000000021020010040000001000000880000000000000001008002000800400000009000200000001001201010000000000000000000000000040000000000040100000001000000801000000000100000008010400000000820001000000200000008080000000000000000000000004000100000a060004000000000000000100000000000800400000000000000000000000020000000240001800000400040008080400000000000000000802000100001000000000000000000040000020002208000000000000000480000080020100000000000000000000020000000000102000000000000000002000c00400004000014000002000000000010000a00002000000000000000000000004000000000000200000000020000000000000010000000000002000000040000204000400000000000000000000601020c0000808000000010802001800000000202001000000000000000008000000420080000200080000000000000000000000000000600000000000008080003200c0000082000000000400000000000000003001000000080001010000000000002004080000000000000000000000008000000101000000000000000000080020000010020810000001000100301000000400140000840000000000080000000000200004000100000000000000001080000000000100000800020002008100000000000008400400080004c800000088010400082301000080100080008000000400100140000000000080008000000000001000010001240080040000001000000012080000400000000200000008004000000008000000000000400001000000000000040100000038000000000000000800000000000218000023001000804000210200100400040000102004000020000040000002000000000000000000000802004401000404000000000000000100101000000001240004002001000100200000202110040800000008000180000001000c0008000000040800000200000090000052000000000000000000004000201900000000000000100000020002000c204000400040800000000000000800000100002006000000000000400000000010020000100008000000000800000000008000000000000000000000200000008000000000000004000000000040000000000000000000000004000041000001004000000000000000201008108000000000000002000000000040000000000000000000100810000000000000800000000000000000010000000000000020000010000000008000040020842000000000024001001000402000000000000800400000000021000000000000040000080000800000080000000010000000040200810040001000000040000040200000000000300000000040020100000000248000000000000040000004000000010000004000008808001080000000000000000110000006000089000000000008400800200010800000004000002002000000000400200200000000008000000000002000202010120400020010000000000020000000800000001020000000000030000000040000830004000200000008000000811000120080000000000410000c000000040010000900000000800008040000000000000010000004000800000020008000001001000800100000000000008000800080000000000000010000400300000040800000000208000000c0000000000000000001000008000400000000040000000000000802000400200000008000204000000000000000060000400100008000000000840000400000002010000000060080220c200200000000000000000800000010000000000000000000080000000120010000000000410000808000080010000000000400100000000000000000004000000000000000040000000084040000000000000080000000004000000020000000000000000000a4000000000000410000001002002400000004002400000020090000000008001800000100400004080000200400000000000800004000000100000100000000000200080080000000a00000012000100800100000200100001000002000220008000800020000040000002000008000000000080040000000000110000004084004001000101000000400000000000400400000800800080001020000040220000000000040000100084020048000401000004000080000020000800000000000000880408000000000000000498002000000000000408000000080001000c0800400100000300011008800020004200002200000000010410000000000000001000000400002000000000000000000000400008000000000000220000040080084100000000000000000000000420000000001020040000004010000000280000000004000002000000020044000000000001000100800000010000000401000000000800000080000008041080000000000000000000000000000000000000002000080000000000800008000000201000c00000000000000404100000000000400000000000020000400000000000000004000000200000000084090804001000000300000802000000000000400002020000020402000000000000800820000000000000001000000000000200820000508000000008000001000100084000200000000800100400000000000000002001002884000000000000000000800000000080000000000000200000102000040000044000000000000000000000000100000010000000000000008088000000000808000000000000020000000002000800001000000000000000000020040000008020000200602804000000001000840000002000002000a1000000040040004000020000000010000080008000800030001000000004000000001000000000000000000000000000200000000000000020200000000000000002000800000000004000480001020000002000000000000400000080900000000000000800006100000000000000000000000000000100000020000000002200000100000080000000000000002000000040002000000002000000000000048010000010000040000000000000001020100000000008004800000000800000000001000100004100000000000800000000040200040000000000000000000001010000000000800000000000000001000000000000000000800000000000000001000000004000000000000000000000008000004000002000000000000004400000000000001008000100000c0000000000004004002080000000000800000000000000010000080001000000404100800040004010002000000000000000000080000000000000000002010000400000002000100000100200100000000000000000004000000000004000000000200000020100001000000000000804000000000000000000000000004000000001800000001000040000420000000018001100000210400202800000400002008000014020001000000000001000200000000000000020000000020000000002040000000000008018002020001000000000000000080802000000042000200040100800200800102010000000000010000000000004000001008000400800000000000040010400000000000200082200000000010000000000000000000000000000004000018000004000200000000000000080000042008200000024810000100808000000200000020802000000004000000000040800000024000000408000000000001000000000400201101000000000000480040004000000000000000000000000000001800080024018000400000400000000000080000000000000000000084000000000000000010001000000000008000008200400080000000002000000040000009800000000801000000000000000000102018000000000800000000000280020000801000c00800820000000004000000000000020000000404000800000000000000000010000100000000040000000000008000000000800000000000000000100000000000000c0400000020000800000000001040000000000000000000000002200000000000000120000044000000400000001002000000001000600002000000080000008100000000000000000000000004020000000000020040000002000480000001000800000000200000040000000200001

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
private def omitHi0 : List ℕ := [881408921,881408982,881408992,0,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0],[881408812,881408931,881408992,0,0,0]⟩,⟨61,[0,0,0,0,0,0],[881408525,881408873,881408992,0,0,0]⟩,⟨119,[0,0,0,0,0,0],[881408101,881408644,881408992,0,0,0]⟩,⟨348,[0,0,0,0,0,0],[881407283,881408449,881408992,0,0,0]⟩,⟨543,[0,0,0,0,0,0],[881404879,881407826,881408992,0,0,0]⟩,⟨1166,[0,0,0,0,0,0],[881402197,881406045,881408992,0,0,0]⟩,⟨2947,[0,0,0,0,0,0],[881397335,881405144,881408992,0,0,0]⟩,⟨3848,[0,0,0,0,0,0],[881389409,881401183,881408992,0,0,0]⟩,⟨7809,[0,0,0,0,0,0],[881382973,881397218,881408992,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0]
private def omitHi1 : List ℕ := [881382973,881397218,881408992,0,0,0]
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

private def omitGroup2 : List Step := [⟨11774,[0,0,0,0,0,0],[881374415,881394747,881408992,0,0,0]⟩,⟨14245,[0,0,0,0,0,0],[881355783,881388660,881408992,0,0,0]⟩,⟨20332,[0,0,0,0,0,0],[881325626,881376115,881408992,0,0,0]⟩,⟨32877,[0,0,0,0,0,0],[881300812,881358503,881408992,0,0,0]⟩,⟨50489,[0,0,0,0,0,0],[881267338,881351301,881408992,0,0,0]⟩,⟨57691,[0,0,0,0,0,0],[881219147,881325029,881408992,0,0,0]⟩,⟨83963,[0,0,0,0,0,0],[881184784,881303110,881408992,0,0,0]⟩,⟨105882,[0,0,0,0,0,0],[881128374,881290666,881408992,0,0,0]⟩,⟨118326,[0,0,0,0,0,0],[881048957,881246700,881408992,0,0,0]⟩,⟨162292,[0,0,0,0,0,0],[880949823,881211249,881408992,0,0,0]⟩,⟨197743,[0,0,0,0,0,0],[880778694,881147566,881408992,0,0,0]⟩,⟨261426,[0,0,0,0,0,0],[880606535,881040120,881408992,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0]
private def omitHi2 : List ℕ := [880606535,881040120,881408992,0,0,0]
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

private def omitGroup3 : List Step := [⟨368872,[0,0,0,0,0,0],[880506445,880975407,881408992,0,0,0]⟩,⟨433585,[0,0,0,0,0,0],[880393865,880940030,881408992,0,0,0]⟩,⟨468962,[0,0,0,0,0,0],[880274668,880862827,881408992,0,0,0]⟩,⟨546165,[0,0,0,0,0,0],[880141469,880820833,881408992,0,0,0]⟩,⟨588159,[0,0,0,0,0,0],[879645692,880729628,881408992,0,0,0]⟩,⟨679364,[0,0,0,0,0,0],[879097973,880325056,881408992,0,0,0]⟩,⟨1083936,[0,0,0,0,0,0],[878714095,880181909,881408992,0,0,0]⟩,⟨1227083,[0,0,0,0,0,0],[878385757,879941178,881408992,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0],[877799886,879853571,881408992,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0],[877189117,879355307,881408992,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0],[876711247,879242802,881408992,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0],[875936138,878877437,881408992,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0]
private def omitHi3 : List ℕ := [875936138,878877437,881408992,0,0,0]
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

private def omitGroup4 : List Step := [⟨2531555,[0,0,0,0,0,0],[875226875,878467693,881408992,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0],[874435903,878168174,881408992,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0],[873399114,877676721,881408992,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0],[872659372,877131385,881408992,0,0,0]⟩,⟨4277607,[0,0,0,0,0,0],[871391715,876936979,881408992,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0],[870082528,875863728,881408992,0,0,0]⟩,⟨5545264,[0,0,0,0,0,0],[869352215,875627792,881408992,0,0,0]⟩,⟨5781200,[0,0,0,0,0,0],[868599085,875133415,881408992,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0],[866615831,874874662,881408992,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0],[862846105,873150161,881408992,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0],[860041445,871104936,881408992,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0],[858886924,870345501,881408992,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0]
private def omitHi4 : List ℕ := [858886924,870345501,881408992,0,0,0]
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

private def omitGroup5 : List Step := [⟨11063491,[0,0,0,0,0,0],[857670017,869950415,881408992,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0],[855533558,869128594,881408992,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0],[853758112,867813956,881408992,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0],[850815123,867353148,881408992,0,0,0]⟩,⟨14055844,[0,0,0,0,0,0],[846694007,864870967,881408992,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0],[843297238,863232032,881408992,0,0,0]⟩,⟨18176960,[0,0,0,0,0,0],[839657055,861474198,881408992,0,0,0]⟩,⟨19934794,[0,0,0,0,0,0],[837118597,859591849,881408992,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0],[834405159,858935740,881408992,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0],[830899913,856878411,881408992,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0],[828704461,855430494,881408992,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0],[823974414,854682959,881408992,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0]
private def omitHi5 : List ℕ := [823974414,854682959,881408992,0,0,0]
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

private def omitGroup6 : List Step := [⟨26726033,[0,0,0,0,0,0],[813688472,850700447,881408992,0,0,0]⟩,⟨30708545,[0,0,0,0,0,0],[805418051,844397017,881408992,0,0,0]⟩,⟨37011975,[0,0,0,0,0,0],[802438672,842430026,881408992,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0],[799342475,841417638,881408992,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0],[789318776,839333829,881408992,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0],[777652615,831393939,881408992,0,0,0]⟩,⟨50015053,[0,0,0,0,0,0],[767257971,827667668,881408992,0,0,0]⟩,⟨53741324,[0,0,0,0,0,0],[759184780,820999295,881408992,0,0,0]⟩,⟨60409697,[0,0,0,0,0,0],[754896965,819594477,881408992,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0]
private def omitHi6 : List ℕ := [754896965,819594477,881408992,0,0,0]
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

private def omitGroup7 : List Step := [⟨61814515,[0,0,0,0,0,0],[747501846,816711480,881408992,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0],[736611330,812199358,881408992,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0],[725167303,805820964,881408992,0,0,0]⟩,⟨75588028,[0,0,0,0,0,0],[714785594,800755331,881408992,0,0,0]⟩,⟨80653661,[0,0,0,0,0,0],[705782327,795439255,881408992,0,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0]
private def omitHi7 : List ℕ := [705782327,795439255,881408992,0,0,0]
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

private def omitGroup8 : List Step := [⟨85969737,[0,0,0,0,0,0],[696343543,791752064,881408992,0,0,0]⟩,⟨89656928,[0,0,0,0,0,0],[682497984,786000471,881408992,0,0,0]⟩,⟨95408521,[0,0,0,0,0,0],[670169165,777906505,881408992,0,0,0]⟩,⟨103502487,[0,0,0,0,0,0],[657076098,773671652,881408992,0,0,0]⟩,⟨107737340,[0,0,0,0,0,0],[0,764813438,881408992,0,0,0]⟩,⟨116595554,[0,0,0,0,0,0],[0,0,881408992,0,0,0]⟩]
private def omitLo8 : List ℕ := [0,0,0,0,0,0]
private def omitHi8 : List ℕ := [0,0,881408992,0,0,0]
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
private def insertLo0 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi0 : List ℕ := [580186038,734941804,881408992,1025188780,1156081997,1284505600]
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

private def insertGroup1 : List Step := [⟨128423603,[0,0,0,0,14155902,1283981312],[548136016,708609641,863365407,1009832595,1153612383,1284505600]⟩,⟨130893217,[0,0,0,0,14155902,1283981312],[509683553,679029233,839502858,994258624,1140725812,1284505600]⟩,⟨143779788,[0,0,0,0,14155902,1283981312],[471722071,653463341,822809021,983282646,1138038412,1284505600]⟩,⟨146467188,[0,0,0,0,14155902,1283981312],[430001028,618189259,799930529,969276209,1129749834,1284505600]⟩,⟨154755766,[0,0,0,0,14155902,1283981312],[393281510,584756794,772945025,954686295,1124031975,1284505600]⟩,⟨160473625,[0,0,0,0,14155902,1283981312],[355576752,553755135,745230419,933418650,1115159920,1284505600]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi1 : List ℕ := [355576752,553755135,745230419,933418650,1115159920,1284505600]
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

private def insertGroup2 : List Step := [⟨169345680,[0,0,0,0,14155902,1283981312],[305575880,524922432,723100815,914576099,1102764330,1284505600]⟩,⟨181741270,[0,0,0,0,14155902,1283981312],[252945756,487317150,706663702,904842085,1096317369,1284505600]⟩,⟨188188231,[0,0,0,0,14155902,1283981312],[198967118,441133987,675505381,894851933,1093030316,1284505600]⟩,⟨191475284,[0,0,0,0,14155902,1283981312],[132102827,390442402,632609271,866980665,1086327217,1284505600]⟩,⟨198178383,[0,0,0,0,14155902,1283981312],[63558068,330281210,588620785,830787654,1065159048,1284505600]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi2 : List ℕ := [63558068,330281210,588620785,830787654,1065159048,1284505600]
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

private def insertGroup3 : List Step := [⟨219346552,[0,0,0,0,14155902,1283981312],[3225601,282904620,549627762,807967337,1050134206,1284505600]⟩,⟨234371394,[0,0,0,0,14155902,1283981312],[0,237596995,517276014,783999156,1042338731,1284505600]⟩,⟨242166869,[0,0,0,0,14155902,1283981312],[0,172762962,479763864,759442883,1026166025,1284505600]⟩,⟨258339575,[0,0,0,0,14155902,1283981312],[0,119360396,431102537,738103439,1017782458,1284505600]⟩,⟨266723142,[0,0,0,0,14155902,1283981312],[0,29157839,386083538,697825679,1004826581,1284505600]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi3 : List ℕ := [0,29157839,386083538,697825679,1004826581,1284505600]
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

private def insertGroup4 : List Step := [⟨279679019,[0,0,0,0,14155902,1283981312],[0,0,308836858,665762557,977504698,1284505600]⟩,⟨307000902,[0,0,0,0,14155902,1283981312],[0,0,242812653,615837760,972763459,1284505600]⟩,⟨311742141,[0,0,0,0,14155902,1283981312],[0,0,153494619,554554794,927579901,1284505600]⟩,⟨356925699,[0,0,0,0,14155902,1283981312],[0,0,91798039,510420318,911480493,1284505600]⟩,⟨373025107,[0,0,0,0,14155902,1283981312],[0,0,28068208,464823146,883445425,1284505600]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi4 : List ℕ := [0,0,28068208,464823146,883445425,1284505600]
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

private def insertGroup5 : List Step := [⟨401060175,[0,0,0,0,14155902,1283981312],[0,0,0,429128383,865883321,1284505600]⟩,⟨418622279,[0,0,0,0,14155902,1283981312],[0,0,0,404822605,847750662,1284505600]⟩,⟨436754938,[0,0,0,0,14155902,1283981312],[0,0,0,379737047,841577543,1284505600]⟩,⟨442928057,[0,0,0,0,14155902,1283981312],[0,0,0,327965955,822665104,1284505600]⟩,⟨461840496,[0,0,0,0,14155902,1283981312],[0,0,0,274568871,789806451,1284505600]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi5 : List ℕ := [0,0,0,274568871,789806451,1284505600]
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

private def insertGroup6 : List Step := [⟨494699149,[0,0,0,0,14155902,1283981312],[0,0,0,232859030,769268020,1284505600]⟩,⟨515237580,[0,0,0,0,14155902,1283981312],[0,0,0,204487600,748096610,1284505600]⟩,⟨536408990,[0,0,0,0,14155902,1283981312],[0,0,0,175252150,740896590,1284505600]⟩,⟨543609010,[0,0,0,0,14155902,1283981312],[0,0,0,130518071,718861160,1284505600]⟩,⟨565644440,[0,0,0,0,14155902,1283981312],[0,0,0,92312033,696162511,1284505600]⟩,⟨588343089,[0,0,0,0,14155902,1283981312],[0,0,0,68936989,680655122,1284505600]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi6 : List ℕ := [0,0,0,68936989,680655122,1284505600]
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

private def insertGroup7 : List Step := [⟨603850478,[0,0,0,0,14155902,1283981312],[0,0,0,12236709,672787467,1284505600]⟩,⟨611718133,[0,0,0,0,14155902,1283981312],[0,0,0,0,623954842,1284505600]⟩,⟨660550758,[0,0,0,0,14155902,1283981312],[0,0,0,0,581075616,1284505600]⟩,⟨703429984,[0,0,0,0,14155902,1283981312],[0,0,0,0,572255285,1284505600]⟩,⟨712250315,[0,0,0,0,14155902,1283981312],[0,0,0,0,554366038,1284505600]⟩,⟨730139562,[0,0,0,0,14155902,1283981312],[0,0,0,0,526902953,1284505600]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi7 : List ℕ := [0,0,0,0,526902953,1284505600]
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

private def insertGroup8 : List Step := [⟨757602647,[0,0,0,0,14155902,1283981312],[0,0,0,0,498672321,1284505600]⟩,⟨785833279,[0,0,0,0,14155902,1283981312],[0,0,0,0,489089099,1284505600]⟩,⟨795416501,[0,0,0,0,14155902,1283981312],[0,0,0,0,429736104,1284505600]⟩,⟨854769496,[0,0,0,0,14155902,1283981312],[0,0,0,0,409232799,1284505600]⟩,⟨875272801,[0,0,0,0,14155902,1283981312],[0,0,0,0,377788987,1284505600]⟩,⟨906716613,[0,0,0,0,14155902,1283981312],[0,0,0,0,334555161,1284505600]⟩,⟨949950439,[0,0,0,0,14155902,1283981312],[0,0,0,0,278360005,1284505600]⟩,⟨1006145595,[0,0,0,0,14155902,1283981312],[0,0,0,0,231638151,1284505600]⟩]
private def insertLo8 : List ℕ := [0,0,0,0,14155902,1283981312]
private def insertHi8 : List ℕ := [0,0,0,0,231638151,1284505600]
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

private def insertGroup9 : List Step := [⟨1052867449,[0,0,0,0,14155902,1283981312],[0,0,0,0,170969452,1284505600]⟩,⟨1113536148,[0,0,0,0,14155902,1283981312],[0,0,0,0,120576834,1284505600]⟩,⟨1163928766,[0,0,0,0,14155902,1283981312],[0,0,0,0,81674477,1284505600]⟩,⟨1202831123,[0,0,0,0,14155902,1283981312],[0,0,0,0,41804989,1284505600]⟩,⟨1242700611,[0,0,0,0,14155902,1283981312],[0,0,0,0,14680190,1284505600]⟩,⟨1269825410,[0,0,0,0,0,1283981312],[0,0,0,0,0,1284505600]⟩]
private def insertLo9 : List ℕ := [0,0,0,0,0,1283981312]
private def insertHi9 : List ℕ := [0,0,0,0,0,1284505600]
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
private theorem mask_exact : FourthExchange.GlobalLow.slice terminal.bits terminal.offset 1283981312 524288 = modelMask :=
  by decide +kernel

theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = R86RankSplit.branch 1284505599 2 lowWeights highWeights (1283981312+i) := by
  apply bitViaTerminalSlice terminal modelMask 1283981312 524288 i _ inside mask_exact
  have clipped := insertGood9 5 (by decide) (1283981312+i) (by change 1283981312+i≤1284505599; omega)
    (by change 1283981312≤1283981312+i; omega) (by change 1283981312+i<1284505600; omega)
  have lowOrder : [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] = lowWeights := by decide +kernel
  have highOrder : [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] = highWeights := by decide +kernel
  change (expanded terminal).testBit (1283981312+i) = _ at clipped
  simpa only [selectedRef,shared_reference,lowOrder,highOrder,R86RankSplit.branch] using clipped

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro i inside
  exact HighBand.result i inside
