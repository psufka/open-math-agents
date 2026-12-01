import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def modelMask : ℕ := 0x800042000000000000000000001000800000200000800000000100000000000000004000008000000004000000000048000800000800000000000600000001044080000000020000004100000000004100200000800000000000060003000004000004200020002000100000100000002001000008a04800008000000220204100008000001110000000001000000000080104000020000400400004410100490000000000000000000000000001000421000000280104041002008000000000000044100000000000000000000000000100000218001000000000000000000000804004000c00200008000008004000000000500000080000000011028040000001100000000400010080000000008000000401000004000000060010000a000000000000020000000000104000000100800080000000144040000000000408000020010080000008000000010000000040000000000000004000030000000000000000000800002000000100000000000000000000000008000804000201000800800000000204010400200100052000020a0000014001000000001000100040000000000080000001404001c82400140002100000000000008034000002001102000030010200400020001000802020000000100200000000000002000000000000006084000002200280010400000000040000448000001000002000000000100008000000008000000010000000000240800000000000800a00010008108000000000000000800408300000000000002100000004000280000200080010010000200000004000004000200090004004000003000000002004000002004000100044000000000200000000000000000002201000040002040000480042102010000000000000000c0000081004000002040000000000000000000090000058008000000000000005004000000100000200100002a010040001100040000000400000804004002000000040000000c020004000010000800000000000404000000200020040026002000000102800000002040100000082400020000000000800000200000600001000000020000200000000000000100004002000000048400000200020002010000800000000000121000820000018000000080800000040000000801000800500010009000000400000004010000000400010000000180002000000200004000000000010000020000400040000208008080080040001801000300002004020040000000000000002000410600011000a20000000000100081000000000010024010c0000800480200800000010000800408000140000100100008000800000000000011000100000080000004000200010000000020002080000000000800400004020008800000000000004810000000000002c04000100000000000000a00048400000004001001060000000040200008102000000000000000000000000000200000000002000000000400400000000000000800000000020804000000800008880200001000000000010000000000200000000000022000080004000000000000000000000080000008008000c000000000008000002000048000010000000000002200010008016400001800000000000000004010000000000002000000008020002020000204100000100000000000000804004000001300802604000000000050000000004000000000100000000020000000200000000004000020081000000000080000800000000000010280000000021041020400200008000018000000480080008080000400012000040040040000001c0040200000040000008810008080000800020020404100802040042004000008000200000001880004000000000a04010000c004160060010000000400900200000040800080400050004000000000800010000004000002010000000000000002000040000000100444000000000000400200800000000008040000081000010000000088080080080000280000000000040000010400090000000800000000000000004000000080200200010000020008040800000012022000000001204400000000442000100000000010000400000000000001000280000008000000000100020020200001044000800104000000008000040080010000000108000223001020080040100200000080010400004000002000200000040000000800080000000001000000020840000020000200000400000100008000000000000000800000000001000050000000000010020d800c00000001000002200201000000420000002300000100000000880020000020148000000120000400000000100000000000000008002000080001000000000000800002000100000100000410a001000021000008000000000100000000000010000020901440000000001000000000040200000000028000010000000000100400200d000000010008000000002081000000040001022002100200002020000a000000000021040000000204000000009000a800000400200000000000000100000060056000000000004400400000400010020080801000000000008204000040800c00010100280000000000002a0000000240014100000400000000000021000000040000320000000018000000000002008800000200008020000808000001000100000000024000000000040110100000020042000020000220001400040000000008000100020080004000000000000000000110010000002000800040802000000038000002000000040000008000008002201100004000000200080020800000040080100200000000001000001680000041000000104002004000800000060001000040000000210020000000020000000000080080044020811010000000000004008000000080000000102001000004800000000000000000000000008000008000000000008400c0000004000000000000a00000000200020000c088004400000400008000000080000030000100008800040101041000000010001004000405000000000211214008000050212000002809000000140402000000000000400010000000002000020000001000000000400204001000000400000240000440008103000400000008006c80000100000800000210000000000000000002049000001200000004100100080000820000020000002040000200a00000000010c08421008000100000000000080004010010000004401004000000082400900000200080080000002000b081440020001040010000000000000040000000000000000050010008000080000040000208000018020000144000801108000000000000120008002001000000002100000000400200000049004020040000000010200000200802000020200002000000100000400000000400200000c00080100000000000000000008400000000000000081000000000001000020000000000008000000060000000000000010000000000002800100900240000020000000000000402100000400000000020000000448100000000001000000000000c00080000000040083a000002000000002000002000000002000010020010420000000020001080800000100210000000000080400008010140000c200000000000400800800100000000008000080001000000000000020000200080000001000200000400011004404482000280000020010030000000000000080000001000000088080200000008020000000000004001800400000000020000000002040001008008000100000000202120000000000000010100002000080200010900108000080012000100808000400100c000000008000800000280000010004000000000004000000200000800000002000004800000082040000000180120000000000000404000800000000200000009004900000000040800001000000008100010000800040000000000000008000000000020020200000002000008000000001010062008000800040000101000000000200000011000000280000004400400080000803000004000001000000000200000000000220000000800100200000000480020000004082000280208000000008000000000080000100000000000000400301000a0048000000000000001040028000000400000000000000000800000000000002000080000001800000080040812080008000018c0408000032000000000001000000000aa00008000202002000000802000000000022040020000000000000100002000200000001000000000100004004800000020800000100000000400000001000002000020040410000000000080020000000000002000200000400000004000000000040000000000000200000400190000000100000008000010400001000000480000000010040000000008000000000000000000040000000180000000010200002021000000000080020000008060001000040000000100000000000020001000000000018800000000100000404000400001080000000000900000000000200c00000020880012004000010001800000000000000000040020080000000000003a000004100004080007000000000684480000000140000080000800000000000000200000000180000010040608402001400100000020400034000002000001800200000009001000000002020000040000000000000c00004900004100008000004820002000000042000000000080400000000008040008000000008100000040002020020000080048004101800000200000000000040001000100400000000200000040001000000000120008000000024000004880014000000001200220000100080040000020040200008000000000000000002000000002190000000000820400040000000180004000100000002201400100000008020010000000020000010100004000800000000000000000000000010000000008300020008001000080000000200000000000002000200000009030000000110000000000000040200028000008040000000040020000100400000000000000000000084000000800028002800000200000000220000100000000000104010000104040000000040a04000001000000000020100001000000080201000000000000000020000300800000090040000020010000020000001008400000000000808042000010020000000100000000000000000000400000000000040000000000040408401000000400001000000440000002048000000080080000248000000280000000002400000004000200800040000080000000028000800081040000100000000300220000000020000000000002000400000020000000000000010000000000800000000000000000000000024000000000800800000010002000000000000150000000140800100000000140000000000000080000000000000400000000000140004000004020000000000400000020100100000100000008000000000000000000041000090000000048000008000080000080144000000020000010000000000002000000202000201a00000000020000880244000008000802100000080000000000000020000000000400000000000000000000000000008000000010008000000200000020010000010000001400000040006200100000000400024000000000006000800000000200200400200002200000040800000004000000000004000200082004000001000000050040000048000000400000000028040000000000400012000800400000009000000008002000080000000000000000000040008000020000020081002100200000000000000012000000001000001004000000000020001a80010000000001083000000400100800000000000080120414000000000000010200010000001000000400000000000002000024000200000400210000400000100002008000000000000060041000000010010024002004000000a00104000000000000008000002080000000000400000200002000100808000810801000000001400000800002000800640000000000400c2000000004010000000000040000100001008000000000000000002040000100400000003000000008120100800c0020000100400040000000011000010a0400000004020200000000000000040004040000006000008000000008800000000000c00000000000000004000010400000000000000000002c0000000848002100000000000024000020000000001000040000000104800000000020000000100004020000000002000080000820000020880100080000000200012000002040000000804008000010000005010001000000000400008000020020000040000000000000000012000a800000000000202c00200240000108004000080001002000000080085000000020000040032000000a8000000000200004010000000000000000200080000020001000000000000201000400004404244000000000910000000001020000a0000000000002220000808800040002800000000400000010000000000002000000000000000000000000081000008402008104000000108000800000020080004000208000008100100000021102200110000004000800800000800000000000100100000040000009002000000000002000020002000210084000000000000008000000000800000000000000000110000000000400000000000000300000002000000009000400200300000000080800020009020000000000000000001000000002400004020022402000000004000080000000000010000008024400000800800011100044000000080000045020000002005200001000010008000004000008000200080000020041000000000009020110008000004100000000000400040010400080000000000002000000001c0028040010000800400084000020005000000000200000000004010050001000801800900000080400020000101000000001002000202000040000080008000090020081008200000001200000200104001000802004010008000020000000000040160000000148000400008800440080000086880000800000000000000500004000001000400040000000080008100010040000004001800000040000000400000000001000000000000000000210200010040008020000890800800010000000000230000040000014040800000000002000800000000000400000000000000000000100000000000200000001000000000008004000002008800800000000080020000200008200000010000040004000000000000000000042100000100000000000000000000000010000000080040410000000020000001000004000008000204000000000000100000010080000020000801004000001000000000020020000400012000800404000000200000010000000080000000000000100001000010020008300000200000000110000002000000020000080104000000000000002000000000100000820040002000240418200018000000040000000084208101004000000000080001000202808000400600000008000200000000000024200000800080000100020080000100100000028010440080880000040008000000040000000020080201000000000001000000000441000000000081000011000880208000000000000000040000000000000000000200843100000404910200080001300480000000144410000400004001000000080000001410000200010080480042000001000000000000200000000000000000000000080008400000005000000100000004000021000002800000400800084020004204000040000084c00800000000100010280000000000000000000002400020000201002010000000000000060040000000000000100000000020828084000000000004000010000000180000100010004000004100001000000000040000000010010000000008000210800405000000100002080000000000000000c1800a0000003040000014000080080000100000000c08000001000400000000000080800020010000002000000000000c000400008000202000000002082202110000080000000000000200000004000040020080008618000093000001000410100100000800000000000820000000100000400000000040001000000040000000000000000001000c804000400002400000000000008002002808001000000000000000000000000012000004000000000000000100018000000100000000008000800804800440000000001008000008000000000010040000000104000000040000010004010000002008000000000020002000810000000020002840000000011500000000000000000000000000001000401001800001000004080000200020002808000820000200000000000000000000000000008840000000000000500210020200100000800800000400000000000080000000800000000008800000080000000200000100020000000000002108000002000000000400000000080020000010000004000000200448800101110100000000002001000000000000000000008000000400080000404100000100000000400000c00050040000010000000a000000800000000000000000000000000000000002000080000001000000000180000080000000002100000000000000000100000100008000000008000000002c00010600090000000000000400001000000081000000200000020400000000000000000000000800010042800040001000002004000408008400802000000000000440000000000008004080000c00000000000000000110000008000004001020000240000000220000000001200000200a00000000000000002009060000000000080010040000000014200010000000000000100000420000000001000080800040000309000002000010100800000001000090040008000010014000000000000000000100000000000000018000002080000000001000100000000040040002000002000100000005500100800600010000000024003020008000100600010000000000000068000000010000004000040a008000000000000800000200044000000880000040002000d010000004000001000002000010100000000000004002401002201006000020000009008000000200801040004000000000040000800000000000007005000002000400000000000000118000100020c000040000008809000000000100040200000000001000100002000000000000020200000002000080800480000000000002000000000000005000820060006000000000400000080000000000180020000004004002000001200000008010000400001000000002001102400001a000060000440000000080000000000010000008001000000000401002000000100004080000020400044000001080080000000400008040020000000000000020000000000300200000000200000000404400010000080000000081000000000000140084000000900404400022002082040154009000800000001800400000000200880400004006000004400400200000002000800000000400000000040400040100001011220010008004210000000000001010000504022000000000000200800000000000000001000410000010000000000400000000024000880000002000000000201000001000000082002002000020010000840000024000000400000080100100400000000000024000080088404022400400800800000000001000001000000000000400100001086082120418000000108480200010001011000400210000010800000000000000010101000008000100000000040040000000000000408000000000081000000000000200002440012000000000806000002000048000013040000000400011000000000000000008004001000000a00010000000001000840000020004000000000000000000000000040004000000020000800000401000000008004000100000000010080000080000400000000100000100000810000000002000c014210000200000000000040000000000020000004000a0120004001000000004200200040000000000080440001020001000000004002001000400900808010000000001000010000408000200000010000000800000000020000002000000003002801000800004000020080000000000000400002000000a000000100000400001900000000000000000200004000000204000000000004001000120410000000000000200000000020120000000030800000009002000000000000000000000000040000010000000000000000000000800000002002000000008400002300000240000000000040008012000000c00000000000400004008809000010010000804000002100000a001600100800200000000048000000002008800000100000000000200000000000400004000000000000000000000020000100006200800000082020800000080000000000000000000800000000000000040400000208000400000000c0000100000220010020021001000000044000300000000000082010001000003000000100000000800000400008000000000020000001006401000000000000000002000400000000040c0208000080000041002000000020044400100440000020010000008000000004000000000000000000600000000020000009000800000000000004100010800080040000000000000c00010000000000000120001010004000040802000000080028000210080000000120008000801e0000000000000100400000001000000006000020400000403000000242c00000000000100000280400220000400000000008000000200000000000000030050000100000000000001000800082000000800040000000001000000018000000000000062000004000004010000020140442000000000000000000000020100808000000000000000200000000000404040001000000800000008000400000000000001000008004002200004000000040020000800000000000000040001440000000002002050020020002002000400000000028080000000000000000000010000001000000001000000004000100004000010000802810000000000002200000000000000000800000405000000100000000000020000000000008802000010000000000004400004000000000400100000000100000040000010000000100000100080000001000000000000040000080200000800000a0240020004004400000040000001000000020482020180200005060800800000000000080000000000000080008000000000000000028010000280000100004000020008000402040000020000000104801000040020080000000002000000004024880000000000024080000000000000000000400000000000808000000000000010000040044000008010004000000219880000002600800000000021100000200800208000000402100000080000010000000000000000008020000000080000000800001000410000000004000040800400840008004000008400005000800000000300040000010004801000000004009040400001000000000000200000000000000400002000000000000000440000010000040000000000800c20200104000000000200000000018000000000000000800000020200000000000000000008001080200000000200210011040000000020000020000000010200080000800000202000012008000000000c000001000000000010002000060000000000080000000c0000108000004000000000902080090000000000000000020000000008000000000001000000040004000020024800080800000000200024011000000100030000010084300808002001800800040000010000008010028000002000000000000010400000000200003000011000004200000000002000010040200040811000205200208001000000a00000004000002018400800000440000104080000030000001040000000000000080000004011020000001010000001000802405000000110000000080440000000000010100000000000020040c00000000000000021000000000000000000000000000408064010000000000204000000a0010200010002000000000000000000010000000c0200300020004000000004082019000008010000100001000000000000000408000002000400000000008000008000005002010000002000002002c000000800002820000800800000200001000000001010402000000000020400120000000008000000000000800080040000008000000002060040000000000000010280080000000002080000000002000000800010100000000400040000000000008800400100000000080000200020008400000000011080050c0000000000044112200000000000000000000020010010000000100000005002000400000000014000020201002020000000009000004000c0008020410000000400000000800204100100050000004001400000802004080000000000810018200800043000000021000000100420080020000000800000c00800000040000000000040100080004480200001900000200812440300440100200000080010001008000200000000000180100000010000202000000000040080008000020000000020040001000006000000000000008000008000008000080002000802202080000000000800040000000008001800000010100000000000004100000000000004c020200082200800208000400000000028002090008004000000800001c002001004000000000140000200010000000001001000800800001000104400000200000000008010040800002040400000200010000000000004802c00010400001000000000000100000020400000000004100200000000000000020008000000108000000a00000100800000000408400000000000000004000000804000000000200048000000000000800000140000000000300510000004000001000002000000000020000000000008004100000090004001000010200c0800000004000210000100000040020100001000000000000000010000104000040008000001000000200000000000000208000004200000008001005002000000c010000000000000800220001200000902000005040008000000802000020400000020004208000000000000800800000080180020040080004000200000000000100000000102000440002000020080000008400000200000808420000004000000080000000000400200000006040040002000000300800800000020100404000000000800200204211000000400200000000400040000000281008800000040a020040000288000000000000820000080080000000000001000000800000000002000020010000000002000010000010008100100840008000000002020001000800400c01004800044000000810020080008000000000700000400001040000000000000200001800000000000000000008000040000400440080100800001c000000000000000080000000100000004000000000000000010001c0200010000008400000200000820000201000000000010011020000001100000000000000000080001000400004000000900804000003000000000000000010040004000000080010000000000020000102000000800000000000008000008010000220000000402804180200004000000060000000000084000010220000200000800100104000008020000000008002000000180022200000000000008100011040800004000000000000000044010000000100000000000604000000000000040800000000010400802000000040000008000000000001002001000c008002000208000000100000000000040080000800000040001000000800004000040000000001000000000000000802800a0210200000000001000000000000000200000000080020000000002401080020000400480000814004000000300000400202001400100000020010008000000100004000020210000100000000000000000000004004000000000080400008000200000040004000000802000000000800000000018000000000000002000000801020404420000001400002001008000010000000000000000080100000020200020000000000800010010420910000041020000080000000400001880100000200000000020002000028000000300000000000008000000200000000000040000002040000401010000000000000080000000400000004000120040084002000020000000000000000000420008000000018200040000c000000006000000010400200800400000000040000020000000004092800200000100248020000000001000800000802020001800000020700400080000000041820880800100200400000000100000088000004008404000001000080600300000008000210080000000000940004000000300100004000000024080000200100000000000000000000000001002000000000000000000000001000800008000010000800400008000000000080080002002002002004000000000000000000002080000000004000000000000000040000040001000000048000000000000000000100880000001000082000004000100002400000000000002000000010044000000020000203010000000002080900080030180010000001800000100840000100000800800000000008020000100a0000002000001000000008000200000000200000080000004000000000000810000000020000000880000001068000000000102002800000000000008040000000001000400008080000100400000098004400504800040000000880000000000000000080800012200924001000800880480050000104000002010000080810000000000400404000001000001000001100400200000000020000002080000000011008000000000108000000200200000014008000800000500480101000004800000010400000000001004200000000000000040002000010000008200000002800020000000000100000004000080000004000000000400210000002000000000100008010400000010400080048048000800000000c0010440000400010000000800000400000009000000040020000008000000000110000002000000000800010040000040000009200001026000100000008010144101040002001012000000000000084000200000000306c2000200180008024040000008038c020001000042000080000000200100200201000000310000000010000c0048082000418000020000000009000010000000020a00080040024002000200044000400000880000100086000000000000100800011004804400000000000080000080200400000000040000000080004002001000000001000010001202200000000100004000000800400040000040000c20000000000080040038440001000000000048404800040000001000200024808200000000000080800000080040000000200280004000000002000c0010080200812800880600828000080200020400030210000000002008308900000000209100004008000000000000400010800000000000000088040000010010a0000000000804200102010000040010002800000040880000000000022002005080000000000002020000020000000000000804000480000800040100000000040010005030000000000004000000040000800480040000011000000000040002000010000800058404002000001002000002000000200000000000000004000200000000201044040000010010010000000008000000200000000000400000000082004000000000c000010000000000000000100000620000000002002000010404048000a0014000000001000800000010800000082000000000080000000000041200000000000200000000010000008008002000000002000000120000020001002000001000000008010000000020028028080000024000000000800000000000c004000000000000000000013000210000008200000040000000000000201000000000020001000800010400000000040020080000000000001000004000000400020408000000088004020282030800010800004420c000000000004000040080000000000021000000000000280040020020010c8080000000000000000081100001500000200040024001000110040840000010010000100000000000820000000400000000008000004000002000002080000000008000000000000010000100008004000000040001010000100000006004000000000800000400000400000020042200000018100021050000000010000040000010000210000800000000900100a000000000000000408104020080004000008008000002000000100801908000201024124012000840200800224000200480000000040100000000000000000020400000840000000000000000002000000000000080004000000008000480000000400000000000000000020000000040000000008204004200000000000000008000018000000000002000000000600004220040084000008200000000000010808820000000180040000500000000000000000000100200000010000040002000000020004041000080804000000000000000008000000000000004002002114012000080010044802000000048000000000008000000000000000048402002000000400420040000000000002000000000000208000800000001000010000080016009800000202800000100000000040004000019004880042000400100200200800020440000000002001004020000000000000001200040008400004000000100800800000200009000020000800200040a00000200080200000000080008800000004000000000000018000000000041004000000005000000080000000080200081000800000800001001020000000020010c80000000204012000000000402400840008000240000000000800c10449040001200400004000020050041802000000004000848101000080040008020000000000480200000000000004012068000000000c000000000060020000004000206400030000020000000188000020001000400000000000080000000040000000000001001000000000000000090000000001000004010001008008000000028800040020101002004000000000400800040000040000000000000000002000004000000000c001000080001000020204000120000000100008000000000600400008200a00048080000006008100000000c0822000000000000404004040000000100002020000000010004010000800000020080680000022820000000908009004001800001000000000030000040000000000000100000009000000000010500000000800001008000000000304022444080800004000000220000000000040000804010040134400800000c000000a000000000200040802100004000800000200000000040000044000020100000400000020501000000028401024008000011200800000000a0004400010020000000000008c800000002040100c128400000000000000000000000000020001000604010000124000c4000000004000300000900080100010002080050000800400001403000000a002840000000008008001000080040000000000202000001820000000000000100004200040c01000000000001004420008008000080003020003000000200100000020004000c8000c81000008004000000a04000080000400000000800001040100000008200000000012000000086000000100000000010000040400080004000004000200000000000262040000054000100400000080001100000400020010000000000100010000080000000040440000000008010000000000004401000000000000000000000800008808008004000000000800000000010400008000000040800001002004080000000000000000420001000400001421900000000200000000000c0200000004000008000504010000000144002801008800080800000000048000000800000000000000000100a010001201000000044002000000100000400000000000004000000201020400001800004001010002000800000400420000080003000802000800800000000000000000000020000025009010000000180001002200004020086800000000c00000000800000000001000004000000001010000400000500000880000200000408104000008000000801000200000080000000080000000003000a2008000000014220000c950008000000000000800000400400000c000010108000010000000000000000008000000000018002000000000000408000000008001000000000020000000030004400000000000000000000000080100000100210801001000000000004000200010000000000020000000010800200820001020004001108100000002000000c004000100000000000002400020000000080088000000000000000000002000000200200000080100000022002100008000400200000000008800002200000000001003800008000000000000200804000000020001000000200084100000001000404080010000000000000000008000000000040000000000000000008200c0000000000000000010001000000003000000200020020000400000003000000c0000004000208000000012a04010020000000200000020c80004110000000400000000800080000000280000002400402000002000040000000010000110002000080002001000000c400002002010001000040000040100000200010800880000000000004000000000100000044080000001000a000011000000002200900200004000000000042010000100000003000000400200000000084000000010a4050005000080000000022100100000410000000480000200000080000020020000804040082004000040010000014000000001000000010080000000020022180000000000008020000000001008000020000020008000000000000400801000000400000001000000008000000810000001000100000000000000041004000004008000000000104001000040800000820000000000000004000000008400000000800408080010208000400000000000400008000008000004000004080008004008000001000010000002000007000008400008000002000021000000000a00000010c020000000000000000008040000042020100000000000000820a0004000020000000000420008000000400100200040000000400004000000080400000021000000000000000010001064002800000800000000000002001000000800000010008a0200080044002248000001002040020100300010000000804008082012000000000000040000000000008010000000000000240000010009008004810000000000000000000008000021200080000000020000080004000008800000000000000000000200040000000000000000000200000000000000002000040001400080040200000000008000400a20000080000010020600080000000000000000001000000040000000000c00010001009000060040000000004100001000000000d0000000000000000000004000000800400002000800802000004000000040000000040000200000000002000c0008000000080000020080000001800100000000000000000002000004001020000060002000000000100c080400080a000d00000900000000002100000040200020000000000000000000000040000400000000003000000000000000000008200004020000001002080008000000080000000000204000000400101000000040400000000200000000000000000000000008000200000100200020000101000080014000800000000001000080040000100400008010004408006100120080100100024000004001002000200013400080002002020000000004000020000800000000500000100040000150040800002010021000000000440000800008008000000000000000800000003010000000000000000016000000000001800000300000000000020000000000000008c0000000008080000040000000100000000000400000008000800020220002000000010080020000044010008800000200000000c080000a000000001004000001105000008800444006010002000000a04000000000c000011000000000000000000000040000000004010208101004000400000000000000000000000200000000010000000000004000001010000000000600100904501200400200000000000000000440000000880010001000000640000008000800000000a00000000000000060000102000000200000028002020004041080000400802010200000004000a000000000000040800040000004200480220000000c000000000881000208000000000200000000000000804000008000100000000000000000000000000000010000000000012008000000000000000400000000000000002000000420202400000000001000000000000002008000000000800000810000000000080024002080000000400000000220100801000010200202102000000002010820000000080080001800000000800000800000200402000200002008000000000008000080001800080000000000800000000102000015200000210001000000000800000002040000000420000800440000004008048200008000100100004000400800000000000004000000000080000002000000000000000000000400000014008004000000020880000000004801000001000000104000000000000020044010000000101000400009000000010400003000000000000000008002008001000100008000000020001000002000000000501400100000040100000400000000000800000080000000400040000000000000000000a080004008000000800000060200081000000080000140020002080080303000000810040200400000000041000000014000700040000000020080000020200010000000200000000010000306000200008000008004800a00019000100000000000080004041008101000012400000000000000000040000000200000004010c2100000020081000000004000a0000020000004008000000840000000100000000000080400000000000080000000000000000000400900010002001000000040000200000000110000008000020000000026002000004000110000090000000003000000000000000020100000000010400000000001800002000400000000048100002000000004000804000400000004080200000010000020000000004000c00000000000000000100000100820000004000c02020400002000000420008020060101000050c00000200000000100400000000000000801000001000000100000000004000020000000004000402000a0000000000010009000000000000140080000000800000800000020000000040000c0000000000000000002004800200000010200400000050000000000000018100080100000000090040000000002000000000020010002400000000020001001000000000080100200001001110000000020000008002000000200400200000000000001000000044200000100244000000000000000800000028240000102000000000000040040000000220000104000000000000000200000080100000000000000400000000000004204000000001020020008000000002000200000060200000000000000021008800000000000404000600000010000008084000100800000000400100000800208000000001000040008000800011000100000068020000010000020000200000000100000010000000002000400001000001000100400020008000000000010048000402000100000000020000e1002400000000000000020000040030000000009020020008800000000000000000020800800000004000820380100010020000004000040000084010200000009102000000000004144000008000c004020400000004820000100020010080000000000033001800000008200000100002110000000200000000000400000002800000040000020000002000010000800000000004080000240002000600020010000000000001400018040000004000010010000800000004000000000000000000001000212000800000400000000000000040002008400202000a01000800000000700040020000000000000000000080420800000140000000020000040201000000010000000000000000000008010001000012000010000040000000048002000090248200000000001000000004010000000000000000000002000c0000000000020000100020000c00002001000004000000020000120000000000000410600000040081040000008004028009000822080000000000800030080000040000000008002004000000000200000884800000000000000004200000004000200000020002020002040000800000401000000102000000020000820000800000000800204000080000800000004010000008000080000900401800003100050000000040000004080000900000082080020000000068200000000000000000012014001002000000000000000080000000010800000000090044800000000008000002000200080000010000000040002908000000008400020800004121100010000000221000800200000000000001000000002000000040004000200000002040000200010000020000000000000000008000000008000000040048010000100000800001010000000004000000080000000002000000000000080000080000080000000004101000000000c420040000400002402000000100004000000220000100000100008401400201100000000001000004000400148000000801000500004040010002000800000000000000040200000040000000000020008000020000900000180080000820000032000000001200000000200000100000008000800080000c803000009002221200000000008000010020c0040000000c00200050002040440300002040000003008104000050100080000000000000000000800200000400000000800000000814100000000010200100000080000000000000000000006000010100010020040004010000000200000020000080100008000000800000800000000020004000000001180000000101098000000004c0000400000000120080000000011001000200040000080000000000000200000208004240001000c0000000020000040802200400000002000080002000400100000000000002000100080000000008800004000004000000000200c00000040020000040000020008002000010800800408000004080040004000000010000000400000040080002002008002000102000000000240800880000040000048000004000000000000000080006008020002000000000000082000404000808c0040012000200010000000000860000000400002008010010002080000100500000000000008000020000000000000900001100000200080100008110000000c00000000001041400000020002000000008000040024400482000100040040800020100000000000004401000000000008010080060880008008010100000200000f20240000008040000001000122082000204000c000000201000000480100000000000000000001000000031000000000000000220040000c00200002400000010d080020408000008041204000000060000000000046001000800100000000090000020144000040001200008008800009100000000408000408001001804002000000200002020001001000001800000000000000800000a004008100040000010000108221002000108000000800000040000000080404210000000000000101004c000082000002000400010000008082000004004000200000000000100000000000040100000000400004200000000000014000000020083240000020000000000000040000000004840802000000060004000008002010010040000000000048000000100208000000a000000000080200101000040040010000040000000001200c00000004100400000000018000000000002008000000040000028020200000004000000a00000448100100020410000000000000000000480000400010100002c08104000000000000000200500000000000080000000000010400000002000801000010080010000002000010000000000001082180000000000000000000000040910a010800001000000800102200001040400042040004000000200040400204000000000000200080000000008000a0082020000004000000000000000000000000002400000000004100040000000601000100000000041020000000000080001800080001000080000000000000020000000802000010000001010001000100000008040683040000100100040000200020008000000000848020000000000104020000000100000004402000800000000001a80080014102000080400000000040080000680020980020011000000008010030800001000000100004010000080000000010010040004400000800050101000000088020000000000000002000100005020848000000000400006100022000002000100000040001008008010001004000000000000a0481a2000000000000200100000004000100400020c00044002000000010000000000020000000802000b00100100200040082000008020000040000000000002002080100000000000010400000002000000000100040000000000000000020400801800180008f000440100c0420c000020000141000600000001802100000020002008202080000410040400080490243400000000000800080000000082010200000000400040088400100000000008000000012200000100000022000000000000000808200000000000002c000c201040010001002000010000030000020010000000200000000120000008000000c8000000000069402800100c00000002100000020020400400002001000000010400004004000001000004000000000000004100002011000000000000200000000004400c2004200000030000841002000000080000000000000000002020300000000200000080040000802000040012000000000404800104020020000020008008000001000104100201000000003003022041000800000089000000000081020100000000000000001000000800000004010000080000000000010010000000000005800000080040200000010020000000004000001008000000202000010000000000000000002008000000000000020020001000004100000000000040400000000101180000000000000000840800000000000000000c0040400000200040000001000080000000c0000100000a0030022001002008000a000880000000000002040100000008000001000000000000800000000200000000000004000400000200000208080000000000000008000000000008400032000100040e400901210500000040020001040481000400000000000100001000000200000000000000200004082000000000000000000000000001000001000002002002000100020000080200400000000000281000000000000140001020000000010000000000000000080000000088008000000000000100000000000800000002000000080020000000022001400000000008220000000000002200002000400200000008000000080000022002010004800000000200000200000000800800001000002040400004004000100080000000000000000000004400000000020008020020800000004000000204030000000000400000000000002000000040002004000010004000000000000001002010004b0020000248000000000000009000000000000000800090000000000030000000100000000080008040200920100000004000040000000000200608000000000000000010080100006080000800080040200000000001440032040000010040040000000000010204001010050000208200100000090000004080002004041000000010000120008c000000010020010000002100008004000000400000000001000000000000008000010000000800000040000200000009000000000800120000000002014200200400400044000000000400800010800000410004800000600008008000000000021000800240800180000100028010220020001000880000040010000040000000000000000000000000404000080000400000000000020000000000000010000000200012100110008000001008000000600000000000000030010000000000100000000500100000000844000200000000002008121400000000404010000000000000000006008802000000000a010010000040040040200000080008040004000000800002000009002000000000000000002030a00000000001000400000000000000000020000800000400004010000060000000000400010000000004002000000400020000300000000000080808004000000130400110000000000006008000000000020040000000000000000000040000000000000880300000081202004000008000000000000000000300000100000040100000000001020000000400000000002000012080100280220001000090200200000000000000000000080008000000000000400100000120000088010002004800000000001200000000100010010000004000002000008a0200010035004001c00000042c0008008001244000001000010004000020000068001200080048120000a408040000001040004000000100002420000050000440000400100121244002020400444830040008004906100005040200000000100000000014000000104001000000002200000000000000102000a20042000000008400000000020c0000000804202200000400020040010000000000000808000000000000000000000030184000000000008000000001800000000000804200000600800800028002200000000000108040108820001202004012000010000000400000000000000000030080004000000000200000000000040000062008000000000c0002000004000004010040008040100000000000000400080040002088000000002000200040004000000000000000000080000200000000000400001000000000020000000000000050000000004021000008000000801001000000000104420000200000000040000080408000020000000000480000000000010001000000100000004000000000000100008000000000008000000000000000000224088000040001180800000100000008800000000000000000000000000a002000000000202000000000124000100000400010000100004000000102490400080000000000000800000000020000211104000800020000000000004000000c000000000000000000000001080041000000000040000000000000000090000000200200080000004806020000000002000080100400400010300408002000804002410000000000000040002080000020000091000000080010102000010300000080402001801000400000100a000400000000000001000040040000211000000000000000888002040000111204040000000000000000300002000200000010010008000000000000000401800000000048000004040000000000000000208000000000000030080040821010000008000040010000008c020000008c42400000000000000000000c040000200080000800000181080001000000800a00000000010040000000304104000000000000400808100001082002800000040000521040008002080000000000c000000000094004001000000000000000000000020000001000800400420080000804000000004020000000000021000000120000a0004000008000200000880400240000200008000011004002002000200004000020010040840001001200200008301000000000000000040020812000000008020020100000020000080000004000010000000000440810020010000000000000200004000004420000000008000200010400044040000001100000400000200003040000008004000008000802000200000004200000010000088100000000a021000800200000200000000021000000000200000200400000000100048000000080080010000002200010000008000040000000000000080020050001800210080200002040010000201100000000000010000004000001800000000010010000008002000808002000008000000000000000040040100000000000000000000088000400010001000020010000000000000140400010000082040008020208800020012403000004000000000000000004085000000000000800000000600002000000000000021400002200080010400104088400820100002204000420002000820020010000180000000081000400000200000180000000000004800000000040008000000000100000000020000000811010000001002000000080000008080000000001020014000800000064002000120000008000000000800000000000003108000000000061814000000000000000000c0000012000001800008008100000100020020a08000000004002800000000440100100480800010010000800004000400000040300800800000040100014002000000000000040000802004020000010000008000000000002000080000010000000084122000a00018000000000000040009000000008800000000000000002000100420000004000080002000000008000000004000000314100000000800000000080000000000080000048000008004041020000000000006008000000000018804004000010080008000002040000400000000000000000000408000000020000100080004000000000000810000000000002029000200480000020400000120000006000000000108000181108410040060009000000800010000e40040080020000000000000002010312000022a080020000000000008000000100000400008000400000000000404000180000100000001040083000000004208010000010080010000000000000000000010000880800009000000860804864080040000000000000100040000000220880000200a00400200000000010000011000802000010008000000000100a008002000000000400080000000000000000000000002000000000800050000000002000000010000400000004000400040000020200000c041000002000000010000405040100000100000000004000000024000000001000000084104000010040000c00020000008000010000000040000000000000040020008000000302000000000022000010000000000001000000002000404000040040000000000800000025000080000010604000000000000a000040020080440000000000000010800400002000000001000000000200000000c000008004008400810000102000004000000008000041000c010200001008802040088000000000100000000400000208004a000000018000800200020000080000320000c0000000000000190200000100082800000008000082201000220000441100041020008138000800000021040000200000008004000002010000000000000000090800200000000040010003000008000000200000800441000000000000000000040000000020c000800000101200000000000003002000000000000000000a0100004004000000000080000041000882000000000000000000000040c020002080001000000000400a00020000000004000900000000000006000000000000010040004050002009800000002001000080000000080080000004020000000402000000000c01020200000000006000800000002001000000000000080800000000000800001800308800000000020000002000000600080010040000800080100000410000020021801400400000000200020101a000100000000051000000200020000000000400003000000000000008008000004000000000000200000044000200000000000040000000000003000000000000020008080000000410140800000000000c00000200000880001200000000004000000080100210000842002002000000004100000000000800000001000000000800000002000000000204000e00000800001000100084000400088020800800000021000000000800002048000000000100000000400101000020400008208000000201000000000200020000000010001000000000001002a000100010400c0000400000000120000000000000000000090008800200000084002200000000000400000000002000008000001800000000100100000000400400020025000080000200100000408040010002088000042000000000000000000080000010100050044000000800000810000000400000000020000060000000001080000608000000000050100008202000000000000000008000010000000101010400000082000000000008104000040008006000000000000000010002060000000010000000000884000000080001000000080000004012000000000800110010000000000000010000010000002000002002000000000000000000008000040000820220000888200104240800000440000000000000000001800004001400000000008000000000002000000000000200400a000001000800100000000000040000040000000108000000000021210000000010020042000002040000200000000000000000000000000061410000400000000000100000000000000000000000000004080000000000200200001088000004800000000020100400000080002000204000008008000002084011004000000400001000000002004000000000000800800000000108001000040000000084400100100400002000080800040010000004108000000000041000000a00600000000002800000000000101010020000102000000000100218000001020000000011200010000000014400000002000200800000000000080028000002010000000000000000200300100008004800020010000104200001001000040080000044022020000000c000008000041801000000100000010000080040000000001040000000000880400000200088000000000600000010020000000080000000000062002000000000000002280800880000100000000000802080000000000008000000000020000000400101000002000800001800010000000000001000000000002000800000000000002000000000000080100080400000200000000000104000040011000000000000001a000180000000000001408040000812007000004000880000002000300000000200021500000003004004000001002000000081206000000000c1080400001084080000808000220000000802442000000280002000000000800011000000000000000a000004200080000000000140600001000020000100040200000000040000002200010200a0001880000000120120000108002004000000008400040000008100000000020000000001000080000000800200000000000002000010090000400030000200020000048840000000018040080040200000100008210000200000004001008c000000000000800000000000000000000000000040040081305000000000020000480000000400a00000000000000401000000002000000001044000000001004000000200000080060000000000000000000001000000000000010081412024000020040000000004000100200800220030000082000200000000201000000000080000010090400b2000400810800040010000000008800001000000002000400000040001010080040022002800000200000104008000080000002000082018000000400100004000200000180010200901001000002400808000000010000200088020000c00800200092000100040100020220000000020000800002000000d00000000200000000000000080000002000810a0400000001004000000200000000080000000000012040020008060000000000120000000000100000020000000020100020420400010002120000308400024000000001401000200000000000000020000002008008000000001000008000000080008200000000100000040040000000000220000000008000000008100020400000000008400010200010020040000000000000000500000001008003400000000000080400000000000000000000000000000084010000001008000000000100020000000000010000000800000000004000601000080000000082000000a000000018000200000300000000040000088000000041001001000001010000000021000000000020000000000000080400040020000000028800200000050002081000000040400000000808000000000000000001200110000000000102404000000000080000000000000040011000000081000002040004420001001000000004000000008000008c008000060008000000800200000000100040040000040000100a0200081220b0c10408000000014080000080400030000000000000000000000000000802000800000000000000010041000001000000904008000000000000000400000040000000200002200002000200000408000406000088800000400000040000800000106110080040200010400000040000080000004000000004000000000008100400000000000000002001080000002000000040000000010400000011001000000000200000400000a000000000080000800004020000200000000000000800000000420000010000002000000400000211020011080000040008200042008000000a100000000400040010000808040001000000208000000002004010408000100000004100000800800000080000000200800000000020050000000800000008000c000400400000020020000000040000080008804805004080e0000120001020080010000200000000000300004208020400000000000080000000548000080800280000200004080000000004000200000004000c6010400000000000000000000000884000000000200200001020880000000000400000002008000004000000000000200000100080000040040006008008100000a20000030140000000000000000000000000000000000000484000000484000004020011008000002a00200000004004008010420800808002000201000000ac1000001000000000000020100000000000000000a040400200000000200080006000000000210004020000060000040480120010000000400000000090a0011000b040020000000182000000405024800000080010104000001000010611000000000000240a0002000000012000000200c02004004080022000000048200402002050040001000080148010020880028006008808008020000400800000080000001400000000000008804280100810040000020000200009008008000900008000000500000500000000002003000400800000200200020000800004004001000108400000000000080000080000010000010a00000000011020000200000040000008404004000100200000000000000400000000000000000011041800000000000000001030000000000424440000400000000100080000000020000050000400001000000001000000020000000008088000010000400280200300000040008000080080004081008040101800080c000000200c00000000000041000000802000200000000080808000444042000000061000004800000a00a0010040020200000080000000002000400000000008000802180001000040400200000000000000008008040008002001000102000000080401088110000001000000a0000102020080412004000000004000001200000000002000000400000010000000004001000000020000044000000000400802008000220000008000400000000020800000010006000002081100080004250000008000010010000200000100100000000030000008808202008000000000001000001041000c00802000200000001040000e04420000000001114000000000202080000000001002001000201100000200030010000000410000000422000040000000008004010040000040002020020000008000000040000001000004010000000400040000000004024100100000800000802001200000002000004022000001000000400211000100000040000000048400001000000401e0010000002000002800000100004000000010000020010003008000084800800000010000000000110020020002002000800000000100080040000000000040000400000020000004000a0000010000000018100100800041020200030080006004000004008000000804000000020000010200040008448000000000002d0040000000000000800000020006001a0200000000000000242080002000011011040080000010000400200200002080000100008504390080000020408000080000080020010101002004000000000010200000000000204000000400010c200000021001020001000000000000000500000000810000800000100500000000000000680000000000080000000001001400200400000041101001018002210000600000004300080082000000000090580022000810000418000000000810020000000000004010400020c20800204000000080110830000000401004040000043000008000000200100000000000800000000000100000840000010000820800000000020000800120000000000000008124000000800000002000000b00040018001400002004020000002000200000000040000010004000020200040002000000080000491200010001041008010000000201010000180000228000010400020010200280000000000000000000440802042000000040240008002800000100125000004040c04400000000080080000000000008000001002090000000000400000020480000100000080000108000000402000000102004802000000009004000400800000800001000000000001000008000000004200000000000800040e00201101040000000011000000001000800a00000024080800402802002104080010040001c008000000310800120020000040005400001100020001400000048000080000000004020010008040600000010080480002100000000200000000040040280060a000000400808000040040000000000000000000000c00100000080088000402000000020108000000000380000a000800000000204400000400004050050001c000004c010020020040800003000004400011000280000002001004a0022040811810500000120280000000000000000400008000000000040000040004408000000000000020000000000000008011800000000000001004000000000000008000000000000000000880600481480004000300000000000000000000080000001100014040180000000000000001004002000000000010000008010000080000010000000a100008000001400082080000060100000000004011000000400000000108000200000800080000000020000020000000802000080000804000000000000800004004000000000000000000000022028110080020000000000000000030002400000001000008000000000011040400002000008000000000000000002001000400000002808000000010000000000000001008200000002000000000000000001000020200200014202000020010810020001000000200000008840000004000000000000000000c00000000100000000000000000000000000408000400402000000000240121808200010200008000000000400040004000002040002002010004000010400008140080000000000800400000001000200800000000000000002000000000000084000000c01202000000081002000000000200000000000000000400000400042000104000009001002402000040800080200000000000000001000402000010020088000008000000000000000800000092002000002800400000008020000010002100080008400000000420440081000000200100800800000000144000000124090100014001200800000000080c00000000000104008080000000421400000100012010008000060080201000000902001000000000000000000040080020000000000200008000040040100000020000800004002000010280a0000002000000c0120000000028000040000000000100000000004414480000010400000002800000028c0000000180004000400000000000200100608000000002000000020000000000000000000104008004000002804040080000020000000a8000070000000004400004801000040000040000000018000002080000200001000000400000002280008080000002000010010000000820080000008208022800000804000004200400011000018080002004202000800100a00110003000000000000000020002000004006000208100040010080080600000081200020010020040c0004200000000000800600100100001000800400020021041480800200008a000000800000600000008000000000400002000008100004800000000000010400000300002001000000400000211140080000000004000000804000800000200800000000200004000002000200005004001080000000000000020000000000000000000001004000800800100800000000000000000800010000000000408c00011000000004000000000020000200a0004002000200400400000000c20000000000010400020000080000000100100880000000800000020008000008000890048000000200000000000000144040401010000300040000000020000040000020400400000000001080060008100000200000802000040400000000000000432000204082000200000000203000100000008000000008000001000000000000000401000010000000000080000000108004001000000004000000000000080025000010080020000000000800000000000000000040000000a0200004008080800204002041002000080000000400000200004000010000004000010040000104004008008000000060080000404810000400000200000000000400000600000200000001020000004880000080400000200018000200001000000800020000000004102000000000000880008000410000800000084020000000000001280800080000005000000004000c8000000000000010001000000000800000002200000800010000002080000110002005802020800000100002000000020000000409200000010200020000000154004000100000000000000410000200040020000000000022002000000000000081000100000004000000004040080008004000041000000412000024300000006000808082220001000800010010002000000102400000001800000200184400000009000800402080000002001100200180440200090000000212108000400000a080000080001010000420010b02000240088222000001010200c001a000004000100e001010020000000800000008120c0000000000040102000000008004000000080000021001c000000048002000001100000000000000004000020002202000028002000000000000c0800000001000900200000280802080000010000000120008008000800000004000000000100000040000000000000000000024000000803204000000081004000000000008000000000220000800000000002800000020800000000004000000000000000010000000910002000000000c00802400000010000005400000040000200000008000000020000000000000000000000400000000010000060000008040000400000040900080006000004402000000000000000408000002000000030000000000000000000000000000000004000010008000010009000800000400000000000000000000004600100025000c00101000000000000004018800000000000000080000000000100000000000000000004100020000000080200000200000080020000002009040000000000000081000000000002200800000004240000000000040000000080401000000000000001881004000200130000000000204000000002002800100000000000000000021000000004080000400000040000020080000009008000010000000000010090400240000000440002000010000000000000040000000000108248000800000000220020000c0008500000080000000003000080000080100400100040030010001000000084800000004000800000000010010002000401002200000010000004208000010000001000000000100000800000080004100000084000202408000001300281008000200400010000020002200080000000000800000020003000040000000300040448280000010000020041a08000004000003004000020000000000040080008000000210310000000048004008000000040000100000100000004000000000020000000000000000002000000000090000000008100000040800100040200000004000002000000000044080000008004000200000850000100000c00000000200040120002000100020000000100008002020000000000002000000100800202010000020020040a00000000008010080400440100000008004040200c004008400810022000001000080000000010010000010012080080000002020a20040000090148800101008000102008000000800000020840001000004100000804428000000104800200000440000304400000000000400000000000100000880048000400000000002a00084042000000000e100022000009c00000200000008400000000080000000000400010000000000000004200000000014400000000400040000000004008100000100420a200800000100000000010000000002080000000000000000400004010004004001000008110800000000080000080100000000800004002080090004000000000000000024001004100400080040000400810a000006112000000400282400100000020000000000100000200000080008000000004202000000000040801200000000010000010800800000030000c00a0008104000000a0000000000000000020000010001000000000000200080000120000002000810000011000000000000000000000000400004000000000008003000000008000000800001004404000000000800000080000002200000009000000004000004000000080040800000000000000000080000000010000840080400000000000200000002000000000100100800401000100240000000800004800000000004000000000001420000000041000004001801200000020000420080000000000000001040019010000000440008000021004000000000000200000000c0020000009000000000000000000024000000000000800000000408210110808000000080040002020880008000000000000002000000008000004010000002000001000004000000800000000040100000000000000000100002000888020000000002000000000000000000440044001000000004000000000000000208000000000000000000000001000000000002400808000000000000080020040000200002000100b00000000001008004008004000800004000000101000000000000004000000000000901400080000002000000048000400000000000000010000000000080000000000000020001000204000000004000000000000000000400000804400002101000c1400001200000800000001108000000220000000010200008008800400200000000000204280000420040009000400220000200800400000000100800008010000000080400081900000060000010000000000000001000000900010000000108080026000008024000c100000800800000000040100300180008040840001220000002000040080040560000010002000000000000000020000088000400a802020008000100004000043004000000000000000000004004200800010000002004000808100000004900000030000000004000010000800002541000000000000008001000200000800040000000100400c200000000012000004000000000000000000000000000000080c0001000000020200200800000040000100004000000000000000000000800400080200810000020a0100000000000800005000000010000100000800300000000000000000008400020010004000000000001000000020120100000006024000400000000400080500200000000000000000000800000000000420400000000008010000105000000000000000000080000010000040000010000000008010000000040000000100000304000000800000000001080010000000000220000000000000c0000000000010000000001000040000a204004403000000402000200400800240000001008100802600240c0000000800000000a000000040002401000000080000040000000000002004044080400000000000000000100004005402000000010000000000a40000600000000040800000000300000200020000000000000004080000009004004200000880000200000000000000000000000100000050800884000000100000020810020000000000000121800000000000000220410020001000001000100000000200200008811002000000084348000000400809000020000000000000000100e8004080000040002000000008000000200800000000000100000000000000000000000000802020002000000040812020080000000000000000000000000000000000010000000000000000010000000000010060000000000088000000001000008000000008040080000000000203000800e0000200000000400000100000000440000000020006000000000200800000000000004020004000000012012001004000000000044000000000800000110008000040d0000080080000000000000004040900000100000024000000010002100000c000000000000000440000000000140400000000810020080002100010008000000000020004002002020022200c0400000208040104010001000c00a0000010001042000004200100000020000008000000080008000000016000c0009022000000400010008004088002001000004040000000000000000000000820000000040000000400008000220002000000000000000000000200004100000000000000001000100008000080806000001000004000880802020402000100000010000010000000000010800000000000880800200020008004010000003200000000400001000040002004000800010c010000800000020000000000400010040040020000000020001000400000000200000000000000018000000000001000000000081000000201000000020000100000040004000a000000800000000180004001000080000040004380080000000000401014000000001004000000400081800000000480000101001000020000000001200000402000000802000018000008000400000000400000008200010000000000008000000000000000002402000000100040000010000000000010000000201208010000044002008000000010030000202000800680002040080010260800000000000000000000008420002400000000102080a0000000000000028040002000800802010010000c0008000000008000000000000180000040000000008000000000800001301000000000008020008080004000000100000101040000080200110011000800000040010000000020808040000000004008802080102000000001180410000010008082010136000000002040000a01000009000001004094000010002c000000400004004000041000020000000000000400000800000000000a2000005040000000400000401060000000080000008000280000000008104002200000001000004000200088008100000000c000000000000000000108080004240000010000000080200000020204000020000000000000081020001000000008000000000100020004004000004000400e000008000000800000000000000000200008080020008200800000080004100004010000000000014000802000000000000000100000100830000000000001000084000000020100400000000000020100500000008000000100080000000001000080010000008000000001000000000044000000220000010200000000100000000000000020000000080000004000000000000000000000000400010004000000400000001000080002100000180010008001040000401004002800000004010008000000a01405000001000000600000140010000022000020004200000080000000040000080000100000001002000000000000100040030040040000000008090100000000002020000000120110000000008004000000010080000080240000000020080008100410000000000080040010000018808012080000024080010180084000000020001000008020004002000100080000080020040000044010008004000100040000800020001100004042004000044a6000000010000000000010021402000001000800000014100004004100000000000000001200000000800020000040400000000000011040404080010208010000104000100000000480000102104080000000000020000002008000002000000a004000600108800000001000000000009000040002000000100008000040100004004008000000000010200001008002000000080004000000000000050200000400500200000000044000000204000004000000080000104210010000808a800000000041008000012000040000180040000000020002020012004000000000000004080010010000012c010000000060000102a000000010001000008000000020010800000004800002000200000000400000800010400000100000001008010000000400020000002008004800040000424000001000400100040080840000004000204000400000000001000800080080200000100410041c00001000500101000000100020200000000040008800000280100000408008220000009041842000004200000080000010008000000040000008200100200000240020400100000000080200000802804000a002010000002400400020000200004080102010400001800020001000000000000200040080004002000000000008400000800000000000010000000a00000200002040440800000000100000100004000008020100400880001200004390000000000001008000800000000000002204080002000004000a000016102000404100810014000010000100810400000000122000000000000001101000000080004004000002000800800080000800200000000000005000000000000000200020220050000000040001001000000102000008000002a000200000c00000000080020002000000a000000040004400000000000100080401000000008000000120000000010000400000000004000000000008001400002002000000000f2000880100004000128000000000100028080000100200009400000000000000000000000810000000040180004800200021000024240020001004010000008000012400080080004020080000020102110008000401000000002010000000028001000000040006010010000000000000104000000002000008200000010000000008020000c02000020000800c1000080000088002001010000c04000201840000040000000000010000400001000002000000100200000000001020000000001000080408000000010210121400001042024404000040010180880c800000000400000000000020000000000000004000200008000000000c00010001000001000000000000200100000040000100004400000000400400000000080088060000000c000000012040000000000801000000001000002080200000090000000002000000400000090000100000010040000000100200000400001000100800004000000001000801000008480000080080800200020000010000010000000000000004000000000000020000004041000000a02000000000420000004000200400000000000800000202200080008020008008000001001000200000000200000408000000008002001000400002000088000000000010000020004020000000400000000800000200000044002120000004000001020000000000014000040000000000000001004080a2080000004100000000200000a420800001008000100000008000000000000040000010010401200490000000284108004008c018000000000480000020400000100004000020010000000000200004000040000880000000000000000040002000022000000001000800020010000000004000000000004000000c02100048000000000000000000020800000000000000008400000404a0410000400002080000140404010200000010000400000204000200000200000000002200000000000010000800000010800000420040008000000400040400094028010000000004000000000400002000820049004000200080200000000810000000000700000000000000000002400008000800000000000240000080010c000000000000400000000000000280000000800000000000080441000000000001000800000000200000000000000000000000000000c002008100400000008000400800000040000080010000080000000410000000100000100040012008280000000e40000000902305002010000008000080401004000000020000010020100040050002000000002000100200002000000008100040000000000482400010000010200820008000040000100000000200000000004008000404000020000002000000100400200000200000000840000000001400000000040000008000000000000000000008008800c00000204400c01000040000000280000000000e000040101000000280000820002000080001000810000002800002000000880020800000000004002200042c05000400100000000401100000040081000000000000281000002000000000020024000a0008008040000008000020002100000004000040000000003600000010400020000000000010000020008040400024040000000000000000200000000000000000010008000008000000000800200000004c01000801010020000000001001000001c800000000002000000000000000001800000040000000202400000000040000000000000100000000400000600000000000100000000004000100003000000000000800180004000000a000000000200a0001000100200148000010000000000000000000000000000300040020000000000000010000002000000080000040001000800000202a00004008001000000000000800000080000000000140000042000040000800038010000100384002000000000001800400080004020000020810002080000082000210000220010020000010004000008000000000000000000000000008020041180000002000000011000020040000200000030000081000081000500000001000000000418000002105000000280204108000002000000000000000004000c0000400100000400001802000000040200040010040000000000002110000200c0000002100000000000040001000080100000400004000000000000001000008804000020000000000000080004000049000080080200000000602002020000044000008100000400000100010000011002000000000108000000000000002004080008000004044008000008800410020100004000014100000004000110800100000200000006040001000000800000011204000a00000020200000000000000060008000004088040010080002004000000000010000000028800040000040000048300104000c08010001008080000400000400000000000840004000020001201020200000400100000000080000000040040000010000000004008c401801000008021000014000004400804800204010008010020000000000444000010000001000000000400200201200000086008000000000810020800003002004000002000002004000200400400000000000028420020000020002008802002000108000800000020008000400000208800402001040000088000100008000001001000002600000000002100000800004a00001000000002840801800110402040800400080000400000000000000380500001000100100000800000000000a042000000000008408100002401800000001000002000000200000400002800000000000a0000082a0000808000008000001000000120000800040004000000000000000001000000000000002020800000040000004000000000000000024000000100000000200010021002400200040010080200200000008000002200000000000200000800000002320401000000200400280001000000000040000000000000000000001208000020200004000200000000a00008028000000000000080900000010010000100000000000010000008d0008004100000000200000080800000004000000041020000000008004000700040000800400000000002020010000000000000010020080000000000030003000000000080200000040010001000004000000002000002802004004000240000020809000200080000000000000020000000000000000000000002002880000000900000000800008400000000080280000004200000000040800204010000000000000005010208180000400000042000000000000000000000000000000001080000080004008000000040000000010000800000000010002081000800020440000106040000180004410000820200002000010040008404000001100020000000402000000000000800000000000010000021000850080001006000000001090004000008000100108000000400040044120000100000000000006400010060080000080c40000000000000002010000000600080000208100000010004060000000041000000000008100000020000040081044000000108200402200920000080208810440000104002400084000000000000002000010000001000800000400820300018000800224800000000004080000000020020001000000020400000008220009000001030010208014004000040000000200040000000000080000000000000018008030020000020000200000244000000000100000000184000000002044000100000000000008012200000010000800000100000000020000000008001400000202000400000000000000200004008000000010000080000a0008000018000000004800810200004840048100000000010005000000081102050100402100022000010000004008000000002000810800000000000002000021000408440010005080000000000802000000000101040000400002000000010005100200000000000000000000000101000100000000022000000000000000000000008a00080600008000000000004000000081004800000000004100000800600a8800182040000008000300000000000004800000088000104020020000004000200000000000000000000000000000800040018082000005000000008a0000000000100000000000000000020000000000040000000000400000a0080040002801000002000000000008020002000000000020010000040020000004080000000000000400800000000040400001000040500000028000080004000800000000008200080800600100000002000000000000800002000000000000081040100020100000000000004000000010000420000000010015020800400000610000000040040048000000000808900000000000000000000000800000064001000000000002000000080002082008000100120000008000400000200400002000000000000420010009000000040000c840200800100200000100000000001015402080001010001008200000000101000000010028000800000000000000000000000008800822000000000010110260020000000010000008002000004000000001900008000000000000802010000000202000001280000800000000004040000018400202000400010c00000000006000006200000000000822001805800000008020018204200040000000000c002000000201000010c0000010000004000000400000a00000040811000000600000000000404a204000000000001020020000002900a000000000000008000020802105001000010140000040000800410048000000000040002000000008000100000012000000000080000000c0000002040104101001000210401204000040104201008000001000000801800022000400200000080000000001010002000000001040008101000400001010200011002200002000600c00000010011000001000004208800800000000080020000000000000800000000000802000000800100840000000000402008010002002000082044000000180004000000a008004004000000000000500010211840000000100000800c00000841006100202800200612000008000000000101000000000020810200400000000040205001000000000200210400000000000000008020100000000000000300000800000010000100008080000000000000000000000000020000080044000001010011000400002001041000010080020020000001c000004800808000002100800000440000000800804412000000000000012000880300020000002000000000000208400100810000000003008000000010000001400802001000008000400204040010000000a80004000200100000120000000040002008000000020001400800000000008000000004040010000000000209000000400042100400000120008040810000080400000000000c08040000000000080c840040001008000100001000c80008210009040000040020040000000120000100d000200800800020002140080004080000000220220040100448020001800000000000000000000000000010020000002110080800000000400000000000080020480000010000000200000080080040000880800000000000000000020010042080000000000000260020000000000000c0000004000000040484000100000800800801000000000020000020000000003200040004000000001000000600001040002221000000022000200040000000120001000200100800080020000000000000000008000000000004400040000000300000100000000020001000004010008000000002020810000411002000000000000000a00900800aa48000000000002800a00024000000800000400000c0080030400088220001803000000080440250a200000001200808802002200081801002020000220000001000040000020010000000002000000000602000840000004040006005001001000400000000000000000002000900000200000100200020100000010000000404000000028020000800080002000000000100010000040006c500000010004804000808000080000000040004000000008000000004010000008100018020000001002000110000000001000000000000000400040000080008000000000200000001000040000100200000000000110009d00000808100800000220018002000000080010080004210000000000100000000004010000000000000000000000000000010000000000004800080000000000000010240000008000010800000c00080001100000000200010040040018024010104000800000000008100003000020002003c00000000020020004000000080004080002010004000000000201000000000110044012000000000800045000000000028000000008040104000000010000000100000050000000010000010000000000040081004000040200040000200004000000020882441480000000000000001000000000000a06800000004000000080020008000008000000000000000080000000040428400000000001040000208081208100400000020120040000000001080800008000000400080000000000000001000100000208000500000020004080000000001200000a0200200022000000000021000000c0490000002000000109000000000000000000000000024000000000000802000100220000800011000848000004001000000000000802000040000080002440002009000442800000000800400000000000000010400002024000001080040100000010000000800000804000100000040000000000014080040004004480000900100828004020000000000000020000000000081000200800203000800008004000100001c200440000840800040000000000010020410000000000000008004800000100000000004004012010000000048000008800000000400000000000082040000000000201000000000040004000000040800e010800000048408004000000a00000200040000000801000000100000002800000000004400000480088000000000000002000804000080040002000010202000411000c400000800040800000000040000400020010002000000000000080c400010200000001000800001088000000000000040000801402000010800001002210010008000000802400001230102000000000a00000010010002014000000000c0000084004000000000c000000002000002020000004000004080008100044000000280000220100200009040002080080004002000000006c03080000000010000238041002000000000409000000020480000080000000004000010000804020000000004088000000000000051000000002400100201080000020000080080201010000000405000180020800000010000820000090000002000000040300840000000000000000002000001848000000400021200080041008000c0000000240000100000820000022800000020000080120000081108004000110002200000010400006042010041000050004008300800020000400040042000020010080004200000000800028101400000400000000a00001020001004800a000000001a0420000000000000000000000004800200000000000700080000040001010000040004200040400040070008102004000402000600002000028080000000800080828000000000000080004010200000000080080004008000080808012204300088002000050000000001082000000000200080000000000828000000010000000020000000480100080004000180010000090c000062000080280000100020801010200000280000004004001000800000040200004240000200400000000001000180800002080000600000190020080000082000180000008000010440010400000085000001010000800090240000000000000050000000004108000a0000800002140100000000400480000000c000000000000190000880020000000001000000004000000000400000020100000000000400000000400280000000000600000020000000100011000000000000040000000000008000000800041002040012000060440100008008000000001000000200000800010000320004008001814010004004a000004c000080000000a00000202000400040a0000000001001a800300004000100000a02400100000190048030440000040000088200408800000020000040000004003000840102200080100008000000020200000000408100800000400020c00000000000002000000800800400020080800200040200080020810200000004120c4090040000002a100048002020010a0010000000110002010000010000002000200200028000000080000028208820000004201000111080000104010000200000000081000000000000c00000020080114008000000000000000800000200000120000000000000000010480000000000444000002000088000200010000000001001804080004000000800000000004000004400080000804000800000088200100000000c0400000401040000000011804000000000000000030020020004000002008001000200080000008000010008010820010000000004000000400c0400020000400805c10100200004200004002000800000002000000203000200000300060180001124000102440000c00c1000008008000003000000000000000400000000000000000212049004200000000280004400020020405000000082000000040208200002a0001002000840600000000000040800000010040001001000000000000004802000000280002000000000800440004000340000200000004000028100050000100000000100010000000000000104100000000000e0000010004008000000000000100400a061000000200010080000050010010100004010200000803000080004000000000000008240000000000809000800400040020210002000000000001000400140400120400300001400000000000000002000000000080000020000024000022030000000020800000000000000000000040050008140080004100800000c000a00204000020000200000404000200000000000000820800000050000080010004000011400400000020000200000000008000000000020040180000000080000000000010000000000000000200008800000000000000001000000000204000000000000108400000000040000000001000a000010000004c2000000000400000000810000000101000d01000211004000004000000400008010801100080320401000800000820026000000108800400600010040010080020000010010000020600050000000288018042800002000004000304000601000000000020042080000010000000001400448102084004202000008040808001000201200000000020080022020000008000000101000008828400c0200200000008800040080001090008800000004000600008000800000000000004000000000000040002081000000001000200000801018000880010000000100010000000000000200410000880000000100002084000200000600140000000000000008000808000000420000200009200900004000004000000004000a000008040800000000000024200900000002240080000000000000000000c0800001000800000002000000001000000000000000001000001008100000000040204240000009000100200000000280a00002000040080402040040808000000000008000040004010010100000800002000400000021020080200020020090009400000010000080401000000480000000041002420300000080000000000002000200010210020040000040c0000000000030000000501000000520001000000080800008000020022000000004000680000022000110040000000000000000000010000000080000180000000040010000080800000041000001002008100000000003000001020000000000000000000084008020000000005000080300000000080100100000008106400008804292000000004000004000600080022000200000000100020000148000000000000120410100800001000000000000900010000042020000000008000e010100002002020000000000200000000040020082000000800004800000000000080000000000002001000042000000002080000400000000010001000000000000a2008000010100100000000000000000002206000004000001100800050001800001a080000008008020048040100000000008010000002000000000000000020020000000020084002004001100010020000094012000008020210008024000020100080098400100000020000081040000002000000000000802002044000300008022000002803000120000080000100000000000000000000100400c400040200000000000210000008000410001000400001000010000000040060010000200200000800060000000482300000000008000024000000000000201000010000a0000080040000004c01000000000000200010000002040d000000000011020041002000000000000020000000001000400100000000000000000000010c0100000000000200400000801040084000000004080000000000000000000001000008002001000800000000a20400018000024000040000014000000000001920020000000a00001000000002480000000a00018000000240000402180802000000000200c00080100040002000400000000404001084000208000620400008080204080004000000800001000000100000000080000000000800008000600000400d100400000000200002008010004000008003005000000010002020010000000000000002000000021002200000000000200000000000800000001000000000000000000000000100000a000000004004000000004860004020100004000100800000000000800004000400100801080000008000100020400000004000040000800000008000010880400002180100201000010000000220000042010000000018000c00040000000000000000100000004100001800002000000900010042800002040010000009800002c021080000002000000200040400000040089003000008000802000200000400220500010014020000002000000000000200400000041121000040002000000000000000000100000004000000002404000008000000000010040011000180000000024010200020002000082020044020000608040012c002010005023000000c00000220000080004000000080000008000000880000080000000420020000000000240001080800040131000000010120000000000020000000000002002000100000100000000040000408004000020001020088040000004000000080800000000000400010800800200000110004000004000a006000420000c028040000010000306000008000800000800000004000000000200000000000000008000000000000420009000000004400200080000020000080000000000800000000400000002000000000100000000000000000c000000000000000000b00800003000000000000100a010008000001000000c002420000800000000000000000081020000000000040000000800012100020210002020000008020000080000000001200000040002000020000000000000000820110040008004000004000c0000080408100000000000000080000800000000000800040000810000000000a000000000000009040000004005801001400450c00000180002000000000208020804001041004000000040008080020401000000000400000000000000000000050000000000000000000000000000000200000000028400002200008000000010000000000001040000200000200844000000000000408000002424002002080000020000000000020000060000102000022001a080020002000000080010000000000041000010002000200000000000000001020020000100000000000000000000000a0000000000006033400000000400040084000000000000000404100000000020000000000220a200040000088000001000001002000000020000008000000000000000002040000800000080000000000000000000000020000000000200001000002200000008002000100400000000000000000000000820100000200001000000000000001000080000000000020000000000060005000020000800000080000082000000000021420001400400045010000010040000000100040100010000000000400000000000000000040200004400001004000a00004010100000100000000002008000020000000000000120000000000000000006080800502200000000162001001800000000004001001002400100002504000200000000000000800c00200000180000220000001204088000200000a00200008a001000400009000080000000800040000000200008000000800000040001204008000000001810000000000080800000200030000940012000000000510000000a0000000010000001000000000200008000400000402008010000000000000040004211040006000000020008000004000100008000440000000100000010120000000000000000000002000108090000000000000000040000200002000500000000420000000000000000008100000000000100008000000a000000000006200010040000008200000000081000810100220200002001000400130080000000000800020000004000000800004008000180040000000090000000000008000002000002100000000000010000010000010000200000220000000000000000004000400000000000000000000800000000010000018000080000000000000c0001002000205000001000200100200000000000020004000002080000080000800000000000000000820401004204002008000000041020200002001020000000000000000020000000040040000208012000400000000800100400400a400000400600100000000000000800008000000000000c0000001800808000001000004000000400014048004000000080100440001008c2000410001000802003100000000020200000004000000000020080000000a00000200012000000240000400804000002000900000200000002810000024000808000c0004000000048102000000110000a1000800000002000001100004000000080000000000100000812100010c00a400400001820008000001006001520040000000304000000000a00400000800020000002000000010000000080800400004000000210020000000002000000022880001000080000040180000000000c04001000000000000400000200010c400000000000800001020000020000440000000080000000000008040400000810000000500c000800200500020410400000004000100800200200004000c00000000000000000408000000000800400000004000000000000100400000000000011040000001004240000000000000004000000001001000000241000000000090008000028000c400000802800100000000008000001280100000008004010820000000801000800000000200008040801000001801000000000080400400000000001000000000104302000000000004c002000002400430000028002004004000200822800002200000002000000048000400410100102040000000000208000010040000000010000000202000000100400040040084200003000004080001a00100000400000041000000000010015000000000201800000080000004000020000000a850000090000080004001108000200300040032440004000d0000000000000000000000001000000008010120000400000000010012000010000000010000000000000000018008000000000000000001000000000018000010000000004000000020002020080000040000000000000000001000804000000000000000020000020400800000000400000000000100200000044000000000000002002000200000402000000080000000044000000000000000100000000100010000000000000008000500109000000400040000040220d000080008020000001000000000800004080004000000110044020208000000000000000000000000200090000000000009000010000000040240021280000010000008000040000000000050106200000012000010002800000003100008004420124400000002000010000002204800800000600005038000000000002040000002000200000080000800000000202520000810008000400002200000081000401000002004000000000000800000000000000000004001000a000000000000800000000000002800010020000088000210040000010c00048180000008020000008800000000080000000000400400000008c02201000800000000020008020000400008800100000000000101002000000800000000000022000000080000480040080040008004400204100000040040001000200002010210000040008000000004000408008000042000080000000220000408000020000280020000200000804010004001020000000000000280000000000400000220000008000000001000040002200000004000000001020050200008000044100800900000000000000080000000001000000000000200000000000004200204010a000010040000008000001000400000880000400000000004004010000420000000000000000200000000000000001000508000020004000001100000001000000004010000002080420080000000000060100001000000002000000010800200000000000008000204004000040000000000000000000044080020802005000000000000002408000000000008000c00000001100000104000000000000000000000000000004600000820000120001000080026102200008000002100000000000000020000000020000400000100001000000001001000000100402000800206000000000000401200000000800001002008406010200000000400000000000000000001000000004000204000000010000000001008000009000000088020000800000000140208004000000102020000000000080020000000000000400040008a014010008100000002001000000000000800102000000020082e8000400808000080009000421010011a000008802100104088000020450010010002081004400200000a004000400000000000400000210000102004200000000003000804100108000008000202000000000000000000040000000000110100000000000021040102000000000200801000000044100000098000000084200000000000000010000000000000000000201000000020000100000100000000000400400000000000080000100004800010000000002000100009000c00000002000000002081000000000040004080001000010200000000000000000000400000020080000048000080000000004000400000000800004005040080080810000108000000001004002000000010000000200000800010000100000000000040012800004080000008000000000000280000000000008808000010401024000040002000108020800000000180000482000002000800000080000094001002000000000000001208200028c0020000002040000000000800900190000100004000280002000200040000400004000000000000000022000004100002030002000c0000804000040000180040048000000000420002280000008000000000000001010100810000000010000800000000200100024004000000c4000001000808200000a0000600000000000040040206000000100000000008408a00820000002440000000020000000040006000002000000900204000080022400000000000000000800000050000000001002000080000200000000208000800000040000010008000000000006000000000800000011100000020000208000000002004402000008000801200000000000000000081000000000000000000001000010000200900840100c00000200004008004c00000000200000400800000000400002000000008100512000010000001400220001020080001040000010000000402000000000000102000018220000008404000000401500408400008801020004000000004000000020800810000000080018001010000400020010000000280000000408000820100000080000000001c00000010004002000000000800400000040000000000000002000000014000000000002040003001000000000800000000010000000000240208100001000004000000000004002402100000000000800042000008000001028011800000040400020140000500010000008000000100000001000000000044000000001401002000000000000300000400002020800000000010000000800002000000000000120010000000000041008000000000000000000000000008200022010000800200102000004000000000000814000010000100400000481400000042000004020000000080a00040400000000000000c480000080000040000000000000400000000000000000000080000000000010040000041004100100000888000020020000000000000000000000002400080000000000000000000000080000000020010002000000000000000000000000002001000000100080040000000000400100000100200000000000020000011000001000000000404000000000042008000008000000100000000000010000c000102000100808041000200008200100005800000000020100000840010020048101008000401400080000410020000000000200008020001000004005000004000002020000000009104002001004000000100000042000010000800000000004400000000000000000800000840400003010200c00200400002010080000440000800010001080000400200108000000100800010048000100000000201001020000060009000020a80004100000000200100800200040000c0000062000240000080000002000008600200000800040000900000001000000090000048224000000000000001400080001140000000000000000080000000008200000000800000000001000000040800000200000000004018000020000000000100000080200008000000200000020000000000281040000001800000000001000000000010000800200000004100000801004002200004000000000000000000000000041000000000210000002000000400000000080200220104000018000000000000020101000800004080400008040000188000000000081004000004820010000040000000000000000090020008002000000000000010002002004020000a00000000042102000000022000000000002000004010008400000000002002200000000080800008000000000120009400009040000001000005000000800025880000400004000200001100a0000000208000200004000000040000080280000000200206000004000840000200020100002000000000200010000800000800000080000000008004041000000000009082400001010040200002100000001020000408000040004218000200000000040021000000080000000200040000000b0020000000900002004000102000000010000408801800401001000000000010080080400112002000000404004008000404480000500041040020102000220000000400000000040010000020041000000402000200000000000020000000000000000000808004000001100000100400000000008000000804040008000000008004800000840000010000000000002000000000200002000000008000080000004221020000040020020800008000080001400020000000000020000114803000002000000000000020100600080040010000000000000000000000000800000000220000000000002005000000001000000300000040000000004040000000000000200a400820000a02802140002000800000000400002400000010004000400000400008000100040010824020048000000000000000010000000006000204004002100021800410000120100042000080200002001001000800000004001200000200000004010100000000800252000100000400800004904000000040000000000110010000004001000100000000001000000004080000c804000100008000008812200000001200180000000000000000000000000020000800110001004000030000010000000802000000000010060200800100100000000300021008000000080000020008000040004000000000000000280000000000210200001041004000000000068000000004000080008a000a001002004000000000080000000000100200000000800040480802048001008000020000010000000000201000000000000140000a040440000000008010000008001089000118000c000000000100800440002080000000000000000001010000408100000000000000002400044800880041410000800a4020000809004c000401020404440000004000160004000001020000000000000c00001810800110000010400200000000200000001000800440000040020080000001000000004000000000000140100010080000400022000000883000000090011000000020000002000090000000000180302000000002160000200080004084000000200080000800000020000084008000c000002000209000000420000040000000010000000000000000000000000200800040060090000004000000000100000000000000100001050080000002000006000100000000000000000000000000008018000000100000000000000080200000040000000400004010000000008040000100000024000308888024002101000000000220160008040040000004420001000000042400004100000000190081404404000008800080009100800800000004000200000000000000080000000000000420a0018100080100000000000020008004000004000001000000240001004e400000082140000020008008040004000000000000020000020000044000000818000200008884840240101110210800020200006040000200000040800249010028000000000000000844200200000004208010044100200000000102000100000100040002030000000004000080200420220010100008200000000000080400000001000a010009002001500810000000100080040020000040800000000100000000020000400000020000018004042000000100000060000000000004044011000082000000040100000000008080000000012000010a0000004080000008000800000000008004004088000020000a000100404000004100009804400010000a00000800000004040000410000000002000000000001000000088000000000000221000800000024001000224010000000008000000000000000080000020000010020080020210048800001000008000001240000040000820000000004000008100002000022000000000000080000502020180000840000100000004480004000004000201d005e00000400800481100004002100000000010404000800242200000800001020004000000000000004000000000020084000000000100040000001000c00000000000080000001020090004002004008400000000100001000000100000000080000001000082000110900024000000080084012000000000203200200050040000202000000000200040000000001000402400000000010102008010000800400020008000080204040000000000000000040004000100002001020000000008220000000000000000200000008000040000080000001002020a00200000000040020080000008000006008000020000000002000000a0040000081201002000040000000184000200102040800480800000000000000000000804000000800040000200000020000100000000000004008000004040000008800000460000000040000080000080000310001000000000110000000002004000000800000000000000000000050024000080000000110000400180000000000000004002820000400800000001000080000000000800080020000000010600511040004040300200000200000008000008000000000040000800040001000000400500220000000000444400000000080020020000000000010080004020220010000000002001000000200410008100040e01400114000002000002008100018000000200021000000000110098000400000000100000000000000000000002400000000b000000000000040000000000000010000000200000028900000802000000200a40000000000020000000000000000630000d0802400010000000040000000a0000001001000020020400908100000a1010000040080208000088000060000100000000000000402400000010810400001800044240002000008020200000000000000000000000400008001008c0000002000080000100400000000000010000400021040004000000400000002000801240000080008200030000000001000010000000000800000002000000000040000000800400200100010800000000000000000204000000040000282010000000000000008000020010000800004000200000000002000180810020002040000a200000000000000100004000140200000000041000003000021400000000802000050100004000000008000000000000020000000000000010000020041082000000200000000200400000000004000000000000020000002000612180000400040100004002000710000800000082000100040000020000002000000800800040000040000001004040000100000020000000000000080000400000010001001800041022000620000100000200000000100000010000000200008000000000010000000001004c41000000100008000000010280000004000000000400411000000000002040000200000c02000000000000000000000000100000000202208008000002080020040000000800810000000008800000050024820c00900000040080000028000040000000000100800200000024000420000000081800000041010000001100000002004004001008800000200000000c000000000000200201020040000002000000000000000000000000000000000000000001000000000000001000000000041001002000000000824408008000100a02080000100000004900000800000800082000000000200000000002020004004000840000800080200000000004000000000000000000308218000000000000044002000001408000000100a008000020004000008000020004041010000000000000800400800000040040000000010000001142000000000000200200010010600000000000000800008020000100081010080200000005080000400000800010000200000408002040080200004021000001000002000180000a2200000100000000000000010020000000000000001000000010020020000080080010000000000200050000000240000040800800010008082000000200000400080010000000006000000000000800041000200100000100001000000000002000c1000000090400004000000800102004000000104000208000080000400000800800000000000400000000000008080000084004800011000000220040400000004000201800400000000a0001000000114000042a08102000100440100000000000020000000080000c0000000004000010000800a00c000000c0004400820008000020000001000000000000000080010060000000012008000040000000800181418080000208000204100000000240000000000503000a020000001041000001004043008008002080000800000000000000004000000140040000010001000010000000001008000000022045000020000000000500000002000000008000008000000020000000001204001008000025008000000000080000000000000001020000020000200000a100000000000000004580100000028000000248002c0a00000041003400800000000011000000000000200000000102000012000004010000000800000000800100200010088000820000000040000000000200000200810440004000001000000080000c0000004000101000080410001000040080000008020008030008000000002000002000300000088001000000008060200000001004000040000100020020042002000140a0200400000004000000000000000020400000801000010010000024004044000040800000000004000000002004110400000000008001800000040020204000000004002800804000100008000080040009000400000000000401000000000800200200008001400000000088800210000000000000060000000002400000000800001400000000000200010008000000034000000120000000044000820002000000200000000000000000800000000000010000000000002014000004200000014040000000000000030000000000000002002000008400000030000000008004108001200020010000000001081000080002000004000001100000a000000220000400150000004000000000008010020411000c000601100000000080004000024000000080000000004008000010003042000008000818200800000041000080080001008000000018200084020800810000020000000000004440200202000008000020004000880000000010008020880006000240000000000000104002100100000450001000000402400580040000000000081820008000010022020004080c80c0000c0000400021012010010004000000009000000010000400300002000001000200008800402000001a000080904000000080000000000000000002080100000210000000181944004000080006100000000400800000020000000000000000800000000008000000000400000000000000004000000010008000000401000000002201000080000201200000002000000081000000000000000800000001060002000001040000400280000000000000008200400020802000c0008000002000800080000080420000000030000000000090088000000020100100000000004000000040000000000000400000100004000010000082008000408000200000000000040100010300000000000000000004001a000002000000800400001000200490000204200040000400000000102000400088001801000000000100412102000010410110090000081000800000002042020000000000004000000421000000004000000000000540442001104002000000000000000000218090000004001040006004000208010002000000900440040002300000040004000c000008400800000000000000000000004000008000600000008010003000040000000048000000480001000041000000000000000480000208000000000800004048020c00000000100040000000000848000001008024000181000000000000000000020000110008000208200000100000240000040800000c0000000200020000018040022004000000000101000000000000000400010002402802004410000000000000010010008008002000000000010020000001000000000000104002000005000a01008000028004010000000001000000204000000000040000000008000044408000002080000001000008010000020041002040004000001000020000000100400000080000000000000100000d00108040000000000000100000100000000000000000004080000050400000040002001000200000000200000001040004080000040081081000002100000040420021000081020098300008101002001000000080004180000002210000000a0204020001000000000400000000000010000484040008020008008480000000000002002300000010001030880200002008100000000008000400200041220000000000010000000020000000000000000000088004440003020c010000000015802000000000180000000000002200000800200008000002200a000000401001600000002000000008000008000000002440100001500200020081044002000090000800000000000000002000240008000000d008000200000005000000108108810000088000800000500000008840000008000040000000000810060400000020000002040020100000000000041020008000000000000400200040048000000000000000111000100080200000400000000080004010200000002020020000000000048000000000000200000008000000200000000050080000a00001010020010115002800180804204000010000000002010200000000180000480100000001000402000001000800002040000000100400000002000a0008000000040060020000002200015800000002000000000000004000030c0a000000000000000400000800400002000000000004008a0840080200400000000000003002084080020a0000008000408000000000101000800080000000000010000001004040004080000200208000080002800000001000f000000400000000404040108000008200010420000000003000000880002008000180020000000000000000000801000800200100000000040020004000004110000100000020040000020100008000100000009022014108800020000040000400004008000102004000000100000024000000080000810822810040002040000408800008000001000000000008000000000000040400100000008000400020000000000000000000110000000020800000100000100000001114000180004000100004001000000004000000064042000621180002000000028800000000008000800002000000018000000004000000000100000010800200220000040020001400008420001000688000100000440000020000000000010000880048a1000000008000200000081000440000200000000001000000080000a00000800000000004800004000000000000400420200800000012000002000022000801400206204000080004000014000100000000002004400000000040080006040008000000000020000000020000080402208000030001000004208002081040000000000020008000000040002006000008000010000008028880000500200000000010281021000000080004000000020000105008000044100010000000201002104000804000100000200000000000000140050000000082000000400000080400000800000001000008002002201040002000000080100000010000004000005000000000404001008000120010024004014006081824001000100000000000800408080008000400906c101000000022001400020008000080890008000000000082004200000a2004000228000008020000000000000008000000000000a04011000800008010440000004200008100080000000001000000500002800000100008018100000088001080000000208400200040000100010000000401000010000020080000400000011100020003000000cd0200000000080000000002202000000200004000040000000000000000040000000000000042002000010002400024081000000000800208000000002000104000206000080000002000000024000000000000000002000000000000000201500000000000004000000000000804003000002000040010000000000000000000200000000000008045008000840400000024040000002142040000201c000000440000108004000000080040002000000000084000011000900100600000020000004000204410c00080000000040008000000000000000048000000040000000000200080000090000812000080000500040000000000000220000000020802080020000001810000020040040000228060000000000000181000100002000040000020008000000000200100440000001000110000048000000020080002000004000004000101410000022000006000800000000000080040000001804000000000000002400000800414080000001004800000014000000000800800000800000008a2040800000001080000010200200000420000000000010000400000040000008000000120000001200022040000000000008808000000010040080000600000400840000180090000000000000844000000080180000000800000020020200000000000020008000040000000000000001000001000c0008001000080000020004080402000000800083010000048000214010040000000000000000000400200010000000000000004100001000000100002000000020001000000000800000000000200000000000004810000000000c002000000001000200008000000080004000000000000080004100000000000000000000c02010000050004100002000100080000080200000000800000081140400008000200010100020001140000004100040800002000000000000020002000400000041000000000210000000000a01000000000000000000001000080000800104000084040000a0208000080000000000008001000000002020001000000000000000010020000000002040000000008208000201102000000000004140000008000800020085221910004800004400001000410000001000000002000000000002110000800000000000342080000080000c0002000000010000020000100000000210102440c000100240800000020000100000000000108000400000000000000040200000000000021000004000000000400000000000000000000000228000000000800081000200020c1020000000008802100218500006240000000004040000001000000100000000000000000000000000040000008800000000000080400010000000040022000000000100600004000000820000001000008020001800080280000000000010800080040000000000004000000000400021000000008210020000080000001001000000000110000040000000000200204400000000200400040100000000004000005c04000001080000000020020080100000000000000008000000000000080080000800000080040000020000018c8000000001000000000008000000100200080000104018000400004000040000008000000010000000000000000001084010001100080000002000000400000000840000000000080004000800000000100102004200000000400000088000000000008100000000004000000000000040000008000000000000001000200300000180220482004200000000809002000000000010220800804420004620003880000000400400000080010000010000200000000080000a000080004000000402200030000004280006000002008211410002000100000004000900001420090000000000c000400000000000080020000008200140000000020000400000000002000000260010038000081000001108008010040000404800000000091801012000000004401000000008400100004008020000000000400000000040000000020001080800040000000000880204000004000001000000400020200000a0884100240002080a108000000004420040000000804000000000080004004000000000010004000001083100100000000800000040000100000002000400020002008000c0020000108000100000020024080000008005000010002040002000000000040000000000010000880020000004000102000b0401000000805008200080000000000900040001000002004108010040480020202000000000400001808000000000180ba0000504080004004000020084000010000000000000440000008000450000808002812200000100080008000000000100000000a0000800040000400003080a020010800010001000000901004200000004000082008002000200d000000000004022402200000000008000800000000025000200010000820080000000002000011080000c00000800000000200000400200000000040000080000400000a000048200000021000802480004800040000420008000402004000a0000000000100000400a4000000000000008020001000000000080000080000000000040000008001b000008000200002401300080000000000000400812000000041000000000040008080000000008020200000002000000008000004000004080000100020000000000400100400000841011000004000204401000004000800000400200211000100480000010402000001000808800100000001000002000000800280080008040000000200020030000442002000000401040040000000200000090000000002004020010000100000000058000040084009080000100001410000080082000002022000000820000000000000040800400020000220000200400008800000300400100404000080000002010804400000001000240200400920001000840000000000320000090000002000000080000008000000000001200000100000000020800080004000004000804080002820400000200000400020800000004800000000000200000100001000000000002008800000220000040180084000000041000020080002002200000b0408402000a040000000000000020000000040000200000008100000004102000020604400048000000008009000000000000100000000002000084040000020004040020000004000000000020012120000014002000000004803000002000000000400000000000000001800800008000000200c00021040040080004000200010000000000000600000000002049080008000008200c4000000000000010002000000042001901000000000000000000000080000000800000000000080100010000000a00000000800002000300000000500000080000000001000044000200000000001082000800000000000040000000210000040000020000000002000080008102800810000040000004000008000000100400008001001000000080200000000000000002000e0400040008000000040080040400000100100200200040030000001000008a000008002000000000000100104800000000000200000002600000800000400800500402000000000204200000000020000008800000004008000008004000000400002000400000000000020018000000020008000000402000100000000000000008008202044000004080002000040400040000100a00010010050020000000241000008000030004400000800008800100100800000410100010000000004210004000400000004080000000000000000020000000000402200201980020001100090008100080808000020000000404200000001084800002000004000000280000800002000200008000000a000000044200001000080402000000040000000000000000010000000000000000000800000602200280000000000880000080000110000400000100080000000020000100003400000000080020000000800000002040000000200080010000000410000001000010008000000000000000000200800000000000800808040000000020800000000000000400020000000400040000200008000000010080000000000000000000000200000000001000102004800000080800010042800020000000000000000020000100200000000000000000400002040000025400000024002000004000002000100400002000000000100000000a80880000280080000000000000000001000000008a3000000002000000000100004140000001090400200020008000000000000000400000000100c100000022201080040000080106004000080200c000000000000100020620800000000000000008000000600000400040000000200010000210640000002000a8080000000000010000400040000400000000010800000020000020000001080001084020000182004020020000000002000200000008001000200080001100000000000000080002000008040000000000000000040100400000000010402002200000080002001000002000000045080000004020800000000001104000400000024010004100020000221000008800241200001020000010000002400000002000100004004000000000000000000018000000000000001000000100410004000000002000800001008000010020000800000000008042000000000080000000040000000000030000000000000000004000008200080000000050080020040000000040000100000200000448100000000000000004000040000181000000004040001006000001000000000002008000802010060000000008000008820001500000000088000010500010208000000800024000200180000c00201100010405030010800200201104000000080000018000040001002040400010020010000020040000050002000110008800000020000080000200090000008030010040000202000248000800080008880000000011008050040004004100000000010040000000002000040000480030800100001010000004100001800000006000000400040000004000000000000010004010000000000000000000008002100200000200000000000100c00000000000000085000000000000000000000082000000100c00001021000000000000000000100020100101000000000000000000200860020041000000020000001501000440000040040100000000000120008006000000402880000020080000400000001040006003000000001000008c80000001040040000000010100000010020820002028010000000000000000800000088008000000000000000001044000400000020012808000a4000000000080000000800000000008020008420001000018040000000000000800004000000010000020001100000004000000000000000000090000014008000008800800020094004041000018000000001002004000000001000000000000001000200001048004801001000200040040020008020800001008000402000100000a00461801400042180000080000440000000000408000014000000000000000400000000001010000020000081000000000000000000000404000000400000010001820040100004000808000000000082000000020000482800000000000000004000080010080050001204000080280080800081000000000000004000210000144800008006508000220030000000000004080004400a0000000000100010000000000010080000000001000400800010000000000400080040000002010001000000000008144000002242000100000000120001002000011000000000000104004088080008880200210000210040040001000480400000014000220000004a00000c00000010000100000003000004400220004000288400200000000020008000000000000000100000000000801480000080404000000000000880000080400000001020009000004001040100000000000120800008000120000000002000000000000000000400020000204008000002000000000100000000000000000020008020002000000000a00000000000080200002090000810001008002680000800000000000000000000000400000020080100000000010020800044800100810000002400400000300000100400400800000000001100001000008000000000400000400200008000110002000300a001000000000000000000000004000044000000840400000000000004140010002002000080880000001220200000000004000020000001001000000600080000880100000000600000020000000000020000000000400021090008040100200000404000080000800000018000020004000001000000000240000000080000002020000000000000800000000000410c0002000900400240010240040040100800000002240000200000000100800080004020000000008020000040000000000100000000000000800000000002210000800000000040040200000000024000a40501000400001a20000000004000000240002002000000000000000000200000120000000002000000006010000010000000010400000000000012001400001000000000000280000000000000000400000000500001000000000000002800204400008080000080200000000100000024000060400000000802000000000080180000004000000000000000080040000010004000400001040000001008000110000210400000000000000004040200000040801000804000000000000010000000000000000000000000040000040200000008000881000002000100008000000020000020100000800200020400000020002000001000000000000414000004000000000000028000000880000000410002000280000000880020000020000000000000100000030000000008040001040400020000010d008000000010600800008000000100008108028200010000800004200000400000010000041080000010000000000000400009000400022000000081800000008108200510000000080020012000000000000400080000402402808040000000000000020060000000000000100000004000028180020000000000004040000a000000040000200020800001a00000000208000a000000004301010008600000812020000000100101004000001000006400000000000808400040011400000000000101000011000000080400000000040020008002080000012040000000000000100109000000008200080020000004000240060000000000004008000000000200400400000000070000800004090002000000000000000000020000000000006002004000001000430208200080088002800003000000002002200000004000000000000222800200410000800000000000104000000004104000000004008004000000000a02400800800002806000104000100024000000000000000000800040000008020c00000000800021000010110042000000008000001000040000100024410000000020001000100000a00200000020001000000000004a00401000000000200092a0011000000000025000001010802000020000004009000000100003000000060000000290040020000000040800004000118800040000080000000100000000140001000000000600500008000080011000000000006200108000000100000000040020000200000001022000140460800020000000000041800010000028000c0000008000000000000020000001001200081000000200010800000000000000c000000400810401400000000008020000000000040000040210104041000000000000008201000000201000880000028040100008200100001000800420200008100000000000000000000004081000006100010000002010c02180000002080000406001000202080000000000000000102000004400000800000000000400000002008000000000000000000011000000000020000080000280002400000400000090000000000000000800200081000000100400200000000008080200014010008060020000000100000040810008200000000000060808009000400100000000400000020000200000000100008220008000410200800200001000802800000300180400000004024c8001000000000200000b280000080101010000040802000002002000201004080028001020021001200008000048000001120008028000000000044402020008008000000900000000000000c180408600040800800100000000000400401200011040000011000020001108000c0000040000008204000980000c1040002001000284000100000002b000002200a00c0001001208000100000000800000040000100000004020081000000000004000840008000440002400000000004080000000000002200180101004040002000000404080001002800010000000000040006000004000400000402000000000000000024020040002000008000808040000000a00400000000000800000080000100040000010000000100018408080008100000800008000008000261020000010400000118080001100000200200400008004020000000008000008100801200080000020800000009000202040208080008d0000020004980000000450000000000001200484101000000000280080000500040000001040000000000006010000002200a000100000081820000440091004000080000020000000900000000000202084010000080009200000000800041400100000000000000000002000000001480040000000400000000040000004a40000020000800001080201000801004000000102000c0080000040020040000000100040000041000800002020000888000400042000040000000100000000400220000040040000000018001000000000080000200000000040010001000000000000008000044022000000004000401000000000001000802000000000040000000000000020000000000200000000000000008000000000000800000084000400018000200000004010000100010000010000401024000208001000000002000000010000000400026000400400800000002000000010000000000100000008080014000001c02000000400004a0000000100080014000020000082000892000180001004010000000140080300000000002008400000000008004410000000080808200b00000000020000800000004a040041000000308002000000001002080000000222080001000000000000188204000440000012000400000800000000000001000880000000020002000100400000408000000000000000000000000000000008000000100040000200010000010000800800000002500014000000000000400000000000008000000020000802000000000000800001000000000000000000200000000000400020208000000000020100000000000008040000400220040800000201000880020040800000010002100800000200000000000020020010000000000008000000002000000000418000000020111000000000080000000000000000204000000008000400000000000000000000400080040000000020000004000200001000000000000008100404100000100004000000180000000000128000201000240008000001000000000000000000800004200080040000000000120008808020800000002000030808400040000000000020000000410800290014000000410001000000001020008008000012010100000200000000000000000808080c104000021000064000002000004a00000100000002000000004900441000000002000000080800000200000000000002802000010202402400000040001020700441000210020800004001000000008000200000004001010804140008021840080000000180000400010010000000100000004000040800000020200000000000000000000000000100000000000000000010000101422000201040800000000400000000000000000000000000000000004000400060010081010406000200000000000000000000020000000290c000000200001000002008000000000060000000000000004000000001000008000000000010000000000000000000000000800028000023081080200002000000000200080880028000000000004000c0000000080000000080081220b00080800060000208000000003000000000014010000800020142000000000010418006080020000000001040000000000000002044400001808010011000000801200000000001020841184002000000000000002200000000484100000800008000021000002040000000000400000004802800022000103000000c000000900640000000000c00000100040080804001000000098410000200040022088000040024008002000000000100000180004000008204010000040008000010001000000008000000000022840000804c050001000000000102208000000020000000000000000005800001001020000000500100000002000008040000200008800010000e00000800000003200204000000701900980004440000108600000000100001040200000408300020010080800001000010000001008000008000208028000000000080880004002000010820000040008400000000010010000000400100002008000084001000021001000000002000000010000000000801000000011000003002000000000008100002000001100000101000000c000000000010030000040202104008000018000408000000044000200000008820005000000002000402002008000000080001000000000021200010800006000101000000060000020002000900010104000800000010180280008104010000000000000000008020000010002000020048000028088010001001000004240000400000054200000000000040000200841408000000000000019000000000822041000080100040001000100001020000000004000040000800400100020000000000030100000002001080000000000010028070002004000092000000810410040000000800008001005000a0000001005008000800100200000000000000100000000100000080000010004000a00100004080940220104080002400100000000000000200000000000000000200200018000000400000000180200000200001003006000102010000000000000000000000014200000001004000186000800802100000000080000000000800020000000000402000000000040000000200000200002000108000a000000002800010800400010000000010000000010020800000000080000008000000020000040000004001600410000080000000002000200004800004000000880004000002042010000001000000320000000000000000000008808080200c00000001080040000020000000040020000000000000080c004000010008810000000101102040001828000000000400100908000000004010000800000800040000a00000000000020100214010400200001000023000000500000a0000000040004000a0200000000042030008100040000001880000260200020008000000000005000100201010020000010004000800000001e0000200000180000044010200000200000000c002000400800000040801000000000002000828001000408000080004000000090000800001400008000021000400480000000000000000000000000002000101040000000000000002000080000000000028400100000204000000000800000201002042000000000408440400000000007000006000001200000800000000001000010040011004c000401000000002010100000800400220080004000010800200000000020400000000040000000002000000904000880400000800000125000004000000000000020000000000000040000000000000020001000000000400000000010000108000000080000020400000440100800000110000c0000200010c0080000000488000000080000000001000000000100000200000000000002000000c80000210060000064000008100001002084020000040000000008020000044400002800000000080800400000001000010001000004000000800000000000080000020000002000000020001100800c08100000440002000000040020c00002400002020000100008000200000000908088100400000000100001000000000000000008000001100000280000000000240020000000000000000001000000008200000202000008008004080080800000000000001001410800000000000012001000000044430000002060010010000240043001000081000000000080000004010008000810000000a80000010810000000000020008040000020008000000040010040802000000400000000100040000000000000000020000000500000000001000000000208804040000000200800011022000020000080000080000040240001000000040000080800000200000008000110000801000000000008000000002000000000001004000000110000080000000040000008040030000008080000000000080400000800808020000000000000000002300004000004001000000000010000880000000000100010000000000440000040000000020100e000000000010800004000000000200020000000000040000100040020000000000000000000010004001000000080800080020000000008000080000880200110200000040000094020040200004006800000010004040240000000010080000008000400000c001000000000400004400001200000022000000800850001001100004000000000000010000020400002000000909080000000080080000000100000000000000008100000400010010000000000000000000000000200000200001000000006010000008000000000000130008000000004000006008000000000000000000022000000080000001010001005002000808000013000080001000004050440000000000020040000004000002100000500004004000000004000001040000000400002008000000000000000000004400008000000000003080600000010040400028001088000804000000080000802001002080004080010004000020000000400002409800000000011010081040001240000400002100028100400008000000220201100000008088040014820020210090002005002010080c0000000000000008010400020c004000000008000000000000000082000000080060000000010008400001000108000000000000048000000000080a000100000000c01000c30000080000080060010002000040002600404000000000200040000000002008000200220000000000400000000008000000000000800010020000084001000000400040000008000800000000800001120000106010200420000000004a02010100c000000000005080000000100012100800082008020002480104400200080000000001002000000000000001000000004000002000200010000400801002040000000000000000000044000000018000200000000000400220020000000000000000806141003000000000021010000000000000000022010202000000000500001021800211001000046080b00000010c004000000000000000000000000000009080000005000000000000000012000000800000108000000008001000a00022000100000004000000140020000120080000000020000000002400000080800101000000340080200003004094200000000400041400000000100420800040402001200000000208202064000004200008000400000801002002040100000200000000000000002000000000000010000000000141100038000100000441080000100200912040200011008000000802208020401090000000002020010200040000208000000040200004000610010002104008000040000000000028040100000000080000400030018008cc0210101000011020000090014000005001005000002401100000004100000004010000a12080000000000200000400400100080000004002004a0000200000080100004000001804400020000800080800190000002000210100008000001000410000004000080000000000000000000000001000000480020000000000000000000000600000004040102020000020010a000010800102000000088000000001080002000005000000080008000000008000010000000000010000640020004000040000440000000000004080010108000000000004020000000000004000088000008000820010000c20000000000020000008000200000a2000000200000042000200802000000040004100000000460820300000000000002000201002000100100a44000000080a04900001000a000806480002441000209400088000604000001000002410020000000102000010840110060001020104000001080080808001000002002000005004000000400808001001000000020000040000000000100100a400a0000120000000000210000000000000040000000000000200010000180000000220082000000400002040100000100080018021454100800001000400020820000220100020000002000000000204300008000000004010220001000c00004000000000000400000000800180000120400000600000000144440100804080c000400000080000000008000002800020000100000000000190010400820000000001000000004200200008000040000000000100401000080000080000210834400041000003000000000000400000000000000000000020100000000400000c21080080000002000002004081404000000000000000020400001000000000a2000000001000040000000000080800403100000000000000000050000000002000409000000000004040000008024080a00201004000080000000000000002000000041220000000040000000041000200880020120020000001000000000000000000000000020000802000000000848800040000000006010004100000020000002000000000000000000000000010000800000108010004008000000580008004000000000004004000000200000000000000000040000420000000001800182008000000000008800000000002000000000000100208000000040080081211000000000000002000100200800000002000100000000200000400000800000082020143000000002200400000041001000208100200000000000402000000020682002000100080000800000010004001000000002000004000000000000100000004009000000800000000002004804000010000810000042008080280204000000000000000002000000000004000080000091000280100080200018000010800000001100400000840000800000008800000001001060000004001204000000802000004080000040000800022000001800800000000002000820000000400100000020010000000024000804001420000000000041200000000020200100008000403100100080800000009010000010001002008000000000010400000a400000000000000800400000092000000062002000000000002000004000100008800000000001104000000000200010000800022000000000400200008000040100000000800408000000010400000010000002010000400c000000000004020100000800002000002008020100000008000000000001010a000021004000040000000810000000000000000104040044000000000008004020000002000000000001004000000000000400080040004018000020008100400000000100000008200000018000000002040000480000000400000000000003800000000000000009000000811000028800000004005082000400c4000400002002002000000100000c01c000000204020000000000204080000000000000000880002000020002000100000000000000010010000001000000000000002000000060000003000000800008a00020040801020000400010000000000000001800000000000000028060000004100000000200000080400000000008000004023000000006000108000000014031001048002000008000409000000844020000000000010800100001800000000000000000000010000190001000201000010001c0018000020000101000000000024400001000000110000000080004000001000000080080000100000304410000800000000200000100000204020010000003880080900490080180000000000000000000000800004000008000000100400720000000200105000240000001200000020000000202100400000000000002000010c401000000008000800021000800442000620000400000400820000000000000000008000004001440040003000000080000020000000208000000000000440000204800620820010000000c20080000082100010000000000000800000000058200800000800000800000004000100092000000000011208400010101100010040118000028040002040000000040100000008004000000028080014000000000202010041080041100000004200000400000882004000202000000010000000200002010012002200000000000000020020000000008001002000400140c000c000000040000500c0040800008000210200c000002004040800000001380000000000100608040000401010800000000000100000210000200000004000008020440100080200c004200001808020000080081004000000000200850440000041000000180000002000000840000000000008000449020000880080014088000880000000000000200300010800440002004000000401000818000000000003020004000000084001440800000000000200008000040000000004080800000000012040340215000000100400801000020000120000000001000000008003200002020000001210600000040010403020000800000080090044020100480000010080500c14012204080c0010c0000200800001000000080300034020000000000000001002000000000004040008001210800004004000000800000000488200000000008000040000000000200001802500000204002018000000000801000004000008000100010400000002182001802004000204200208080040044001000000000000800800000c0080290000000140010000b000200000420400108000000000000000000500000202006a010040080803012008800040004000080008020000004000200000000100420400080000000010010000000002000000820080090820000004028210000042000000800000200000100010000024002001005000000810a40400001800000000000004000004000002a020000000628000080002001020010000040004400402402400000000000200000812000100000008048000008100048010200010000040880000200000000000000000000204000004000100010000020c42402000000404040180000000000000000000000000800000010000000004010000003008a04004000000800000000000081000004001000001a000092201000000800080000201004000000001000000000000000000200d0004000020005000000000000000002002000000800000102000000000240010400000000800000100008001000000000400000001040000000200014041000080001c0000b0000000000080002000001001100018000000000009020402008900240020010060040020000004008000000000400000802000102000400008000000024080801000000480100000000010020000000080000000004800040000000110800000000002102200080000000600000000000000000100000802818040200400001000200000020004000000000000000100084000000000040004040000004440000000000080000001000000000000010a02004000440120000800004010880000008000011000000000000040300000010104150400000001800000000a008000000000000400000010102800040900000110000402020001001800400100000804011002004000800200200248004200090060000200000000020004e0010020000000800080008000000200800401000004808200000400120440000080200080000000004010000010000000000000400000000000200002020024010008000000002200000202000080000000400000300801200000008000000000004800008005000000800000100000000000100210008000000000002000000000320400200000000000200001001000000000400000000802440000000010004000000000808010009024880001002000002008000001000440002000020800040000000001000000008005800000001008100000400100400000030200000000020008000000000809000000000022000000004001400080000000060000000000008000000000800100000800000062000000004020011000020000002cc0000400208000000200020001000000000000001000000d10008000064040000000024020000000002000000040000000000001200008080000201800000000104100000000000018010000000080000400004000010000210010000000012202000000000200100800100020040200000000000000000400400010000080000008080000c280200801000800000000000000010000400200040002000000002000000000200000100000002000000048020800000800000000004100000000400000000000000002208000020060041000000080008008086010000000000080000116000040000202000880000000000010040000480008200004008000000202000600000000000000090000000011000000000010000000040000002004000000000000028800000000000050000000000004000489508000000000001400000000810080004000000002008024001000280008060080009800100002000100000101000051820000000000400000a0008000200000008010000000000022400000041004000000010104004000120421000000404400100400048201000010000000008105000000000100040200201000008000000000400040208400200100200000080000800000001800200000000000400000000008000100000021409101400010100000888000000000082004010400002400100000000440230008000001000000000000600010000000000100000000000002010000000400008240001400200000000100000000000200000200100000008000200100000006400050001b000000004000201000000000000000080c8000000300000104000000100088000000300848200000020000100010204030000000000000000000000001200000010000100040000020010800c000000002800000000402000a20008000000000000000020000000000200100842000000800200041050000000c0000104148010020000c00000010291400000000000042000000000808000000001002400002408000000000c0000000000001000000000000400400000000001004000000000b23400000000000002000009000000000081208000400010003000000000010000800000000000008050000000000040000000000000000000000180040008004008000100008040420020000120000000010805881020000000000201800040002000000000024000a00000000000802000000100000400000000000080000200008022002020000020000000800000080200000010000800001000400000020000020000000400000001000000404800008000000010010060000000090045000000000400000c4080000000000000000441000010000004000000012000001100102000009220000000000002000000000401080108008000200000000000200010000000002380000002018000020000801000406000001041000000000200000000421008000018000000000000a2001000012001c000000004200004080200c00000010000922080000401100400000c0000020000000000001000a00000000000000040040000000080000002000000000080001000000100004040010000420000000000080880000000000000000010000020008000804080000000000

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
private def omitHi0 : List ℕ := [1024664302,1024664421,1024664482,1024664492,0,0]
private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0],[1024663964,1024664312,1024664431,1024664492,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0]
private def omitHi1 : List ℕ := [1024663964,1024664312,1024664431,1024664492,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨61,[0,0,0,0,0,0],[1024663482,1024664025,1024664373,1024664492,0,0]⟩,⟨119,[0,0,0,0,0,0],[1024662435,1024663601,1024664144,1024664492,0,0]⟩,⟨348,[0,0,0,0,0,0],[1024659836,1024662783,1024663949,1024664492,0,0]⟩,⟨543,[0,0,0,0,0,0],[1024656531,1024660379,1024663326,1024664492,0,0]⟩,⟨1166,[0,0,0,0,0,0],[1024649888,1024657697,1024661545,1024664492,0,0]⟩,⟨2947,[0,0,0,0,0,0],[1024641061,1024652835,1024660644,1024664492,0,0]⟩,⟨3848,[0,0,0,0,0,0],[1024630664,1024644909,1024656683,1024664492,0,0]⟩,⟨7809,[0,0,0,0,0,0],[1024618141,1024638473,1024652718,1024664492,0,0]⟩,⟨11774,[0,0,0,0,0,0],[1024597038,1024629915,1024650247,1024664492,0,0]⟩,⟨14245,[0,0,0,0,0,0],[1024560794,1024611283,1024644160,1024664492,0,0]⟩,⟨20332,[0,0,0,0,0,0],[1024523435,1024581126,1024631615,1024664492,0,0]⟩,⟨32877,[0,0,0,0,0,0],[1024472349,1024556312,1024614003,1024664492,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0]
private def omitHi2 : List ℕ := [1024472349,1024556312,1024614003,1024664492,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨50489,[0,0,0,0,0,0],[1024416956,1024522838,1024606801,1024664492,0,0]⟩,⟨57691,[0,0,0,0,0,0],[1024356321,1024474647,1024580529,1024664492,0,0]⟩,⟨83963,[0,0,0,0,0,0],[1024277992,1024440284,1024558610,1024664492,0,0]⟩,⟨105882,[0,0,0,0,0,0],[1024186131,1024383874,1024546166,1024664492,0,0]⟩,⟨118326,[0,0,0,0,0,0],[1024043031,1024304457,1024502200,1024664492,0,0]⟩,⟨162292,[0,0,0,0,0,0],[1023836451,1024205323,1024466749,1024664492,0,0]⟩,⟨197743,[0,0,0,0,0,0],[1023600609,1024034194,1024403066,1024664492,0,0]⟩,⟨261426,[0,0,0,0,0,0],[1023393073,1023862035,1024295620,1024664492,0,0]⟩,⟨368872,[0,0,0,0,0,0],[1023215780,1023761945,1024230907,1024664492,0,0]⟩,⟨433585,[0,0,0,0,0,0],[1023061206,1023649365,1024195530,1024664492,0,0]⟩,⟨468962,[0,0,0,0,0,0],[1022850804,1023530168,1024118327,1024664492,0,0]⟩,⟨546165,[0,0,0,0,0,0],[1022313033,1023396969,1024076333,1024664492,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0]
private def omitHi3 : List ℕ := [1022313033,1023396969,1024076333,1024664492,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨588159,[0,0,0,0,0,0],[1021674109,1022901192,1023985128,1024664492,0,0]⟩,⟨679364,[0,0,0,0,0,0],[1020885659,1022353473,1023580556,1024664492,0,0]⟩,⟨1083936,[0,0,0,0,0,0],[1020414174,1021969595,1023437409,1024664492,0,0]⟩,⟨1227083,[0,0,0,0,0,0],[1019587572,1021641257,1023196678,1024664492,0,0]⟩,⟨1467814,[0,0,0,0,0,0],[1018889196,1021055386,1023109071,1024664492,0,0]⟩,⟨1555421,[0,0,0,0,0,0],[1017913062,1020444617,1022610807,1024664492,0,0]⟩,⟨2053685,[0,0,0,0,0,0],[1017025448,1019966747,1022498302,1024664492,0,0]⟩,⟨2166190,[0,0,0,0,0,0],[1015950820,1019191638,1022132937,1024664492,0,0]⟩,⟨2531555,[0,0,0,0,0,0],[1014750104,1018482375,1021723193,1024664492,0,0]⟩,⟨2941299,[0,0,0,0,0,0],[1013413796,1017691403,1021423674,1024664492,0,0]⟩,⟨3240818,[0,0,0,0,0,0],[1012182601,1016654614,1020932221,1024664492,0,0]⟩,⟨3732271,[0,0,0,0,0,0],[1010369608,1015914872,1020386885,1024664492,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0]
private def omitHi4 : List ℕ := [1010369608,1015914872,1020386885,1024664492,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨4277607,[0,0,0,0,0,0],[1008866015,1014647215,1020192479,1024664492,0,0]⟩,⟨4472013,[0,0,0,0,0,0],[1007062451,1013338028,1019119228,1024664492,0,0]⟩,⟨5545264,[0,0,0,0,0,0],[1006073385,1012607715,1018883292,1024664492,0,0]⟩,⟨5781200,[0,0,0,0,0,0],[1003595754,1011854585,1018388915,1024664492,0,0]⟩,⟨6275577,[0,0,0,0,0,0],[999567275,1009871331,1018130162,1024664492,0,0]⟩,⟨6534330,[0,0,0,0,0,0],[995038114,1006101605,1016405661,1024664492,0,0]⟩,⟨8258831,[0,0,0,0,0,0],[991838368,1003296945,1014360436,1024664492,0,0]⟩,⟨10304056,[0,0,0,0,0,0],[989862026,1002142424,1013601001,1024664492,0,0]⟩,⟨11063491,[0,0,0,0,0,0],[987330481,1000925517,1013205915,1024664492,0,0]⟩,⟨11458577,[0,0,0,0,0,0],[984733214,998789058,1012384094,1024664492,0,0]⟩,⟨12280398,[0,0,0,0,0,0],[980475587,997013612,1011069456,1024664492,0,0]⟩,⟨13595036,[0,0,0,0,0,0],[975893663,994070623,1010608648,1024664492,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0]
private def omitHi5 : List ℕ := [975893663,994070623,1010608648,1024664492,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨14055844,[0,0,0,0,0,0],[970014713,989949507,1008126467,1024664492,0,0]⟩,⟨16538025,[0,0,0,0,0,0],[964735595,986552738,1006487532,1024664492,0,0]⟩,⟨18176960,[0,0,0,0,0,0],[960439303,982912555,1004729698,1024664492,0,0]⟩,⟨19934794,[0,0,0,0,0,0],[955843516,980374097,1002847349,1024664492,0,0]⟩,⟨21817143,[0,0,0,0,0,0],[951682161,977660659,1002191240,1024664492,0,0]⟩,⟨22473252,[0,0,0,0,0,0],[947429380,974155413,1000133911,1024664492,0,0]⟩,⟨24530581,[0,0,0,0,0,0],[941251416,971959961,998685994,1024664492,0,0]⟩,⟨25978498,[0,0,0,0,0,0],[930217939,967229914,997938459,1024664492,0,0]⟩,⟨26726033,[0,0,0,0,0,0],[917965006,956943972,993955947,1024664492,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0]
private def omitHi6 : List ℕ := [917965006,956943972,993955947,1024664492,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked

private def omitGroup7 : List Step := [⟨30708545,[0,0,0,0,0,0],[908682197,948673551,987652517,1024664492,0,0]⟩,⟨37011975,[0,0,0,0,0,0],[903619009,945694172,985685526,1024664492,0,0]⟩,⟨38978966,[0,0,0,0,0,0],[892582922,942597975,984673138,1024664492,0,0]⟩,⟨39991354,[0,0,0,0,0,0],[878832952,932574276,982589329,1024664492,0,0]⟩,⟨42075163,[0,0,0,0,0,0],[860498418,920908115,974649439,1024664492,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0]
private def omitHi7 : List ℕ := [860498418,920908115,974649439,1024664492,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7 : Saved := eval% run omitState6 omitGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge7 : run omitState6 omitGroup7 = omitState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood7 : Exact (referenceRun [1] [42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo7 omitHi7 omitState7 := by
  have fit : fits omitLo6 omitHi6 omitGroup7=true := by decide +kernel
  have checked := run_exact omitGroup7 [1] [26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo6 omitHi6 omitState6 fit omitGood6
  rw [omitEdge7] at checked
  exact checked

private def omitGroup8 : List Step := [⟨50015053,[0,0,0,0,0,0],[848698956,910513471,970923168,1024664492,0,0]⟩,⟨53741324,[0,0,0,0,0,0],[837742768,902440280,964254795,1024664492,0,0]⟩,⟨60409697,[0,0,0,0,0,0],[828942831,898152465,962849977,1024664492,0,0]⟩,⟨61814515,[0,0,0,0,0,0],[815169318,890757346,959966980,1024664492,0,0]⟩,⟨64697512,[0,0,0,0,0,0],[799213169,879866830,955454858,1024664492,0,0]⟩,⟨69209634,[0,0,0,0,0,0],[782453066,868422803,949076464,1024664492,0,0]⟩,⟨75588028,[0,0,0,0,0,0],[768384166,858041094,944010831,1024664492,0,0]⟩]
private def omitLo8 : List ℕ := [0,0,0,0,0,0]
private def omitHi8 : List ℕ := [768384166,858041094,944010831,1024664492,0,0]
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
private theorem omitGood8 : Exact (referenceRun [1] [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo8 omitHi8 omitState8 := by
  have fit : fits omitLo7 omitHi7 omitGroup8=true := by decide +kernel
  have checked := run_exact omitGroup8 [1] [42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo7 omitHi7 omitState7 fit omitGood7
  exact transfer_rows (omitEdge8) checked

private def omitGroup9 : List Step := [⟨80653661,[0,0,0,0,0,0],[753629306,849037827,938694755,1024664492,0,0]⟩,⟨85969737,[0,0,0,0,0,0],[736096556,839599043,935007564,1024664492,0,0]⟩,⟨89656928,[0,0,0,0,0,0],[718016144,825753484,929255971,1024664492,0,0]⟩,⟨95408521,[0,0,0,0,0,0],[696829111,813424665,921162005,1024664492,0,0]⟩,⟨103502487,[0,0,0,0,0,0],[0,800331598,916927152,1024664492,0,0]⟩,⟨107737340,[0,0,0,0,0,0],[0,0,908068938,1024664492,0,0]⟩,⟨116595554,[0,0,0,0,0,0],[0,0,0,1024664492,0,0]⟩]
private def omitLo9 : List ℕ := [0,0,0,0,0,0]
private def omitHi9 : List ℕ := [0,0,0,1024664492,0,0]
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
private def omitState9 : Saved := [omitState9R0,omitState9R1,omitState9R2,omitState9R3,omitState9R4,omitState9R5]
private theorem omitEdge9 (k : ℕ) (h : k ≤ 5) :
  row (unpack omitState9) k = row (unpack (run omitState8 omitGroup9)) k := by
  have point : row (unpack omitState9) k = rankAfter omitState8 omitGroup9.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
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
  exact point.trans (rank_match omitState8 omitGroup9 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood9 : Exact (referenceRun [1] [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo9 omitHi9 omitState9 := by
  have fit : fits omitLo8 omitHi8 omitGroup9=true := by decide +kernel
  have checked := run_exact omitGroup9 [1] [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo8 omitHi8 omitState8 fit omitGood8
  exact transfer_rows (omitEdge9) checked
private def insertLo0 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi0 : List ℕ := [579661750,734417516,880884704,1024664492,1155557709,1283981312]
private def selectedState : Saved := onlyRow omitState9 3
private def selectedRef : List ℕ := R86RankSplit.keepRow (referenceRun [1] [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) 3

private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  intro k hk q cap lower upper
  rw [selectedState, onlyAt _ _ _ hk, selectedRef, R86RankSplit.kept _ _ _ hk]
  by_cases eq : k=3
  · subst k
    simp only [if_pos rfl]
    exact omitGood9 3 (by decide) q cap lower upper
  · simp [eq,empty,expanded]

private def insertGroup1 : List Step := [⟨128423603,[0,0,0,0,13631614,1283457024],[547611728,708085353,862841119,1009308307,1153088095,1283981312]⟩,⟨130893217,[0,0,0,0,13631614,1283457024],[509159265,678504945,838978570,993734336,1140201524,1283981312]⟩,⟨143779788,[0,0,0,0,13631614,1283457024],[471197783,652939053,822284733,982758358,1137514124,1283981312]⟩,⟨146467188,[0,0,0,0,13631614,1283457024],[429476740,617664971,799406241,968751921,1129225546,1283981312]⟩,⟨154755766,[0,0,0,0,13631614,1283457024],[392757222,584232506,772420737,954162007,1123507687,1283981312]⟩,⟨160473625,[0,0,0,0,13631614,1283457024],[355052464,553230847,744706131,932894362,1114635632,1283981312]⟩,⟨169345680,[0,0,0,0,13631614,1283457024],[305051592,524398144,722576527,914051811,1102240042,1283981312]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi1 : List ℕ := [305051592,524398144,722576527,914051811,1102240042,1283981312]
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
private theorem insertGood1 : Exact (referenceRun selectedRef [169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  exact transfer_rows (insertEdge1) checked

private def insertGroup2 : List Step := [⟨181741270,[0,0,0,0,13631614,1283457024],[252421468,486792862,706139414,904317797,1095793081,1283981312]⟩,⟨188188231,[0,0,0,0,13631614,1283457024],[198442830,440609699,674981093,894327645,1092506028,1283981312]⟩,⟨191475284,[0,0,0,0,13631614,1283457024],[131578539,389918114,632084983,866456377,1085802929,1283981312]⟩,⟨198178383,[0,0,0,0,13631614,1283457024],[63033780,329756922,588096497,830263366,1064634760,1283981312]⟩,⟨219346552,[0,0,0,0,13631614,1283457024],[2701313,282380332,549103474,807443049,1049609918,1283981312]⟩,⟨234371394,[0,0,0,0,13631614,1283457024],[0,237072707,516751726,783474868,1041814443,1283981312]⟩,⟨242166869,[0,0,0,0,13631614,1283457024],[0,172238674,479239576,758918595,1025641737,1283981312]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi2 : List ℕ := [0,172238674,479239576,758918595,1025641737,1283981312]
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
private theorem insertGood2 : Exact (referenceRun selectedRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo2 insertHi2 insertState2 := by
  have fit : fits insertLo1 insertHi1 insertGroup2=true := by decide +kernel
  have checked := run_exact insertGroup2 selectedRef [169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo1 insertHi1 insertState1 fit insertGood1
  exact transfer_rows (insertEdge2) checked

private def insertGroup3 : List Step := [⟨258339575,[0,0,0,0,13631614,1283457024],[0,118836108,430578249,737579151,1017258170,1283981312]⟩,⟨266723142,[0,0,0,0,13631614,1283457024],[0,28633551,385559250,697301391,1004302293,1283981312]⟩,⟨279679019,[0,0,0,0,13631614,1283457024],[0,0,308312570,665238269,976980410,1283981312]⟩,⟨307000902,[0,0,0,0,13631614,1283457024],[0,0,242288365,615313472,972239171,1283981312]⟩,⟨311742141,[0,0,0,0,13631614,1283457024],[0,0,152970331,554030506,927055613,1283981312]⟩,⟨356925699,[0,0,0,0,13631614,1283457024],[0,0,91273751,509896030,910956205,1283981312]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi3 : List ℕ := [0,0,91273751,509896030,910956205,1283981312]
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
private theorem insertGood3 : Exact (referenceRun selectedRef [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo3 insertHi3 insertState3 := by
  have fit : fits insertLo2 insertHi2 insertGroup3=true := by decide +kernel
  have checked := run_exact insertGroup3 selectedRef [242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo2 insertHi2 insertState2 fit insertGood2
  exact transfer_rows (insertEdge3) checked

private def insertGroup4 : List Step := [⟨373025107,[0,0,0,0,13631614,1283457024],[0,0,27543920,464298858,882921137,1283981312]⟩,⟨401060175,[0,0,0,0,13631614,1283457024],[0,0,0,428604095,865359033,1283981312]⟩,⟨418622279,[0,0,0,0,13631614,1283457024],[0,0,0,404298317,847226374,1283981312]⟩,⟨436754938,[0,0,0,0,13631614,1283457024],[0,0,0,379212759,841053255,1283981312]⟩,⟨442928057,[0,0,0,0,13631614,1283457024],[0,0,0,327441667,822140816,1283981312]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi4 : List ℕ := [0,0,0,327441667,822140816,1283981312]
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
private theorem insertGood4 : Exact (referenceRun selectedRef [442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo4 insertHi4 insertState4 := by
  have fit : fits insertLo3 insertHi3 insertGroup4=true := by decide +kernel
  have checked := run_exact insertGroup4 selectedRef [356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo3 insertHi3 insertState3 fit insertGood3
  exact transfer_rows (insertEdge4) checked

private def insertGroup5 : List Step := [⟨461840496,[0,0,0,0,13631614,1283457024],[0,0,0,274044583,789282163,1283981312]⟩,⟨494699149,[0,0,0,0,13631614,1283457024],[0,0,0,232334742,768743732,1283981312]⟩,⟨515237580,[0,0,0,0,13631614,1283457024],[0,0,0,203963312,747572322,1283981312]⟩,⟨536408990,[0,0,0,0,13631614,1283457024],[0,0,0,174727862,740372302,1283981312]⟩,⟨543609010,[0,0,0,0,13631614,1283457024],[0,0,0,129993783,718336872,1283981312]⟩,⟨565644440,[0,0,0,0,13631614,1283457024],[0,0,0,91787745,695638223,1283981312]⟩,⟨588343089,[0,0,0,0,13631614,1283457024],[0,0,0,68412701,680130834,1283981312]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi5 : List ℕ := [0,0,0,68412701,680130834,1283981312]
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
private theorem insertGood5 : Exact (referenceRun selectedRef [588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo5 insertHi5 insertState5 := by
  have fit : fits insertLo4 insertHi4 insertGroup5=true := by decide +kernel
  have checked := run_exact insertGroup5 selectedRef [442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo4 insertHi4 insertState4 fit insertGood4
  exact transfer_rows (insertEdge5) checked

private def insertGroup6 : List Step := [⟨603850478,[0,0,0,0,13631614,1283457024],[0,0,0,11712421,672263179,1283981312]⟩,⟨611718133,[0,0,0,0,13631614,1283457024],[0,0,0,0,623430554,1283981312]⟩,⟨660550758,[0,0,0,0,13631614,1283457024],[0,0,0,0,580551328,1283981312]⟩,⟨703429984,[0,0,0,0,13631614,1283457024],[0,0,0,0,571730997,1283981312]⟩,⟨712250315,[0,0,0,0,13631614,1283457024],[0,0,0,0,553841750,1283981312]⟩,⟨730139562,[0,0,0,0,13631614,1283457024],[0,0,0,0,526378665,1283981312]⟩,⟨757602647,[0,0,0,0,13631614,1283457024],[0,0,0,0,498148033,1283981312]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi6 : List ℕ := [0,0,0,0,498148033,1283981312]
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
private theorem insertGood6 : Exact (referenceRun selectedRef [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo6 insertHi6 insertState6 := by
  have fit : fits insertLo5 insertHi5 insertGroup6=true := by decide +kernel
  have checked := run_exact insertGroup6 selectedRef [588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo5 insertHi5 insertState5 fit insertGood5
  exact transfer_rows (insertEdge6) checked

private def insertGroup7 : List Step := [⟨785833279,[0,0,0,0,13631614,1283457024],[0,0,0,0,488564811,1283981312]⟩,⟨795416501,[0,0,0,0,13631614,1283457024],[0,0,0,0,429211816,1283981312]⟩,⟨854769496,[0,0,0,0,13631614,1283457024],[0,0,0,0,408708511,1283981312]⟩,⟨875272801,[0,0,0,0,13631614,1283457024],[0,0,0,0,377264699,1283981312]⟩,⟨906716613,[0,0,0,0,13631614,1283457024],[0,0,0,0,334030873,1283981312]⟩,⟨949950439,[0,0,0,0,13631614,1283457024],[0,0,0,0,277835717,1283981312]⟩,⟨1006145595,[0,0,0,0,13631614,1283457024],[0,0,0,0,231113863,1283981312]⟩]
private def insertLo7 : List ℕ := [0,0,0,0,13631614,1283457024]
private def insertHi7 : List ℕ := [0,0,0,0,231113863,1283981312]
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
private theorem insertGood7 : Exact (referenceRun selectedRef [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo7 insertHi7 insertState7 := by
  have fit : fits insertLo6 insertHi6 insertGroup7=true := by decide +kernel
  have checked := run_exact insertGroup7 selectedRef [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo6 insertHi6 insertState6 fit insertGood6
  exact transfer_rows (insertEdge7) checked

private def insertGroup8 : List Step := [⟨1052867449,[0,0,0,0,13631614,1283457024],[0,0,0,0,170445164,1283981312]⟩,⟨1113536148,[0,0,0,0,13631614,1283457024],[0,0,0,0,120052546,1283981312]⟩,⟨1163928766,[0,0,0,0,13631614,1283457024],[0,0,0,0,81150189,1283981312]⟩,⟨1202831123,[0,0,0,0,13631614,1283457024],[0,0,0,0,41280701,1283981312]⟩,⟨1242700611,[0,0,0,0,13631614,1283457024],[0,0,0,0,14155902,1283981312]⟩,⟨1269825410,[0,0,0,0,0,1283457024],[0,0,0,0,0,1283981312]⟩]
private def insertLo8 : List ℕ := [0,0,0,0,0,1283457024]
private def insertHi8 : List ℕ := [0,0,0,0,0,1283981312]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState8 : Saved := eval% run insertState7 insertGroup8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge8 : run insertState7 insertGroup8 = insertState8 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood8 : Exact (referenceRun selectedRef [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo8 insertHi8 insertState8 := by
  have fit : fits insertLo7 insertHi7 insertGroup8=true := by decide +kernel
  have checked := run_exact insertGroup8 selectedRef [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo7 insertHi7 insertState7 fit insertGood7
  rw [insertEdge8] at checked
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

private def terminal : Window := row (unpack insertState8) 5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_exact : FourthExchange.GlobalLow.slice terminal.bits terminal.offset 1283457024 524288 = modelMask :=
  by decide +kernel

theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = R86RankSplit.branch 1283981311 3 lowWeights highWeights (1283457024+i) := by
  apply bitViaTerminalSlice terminal modelMask 1283457024 524288 i _ inside mask_exact
  have clipped := insertGood8 5 (by decide) (1283457024+i) (by change 1283457024+i≤1283981311; omega)
    (by change 1283457024≤1283457024+i; omega) (by change 1283457024+i<1283981312; omega)
  have lowOrder : [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] = lowWeights := by decide +kernel
  have highOrder : [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] = highWeights := by decide +kernel
  change (expanded terminal).testBit (1283457024+i) = _ at clipped
  simpa only [selectedRef,shared_reference,lowOrder,highOrder,R86RankSplit.branch] using clipped

end HighBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro i inside
  exact HighBand.result i inside
