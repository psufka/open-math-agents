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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x800000100000000000002000007000203008000000100042020010000300004800000800000000002000800000800080002000000008000400000080000000000080200000040200004006010000008000000000011000004000080200000008000000002000000000000000000000000800000000000400040000000000000001000000002000004800000000600850400000001000000000004640000400240000002000000180008000040010001000000000400000000004100400008000002008000042000000000040100000000000800020000000200000008100080860001009040104000804000800008002800000040000000000021000100000000100000100000008000000000800000110000c00000000000000002000082005c9000000020000120001004005004000000200000000000000000000088000000020e0020080000000004000000000000004000000020000000000002000010000400800000040a00000000008080200000000040000000000000000100021000000000000014040000020200000000000000000008000008000000000000000000008020000004080020082000000004010000000000081000000000400000000000000000000000000000044000000c00200000080000040000002001000000020000008000080000000000080080408040200000400040100400000000428004000000000000010000040004002008020000010000003001002000020000000400010000000000000040004010820400000010040000000002008100000010200000008000010000000000800860000000000020000000000000000000000000000000100060000000000000000014090000002100404040000000000208000080000000000000200420000408340000b0000002000000000002100000000000000000000000008000010804a1000110400100a00000000100000000000000040000048000000000000040000000000000000000000000000000001040014000000200000080000000000000001020010000000401000000800000002200802001000800000400000010000000040000000000000440000090000100200940000620000000000000000000c0000080003002000002000000008020040000081200000200000008000000000000a000000000400020000000000004400000000000000a000000004000000003000005200000004000000022108000000400818000004000401040000000000004000000001800000000000200000040000000000200000000300000c00000080001900000030008002000000002000400000002000000000000200008000000c01000004000400004002018000004000c22040000000000200010300000000000008200004000000000c00000000130100002101000080000080000018000000100010000000008000400000001000000100000100000400020000000041800000000000000e000500000000000000000000004000003000000000002800000002101000000000002004000000400000a00001800400000000406000000200000c00000000002000040c00010000000000240000000a00200800000010800100200000100060000002004000080004084000830000012000004000000000000000010100008000800000000002000000000004000000000800000044000002000800000410000000000001000000000000200001000000400800400008040000040002000000000100000000000000000000400008000000000004001800000000000410300108000000008080100000000001800900000000000000001020008004100000000000000000000400001400480000008001000201000000208040000000040100000060000000000000000000000000000004000004800200000040000200002000010000042000010000000000000100000080000000000000100000200c0200240000000020008c0000000000800000400201000000000000c0202803000010100801004000000108000800040000000000020000440000002000208a000000610000200044000000000040100000000000020000400001000000200000004020000000000800200000000000000100010200008000000040808000000000102400008000000040800204000804200000020088000000000000005000000448000000000000400000490041008000000018004000000000800001005000002000080011001400000c02200000000002000000000001400400004008600040000004800000100000002004060000a00480000021000000020100000000000000400000000100080000004180040824004820500100000002080020000000400000008000000001000000c000030000040000008880010000001810000008000000001002000002000000000000008040000100021800000000000000000040c00000000100003000000000000600080006004000008200000021000040000000002000800000000102100a000000000044000180000000800000000000000204000000000000004400000000000010000400000002000800000000080001000800000a0200001000002000000003100004820000000010041000008010008000001100000000008000000000000002000000084010801100800000102000001004000400000400000000001080100000000014800400004000802080000000000400000002080000000000000000000808200400000000040480000004000180004008000000000000000002400008000000001000400000002200800000000008000000008001100000000800000010000400000048000001000000400000200000000800000000000002000000100010400000002800000000000100020000004002440000000002000801000002040000000000000400001000002200000000000002081000000000080004020000000000800000000800008000000000008000000000000000000000000000044000000200000000000000002000020000000000000009040000000002000000000020040016000820000000000004000000000000000000018000000005000000000001000010000000000800000100002100004400208002000006400020000000000000000800000000180001002200880000006000000001000808000010000000040002000008000800000000000200000001000000000000008204408000000900000000020000200001042008400800000800000022000100000000400000000000000800000000000020010408000000000000080000014000000600100000000042000000000000000000000000400000080080000000001040081000002000000000000004000000000000100000060000000010000100000800010020000000000010000000000000000010000000000100400000040001000000000000100000000000000002002000000004080020000000000220020000800040001001000004008200020000000000000000000000000010100000200000040000000000008000000000000100200000000040008000000000000200000000002001000000000004000401000800100000000000000000000000000000081000000000200000002200080000000000000000000020000000100200000000080191000000000000400008020300080000000050000000800010001000000000000000000000400000000000000000020001000a0002848000000020003004000000000400000008040010000008000010000000000000040000040000008000020800000100000000000000090000000000000000000000000040800020000000000084000000000000000000000000000a0000000000002001000080000001004000040000102800000000002000000402200000000000040000000122000182000000400020001000400004200000000000020880400000000100020000000000000000004000000002080002200000000000000000000010020000080000000000000080400020000000000000000800400000000008000900000400000084002200000000000000c000400200001000000010000000001000000000000004410000010000000010000000000000000200000000000000004010000410008020001810000002000100000000100000000000000402401080000080000000408000000005000000800000000000000000001000800000000004002a000040008004008000000000001000008000000000000000000000000000000000480000000000004000810000800000000080100000020000000000000000002000500000400000000002000000004000000200000008000000020000000000000001000008006010040002000000000800008000000000201000000000800000040000800000000000000000000000000040000000100000000200008000048000020000000000001020000000000000000004000000001200000000000000000400004000000000400000004000000000000000804000000000c02000000000000422100100000100014000000001000000000400000020000000200002000084002000002000000000100080008020000000000000000000004000000001000001002000004000104000000800002800000010000000000000200102000000010800400000800100000000008000400000000000000000000000080000c10000000000080000000002001200002002004020001040200000000000000024000000000200000000000000000000040000002000000000000000000000000010000000400000000000000020080000000000182200080000010000800004000000000000000008000080000000000000008020000000800004000000000000080002000000040004028000022001000000000400000000000001004000000000200501008000000000000000000000048000000010000000400080100000000040002080000000000200000402000000008000000000050008020002000108101020000020000000001000000100802204000000404000800040000010200001000002000000000040200001040000000200004000000200800800000000100000040000020000000000004080000200020810000001000000800000000020000002004000080280000000410000040000000000000000000400800000000000100000080002000100040000200000000000080000000000008000000000000040000000000000100000110000020800003000000000000000000002000520200084000000000080000020000008e000000100000020000000000804000080008000008000000480000000000000000000020010000004000000200000402000004000600000000004040c00008000080100000000000000400000010010000000008000000100011000000100002130080000000000000000000000000004000090000088011000000000022040000000004010120000008000020000410000a0000000000000000000000000000100000000000000000000080000002000000000000000000000000000004000800000400000000400000000000400018000000040000000000000001000000000000400a000006000000008400000000001000000000800000000000000000000100000040000000800000080000000002000020000001040002000000800000000000000000200000000000000008000000400000010000010000000000100000010100100010200000000000200200000040000000800000400000300000010440000000000000000000000000000004800000000200000008000000008080800000020000000000000000200002000000000800804000000200000510400000800003040000000000200010000000000000000080000000000000200100000020440000001200080001080100010000000000000041100100200000000021000000000020080400000020a000040000000000100080000000000000000000008180041000008000400000000000089200080000000000020080000000000000800000000000003080000000004400000000040004000080001000c00000002000000200c00180800000002040010080000400002080000001004002000000004000040020000080000002000000080000000020010000000000000000000000000000000000004000000040004000000000000000000000000050080008000020008000000080080200000000000040042000000000000000400000080400000008000000000000000000000001000202008000000000000000080008000000000000000000000400100208100000000000000000000100000000000000481000020000000000080000801000000000080200000000000000020002000410010000000800040000000008018800000002000000008000002000080034000000000000000000002000000000000000210001000001000000200000004000000400000800000000040000100800800000000010000000000080001000001000008080100000000001000000000000000000400200100000000000000004500002000000010000c00000002000080000100000000004000c0140040000008020008000000000000000000100000000080001000000220000000000100082000000080010848000400000000080000000000400000000000200080000400000001000000010000000000000000000000000002000000000006000000000280000108000000000000020000020000004080000000000084200800000000000000001000000000000000080028000209000000080000000000100000000041000011000008000800200000001000000000480000100000000000000440000000000000010000000000000000000802100000020140000000008000000000000000000000000100006044000000880000000000400000000400000040000100080000010040000000000000004000000000000000000200400004000002000000000000000a0001000880000000000020000000000001000020000000408800200040001000080400100000500100020000008000100008000000000100000000000000400000040800081000000008000000100000001000000004010000000101000040000000800020000040002080002000000c002000002000000c00000480000002000000180100400000008c800004004000800000000000001000800000100000000001000000002004003008000400000208002001000001000000000000200000000000000000000000000002184000000200080400000100000080680300010408000000800000000200000000000026004000201008000000200400002000000000001000000000480000018000000000000040000000000088000000000500000000000280000040040000800001000010100000000080010100002000000080000000000000400420080200000000010000040000100000000100000000000020000022003000000000008801000000000000000000000000001004002000028000100000200010060000000010000100000001c000000080000000002001000000000000000000000040004000400000000800000000402020081800001000000000000000800000002000802008040000200000000000200000000042000000000000000000002004000000000000000040000000400080200000000000000000800008200000100000400001000010400200020000000000806000000000120000004080440020100000008000000000000c20000000000004000411080024000000040000040200008800000000400000000020001000202040800208000000120089000000020000000000000001000000000100200000008020010000080000008200000000000082000060040000000008000020009040000000000000000001440000004000000020000000000200080400100000090020000000002a00200000000000a000000000001040000040000004000000200000804000200010000010000000a000020009000000200008000000040000000000004080000000000000000800000001000004000000000080000000020400002000800800000000000000008800000003000002000000000000400000020010000000000000180200000004000004000000084201021083000800000001000408000020080000000000000000004010000000001000000100010004000400000000802000000802000000000090004800000000240020040000800004000000000200c01000001000005004040000000200800000000000000000000081000200004800004000000020000000000800280000000024010000040000100000400000000400000200020090000000000001002400404040000008000000000001000005000000010001000400400000081801010000000000200002800000d002000000000000100000000000002088000000000801040a00004020104100004000000000000800000000000000800000040000100000000008000400001000004084000000000000020000008008000400000000200200004018002000008040001000080000000004000000040002000000144000000000000600010000000080000008001000020020002882000500080000000000110008010000000400820000000080004200404000000000000000002000000000000000000000000000000800000100000000040000000001020000010000004040000000000a00400000000000001000000080000200000800000180400040000000010004002200000000000000000000000000800000000200020000000801100080000000020010400000000000008000880000000000005000000010000202400000080000000000000000000000000088000800008000000201000000000000001000000002001000000000000000008000202000000000000000000008800080000000000000000000000800800000000100000810000400000000000044010000000000100080210000100000400000000001801000000080000100000000040080000000000100208100011000040000000000000000000000000000000000000000800000000800000000000000800800000000200100000000008000000000012000000000000000000001000002000080000000400000000400000000000000000100020000000001000000000020000420000000200000000000000800000000100300000000010000001008000100000000000000000000000000200004002001001000000080100000000100000000800000200000000000200011000400100000004000004000009c00000000000000008010000000000000002230000000001000000000000000000000000000000000100040000080000000804001000002000000020020400000000000000000030800000002200088000000000010080040000001200000004000008002000000000100000002000004c000400600000808021000000100000b20000000000010000004200000000000000000004008000020000010000403100002000000000000080000000000000000000000000004000000100000000010000000800000010008000001000000010000000010000000000000000000004000000000000000008000000020030000000800002004008400000010000400000000001080080180010000000000004002006000008000000800000000000000000000000000410008082200000000000000000000010008000000000000000404000000000440000008000000002000000000801100030000000000000044000080000000012002080001000020000000404001840000800800000020010008400004000000080006010400100008000040010400000008000001004000000000200000010001000080080080000040200000800a80040000000000000000001000000811000200020042000000020000400002000c00c01000000010000200088008000800002820000000000004002010000020000000100000000000004001000800020010000000000022000000020020000000400000200000040000100000000c00000000000000000210100000a00000049100000000008180400000000000080100200810008800000200000004000000400000090000002004002200000210800040000000180000020000000c000000000000800008001000000000000000000000000001001000001000000002000000000000800000042000002000000000020c100209004000020000000040004000010000000001004000000000000000000002000000040000208000800030401000004000000000001020000000000000400000000080000000000002000000200000080100200000000000008000400000000002000400000004000000440200101044004010000000000000428000100000000000000000400020000002020800180000080804010100000000080200001010100000000008004000000000080000000080000008000002080002000004000800800000002020000000000085000000000000000040100044800000500000002008023000000000000a01080c9800010281000002000040000480501000080000000000000000000082000000140000001000000100000200001022000000800000040000000000024080100800000084200000000000040100110000200000000010000000000000040030800000028000020080004b0010040004000002000000000001002000000400200400003000004001080004000000c0000080000000008804100000000000000110000000040000410000000000190000080404000000000000012000000800003000040000002000000080000100000000000500000010800000000000000000000001008000042008004010000122a00800000020004820000000000100800000000000004004000000001000000040000004010220000000800120000080000a01002000080000000088200000400101000000000000000040000031000000000000000000000000000000000020000000000000220811004000000080000508000010000080100080000100000010400120000000000000400400000200080000000820000000000040000080200000008800400042000000001000000004010008000000000040000200000008040000020080000000000081020000104010000080000030400200000003080080000000000000000000800000000000800000010000200000000000000000040000000011000000200200000000200800080100000000000000400000020000080000000000000000010000000008000420000000000000000000000c8000000804000240000040420000002004008000000200000000000000000002080008020000000010040080040244000010002010000000000000004000000000800050004000800002028000000000000080000000000010040000800004008200c0040000100000000100000400100020880000000000008000000800000000000400000000000000000000000400000000c000090000000020002000800000000040011440000000011000000000000000000002000000001000004000000002000000000000800000020000002020000304000400000000000400004000000000100008000000000000000000000000000000000000000000820000010000000000000000000200000200000010000310000000000010000880000200040202000000008000000000808020000000000000000400001040080000000000920000101000800000000000200000008000000000424202000000000080000200a0003000000001200000000000240400220000000080004000000000000001000000040000040084200000008004000000000002800000000000008100000000001001040000808000000100000040000020000000000200000000000000041000108640120008000081002080040000200000000080008000008088800000020000084000000000000010000002000002000004008000040020010000000044042008000000000004000000008000000000000010001000000000000000000040000000000000104000000000000000820000020000000000000820000800000000000800400000000040000002000000000000000008000000100000001000000000010000080400000c00008011020000000000000000000000000000000000040200000000000000000808000000000002800080000000c080000000000400000010004000000000200000000000000000000000060200000202002110200100000020000000000000040000000000000000c00000020000000000000000000000000000000000000000000000000820000000008100800000000000020000000201000000000804000000000400000048050400000000000000004000000000000000002080008000000008040000080001080000000100010000900000000000002001100000000000000008000010000800000c008000008008000000404000800000000000000000001008004000010003000100000000000000000000000008000000000000010000000000000800000080000002900000000000600000002000090000000000000000000800082000100008002008000000000001000080000000004100040400000800080002010000000000000002000010000000010000801000203400000000000020000000004800000004000000000000040022000000000000000001004000000040008000000200000000000020000004000001080000040000010800000002000000000000004080400000200014000080000000000008000009000400008c0000008000400002008200400000008000600000010000400000000040000600000a00100000001000020000000000002080000000000020000040001000000000000000880040000000002000000200000400000000a2000000000000008000000810001000002000000200000000000000010000800000100000000000000000000400000100000000001000000000000010008004000840000000000000180000008000000000000002001000400008000802002000010000000000000002000001201000005000800100018006042000000008800400000000220004000000004000000000000000000000000400000000000080000100084100000001401000000200080000022000000040060002000000000400000200000000000010000000000102000000400008000020000040100108100002100000000400101000002081000000000400000080020000000000000080008000000010000000000800000000040002080202000000400000800000000200000000000000000020000080000000000000100000040002100000200012000000010000000000000000000040010080021001040000200000000011040000004000000200002000000000000000000000000020000004000000000040002000200001903000008000004000000000803801000000000040000000000100008000000000400000400180090000080000000020000020001001000008080200100000010400000080000000000000820000000000008010000040010000002008008000000000860000000001000000000000c00010000400000000000000000001000000000001000030010000200020080000300100000200000800000000000102000080060000000000000020080402000020000020080000000000001000000020080004001004090400801000010040000006000008000000000000000000008080000000000000000800400000800000000012000000000004000000000040000010040004000200000000000200800000001000100000000000000000201000000000800241002000000200010100000400000000106000000c0080000000000400400100202000008040000004000000000800003000000080000002010000000503100000400000404100005000080c0006100004800000000000010408100000006000000008200000000020020000000000004008000101000400000000200000000004000000012400001000000030010000000000000008300010004000200000200000008004084040000004100000000000000400040000020000000000000820002000000000000008220000000041000020000024000100888000080000030000080000020020000000000000000201000000000488040000100000000408000400044000040080000040000000000000000000100000000000000460008000000000200281000000000000a40010008000400000400000000004000042220008012900008005002000000000000000482000000000400200020100000040008084400000000010090001400000006000000220840000082000800000000200100000200048000100280040020000002000004000000000000800000000800100000000080000410000000000080000000000000000100040000010100000020040000000000000000000400000001000400080600400000018240a00000004040000010020000008000000004200000000000000824100000000100010100403000002000040000000000002104000000000062000100000000000001000000000800000040410000082020000000010008c00040000041000100100000100041000000000000000800000000e0000000001000000008010000000200020000040000024000000000000300000400000000000018000000000000000000000008000040140004c00000000000000000200000000000000001008041004000220002000000000080000200000010000000000008080000040201000000000000800008100000040000000000001002004440000020000010100000080002008000010040000001000000000000021000000200200080000400004010400000000008000000080002000804001182008018000000080000000000000000000402400040000000000000100002010000060003020000000020000008000200002400020100802000004008100000000000020002000000084080020000000010000001108002000000004000c08000000800000000040000000002080100000000040220000040202000000000000000004000000001200180068000000008000800000000000800000020000000000000210000000000000000004008000000000010400000000002142000000080000000100000000020000000000000000400020000000071000000201000484000180000010800000000000000100010000000000000040100002000008100000000000000000000800000000002000000000004020040008000000000800000000200000000000000400100000008000000000b0041000010000000000000800008200000000000000000400000000000109000000a0008020000000000c0000000000000100000000000020000400000000000000000000404000000100001010001000000000000000200000000000000800000000200102002000000002000010000480000010000010000400000000200000001000000000080806000004000000800005000000000000000040000000000000002000400000000000001000000000000204010800040000000000480000d000000002000000000000400020008020000000081000080000080200210000011480000000004204000000004a018100000501001020000102000000600001020000000000000000401000081020088004010000000200800040000040000000200002080000000000000000000000000440000010000000002000000000000000000000000240080000c00001002000002000000001a000000001000300000000001804000000000400000000001000240000000020000000000000000000c0000000040000300000820080060000000001200000000000044020004004000800000000800420000000000001000000000008200a010001008000010001402000000000001008000000000008802000004000100000280410000000000002000000400000008000e200000800800180000000400000000200001000010000000240000300000000000000000040000000000000800000000000100000006000080000000008000202000008000040000000428203000000080000080000010000404000020000002010000000000012000020010000040101000000408200000000000000a0000021000010000c00000800000800000002001000000000c000000800000400000200000000000000a2002280000000000000020400000000000002000040420000000800244200108000000120001400010020000080011400000500008804002000000020800000800004000000000280000002100000800000400000100200311000000000002200000000800008000000000400020000000080000000004000a00800100000080000001000000010800000010100c80000100200000018010880000000000010a00040000001442400000000000c000004000000000008001400000000404004000000000000900002100000000000000202000244000008000000003000000400000400000200000001000000002000000804000200040200000000000040000002008000000000000000800000100010140000000008400c000200000004820000801000008240100000000001000000000000000000000010000000400004800000000000402000000004000400c08000000000030000000100000200000020028400000080000000000801000000040000080000000000000000020004000000000000010000000000002000002000000000110000800400000000002000000004000400000000001000000000200000000100000200001001022000000600200000000000001800000020080000000200000000000000000000004000000004000001001000190000004000100050000800004c0800000800008000400000000800200a00080628000000000440000040000000100080100000000000320040000000000008000000000000020000000000000800008080000000000200000000c00000080080004010000000000000202400000000000001940000000000000000000100001000000080100020000000000100000480000080008630220000000000060000040000000000000900040000001120400020010000003000000040800000000008000000004000000000000000000000000000000400000040000000000000000000000000040001000000000100010000000000001000000000002040000019020000046080000000000000000000000084000600000000085010000c00000000000000000040000000000000402404200000040002000800608080008100001802001200000300010080000002000000000020000000000000000000200000004010000000420001000008000001000010000000001000000000001028009000000200000020000000c000040020001000000000050a000000000800420040000000000000000008002000000000402000080000000000001200000000000040800001200000000000000300000000000200800000002000180000040000000000202000100000000000000000100000000000000400080020000080000000080000000020010000040000410000100040000000000000000000080400000000020000000010000000200000080040400002000000000100000000000000000000800000000000080000000004004800000010004100000000020000200000000080010440040040000000100000009000025200000000040000001008020000000400030000000002000000020002000000000004008000200000001000000000080000000200000204800000001000000000000000004000012000000002000000100000000000002010000000000200440000000000000000100000010000000402004000000400020000000010100000200418000100000000000000201020000000008804020080024100800000000400000000000000000000001008000000000010000000010000040000004000008000000000040000800000000000002000000016000400000000000010048000000000000000000000000010000020400000000000000000010004000000000000010400004000002000000000000080000200000000000000000000000000001004000000401000080000100000000000000000000000800000800000003000800000000000000000000000000000100800000100000400000000800001010000c000002000001001000000800000000000002084100000002400000840000000000000002800000000000042200000000400400000008000000000002212008000000008000940010000200a08218000000040000800000001000100000040006000400040003810000040000002090010200000000000000800000201040100120001804001104090006800000010020c80004220400000000101080100000000000200000020200000000000000000000000001200000000000100000400000000000001000000000000000210000000000000000010000000000000000000000000000000000000000000140020200000000000000100000000000010004002000000000000000800000800011000000000000400000000000000180000000000004100c00002002000000040200000000000080100000000000000000008080000800000040200000020000040200000100000000000004000000410000000000a00000000040020000000000000800000001002100000000108400000010000000000100012000000000180000002000080080200080008000000400200000000000040000000000000000000000040002400000040100108010004020000000040000000000410000001000000000000000000000200000000000000000002000000000010000000000080000000000000000000000000000000005002000000040004000000000002800000100000001000100000001002001000000000000005000008000000800008000000008020400080000000000100000000000000000000000000004008000000000200a800200100008000408200001400042000000000000000800500040200000180000144300001400000400000080000600000100000088000000000000200021000840040000180010008000050000000000008000400000000000800000000000100000000001080080000108000000081a00110000000000000000000000000010040020082008000040000140010080000000100008212001020000048110208400080028020000000204020080002000804010000400000000010000000000000204000010000010000001000002000000004080008002400800000000000020000000020000000004000000000000000040000000002000000000000001000010000800000000000000000000008000000000000020210000800000100000020000000001000800002000000000000000020100008000040000400000000000080000040000000000000000800088008000000200000400000000100000000000000000002200000058000004000000000000010000004100002020010000044004000100000010000000004200000800000000000000008000000100210410000000000000000110000000400000000000001024000010000208010000000040022000100000004000120000008002014001000000000040004000200208000820014000001008000000001404100000000004000102000600800000400002000000801000008000002000041008000400000400000000048000004020001000000000000000008000000000000000000800080400000008000800000000001000c000000000200000400000000000000001100000000000840000008021802008000420000000000004000000002800000000000002000001000000600000000000100000000000010000080900000000000000000800020000800002000000000080420040000000000000000000000000000000000000020800010244010000000000000000000420208000000000084100000000200000000000000000200020000010000080000100000000000100000000000004000000000004000000000000400004000020000000000000004000401000000000000080000000800000000020011020000000000044000100000008002000004000000480040000000001080008204000200000000000000080000001008000008080010001000000400000000240001000000009000202000000000000008088000800000000000002020180000100400800080001080002040000004000400000000000100100000100010000080021420080000800080000000000000000000010000800000008004000000e045200000000408040000400021040000000001000004000020000100000000080000080020010000418000010000000460000000000008000400000000000040002080000000100084000400020400000000400000000000000000040000012000000000042000000000000108004000000021200000000000000000000000000008000000400004000000000000000000000000000000000000000000000000008000000000000000080000000000000001000000400800000000018000000000010000000000000000002080000000000000201000020000000000000c08220100000000020000000000004400000000800004000004402000002000000400000000000000000000020000000000000000000000009020010000010100000000000004000200050200000c000000009000000000000000080022000002000000000001000002000400080000000000000000000000824000000000000000000800000500402012000000008000411000000000000000000004400000080000000400000000008000000008000000000c000000004000200000400100000000001000000100008208000020000000000000000040020004000000000004201000000000000000000000000008000800000001000000010000000000000010080040008000000000004000001000000010002000000002002000001000000000000000001002000000000000000200000040001000000002800004000000002000900000020400002004000000000000012100000100020000000000004200008000000000002000000080000000010040002004000008000002400000000000008010008000001000000400800000000040040000000000000000000000000000000000000000200500000000000809040100000100200002000000800080008008000000000000000002000100180000400000000000000000000000004080000000000008100800000000000000000900008000800000000020000010040000082000000000000080140000000000000000000001000000080000200000000000101000000104010000088000000000001000000000020000000200000200000000001010000000100000040800001000200000000140100008000000000400c000001001801020000400000004040000000202001080000000a00000000000100001000080200024000000400800040000000100840000000000000000004000000000082000002300000028000000800001000000100801800000200400000000000001000000000000601000004004000002400800000000001000010800100a00010000000100000000088000400000000200180000010060004000000000000000001000100000001000000000100000000000020001000000000088020100800000010000002000000000000c0020200000001100000000080080020040000000000000802000000000000000000000080000000004100200008000000040000000002008000008000000000000000000000000000880200402000020000000000000000000000800000000080000000020000804000000000000000000000040000008100000000000c000040000000040000000000000000040010000000000000000000000004000040000000000004800400800000008000000000001020000080000004000000002000100000000000000000028000000010040000080000000400004000000000000000000004000800000020419040000000000020000001000004000600000000000000100000004808010000000000220002000000004400004c004400000002000000000000000000000001000000000000004010000000000800c000000000040100000000040200000000020004000000001000002040080000020000000200000000000000000010000800001000a6001004000000a2000000000006000000002000001000000000080000000000080000002a0000000000000000010000800000000080000000400000010400000000080044000002000000800010000000004004100081000008000400004000120000000800004000008100080000000020040080000084000100020001000020021000002002000000001000004000041000000800200100000000000820000200000000088000001200080000200000000100000000100000600000000000080000000000040000001010000000000000004000000480000000000000000000000020000000000000080810000010010001800000000080000000000000000000000000004000400000001002001000100004000204002000000000000000000000000200020002004008800008001400008000088101000004000020010042000000000000000401000000200001000000000c002004000201040000002200000000000000000401000010001000400000000010001000010010040010010000001000000080880004000100c00040002000001008100000000200020000000000004020000000001000000001000400000000004000100008000808000404090000000080002040000000002028000002000000100000400100000004001020080000800000008000400000080000000040000000020004000000000000000000000000000080000000000000020000400000000080000000000010000000000000200000004000000000040018000000000402000001000080000000000000000000000020000000088000000000001000010000000004040400800000080000000000000020000000000000000008000080008000000000000000008010000010000000000008020000000000010000008440000000400400000000000000000008009400000001000008000000020008000040010000000000040000000100210000000000004000200000400011000000000002000020003000000100004000008000c00040000000080000000000010008012001008040000040104000000008000c0000000040000000000000000004000000000000008000000000000020000000000004000000028000000000000000000000800000040000004000100000000000010020800000000004020000010080800080000080000008000000000c0000800000080000020000000000000000000840420000000000200000000004400000000000002000000000000000001000000000000000000400200000000040000020080100000000008400000000000030000800000010004002000000000000000004080000002100000000000000000000100050000000000000000000000000000011000000000000000000404000088200000000000100000000000001004200000000000004000048000102040000000010008000000000200000000000800000400440828000000010000080000080000050000000008040000400000000000001200000800000210108012000000000000000000000000000000000000000010000000000002000000000000000024000000020004110001000200000000000000100000000080000010040000040000000200000200000002044000020200000000400000000000100000010200002000100000000000000080000000000000040000000000000000200000000000000800000000000001008804080000000000000008000040000000000400000000000000010014100000400000014002000202402080000000000004000000000008000000000801020000200201004001040000004000008100400200000020000000400000000000001000000000000200000020000020000000000400000000e00000020000000000000004020000000000800000008000100100000000000045000000000020002000080002000008000000000181000000002000200000008000041000000000000000000000000000000040000000000000000000000048000005000000000040001000200008002400000000000000000000000014000000000000000000000000000000010400022000000000000000004000000000000000020000082000080000000000400800000000080040000000000000101000002001000000000080004080020000022800000800400020000800a00000000000000000000000000800000000800000400000102020000000002000000000000008000000100008000020000002000000000000008000000140000000040000008200000000000200000000000000200040000000000000000000000000000010000000040204010000010000000000080200000000000000122000800000000000000008000000000000040000000480000000000002000002000000001000000000004000000000080000000000000080000000010018060000000100000000012000004000800001000000001000004040000000800000000000000000000000202000000000000400000002000000008000008000000800001000000100000004000000600000001000080000018000000000000002000008002000030480000000000a00800000000000002001000000000400000010040000000000880000000000800000000000000000004000200000008002000800200020000100020006000004000000000000000000000000080400000200002000000084800000000000000000004000000401200000000000000000041100100408028000001001010000200000200020000000000000000000001000000000000000020002000100000010000000400100000080081000800040008000002024100000002400000060200080000080230000a0300000000000000000020000000004200001000000000000004004000080020c000008002000080000000400000000000001000000004000800000000000000000044000000000000100000800840000004000800400000000050001000000000020200010400100000000000800000208000000001000000000008000010080000040000040000000001008000000000000200000000040000001000000000000000000090082000080000000000000000002000000000000000000800000000000000000000200000040000000000000400000000010000000000000000100200200000000000002000200000008001000000000100000040000000000a000004000000000080000000000040000000000000000000400000000000002100000000000008000000000801002000000000c00210040000000000800000000000100000000480400000000000000000000000004200000000080011020000000000200010804000000c00000000000100000000440020000000000000200000810400000001080003000200000001200801000100000000100088000004010000208000000000040000402020080040800000000080000000000000300100128000040060000000010020080800000440000002008008000000000028000002000000000000010100000004490000000000000000002000404000000010000810000000000002080200000000000000800004000200100800010000800040000000100800000800000000000000000080420000000000000004000400000000200000000020000008000000050000000000008000000000208000000440000000280010040400000000080000000000090000001000000000000000000000000000000000000002000008000000000000000000000400000000000000000040000000000000020000000040000000000000000400001000000000000000000000000000000000000000000000000001100100000200000000000020002040082000000000000000000004000004000000200000000002000080000000000000000800400000000004000000000004000012000000000000000140000040014000400020800000800000000880008000000020000020280000000006000200400004000050000000000000080000000000000000000000080000000008000080008000020000800024000000020004000800000051004000001000100000000000020000244004000004400402008000000a000000000000020000000000006000028000000001000080000000001010000000000004000000000000c00004000000000000014000020000002000000000000000100000000000000080000000000000000000000000000040000000000000000000000040000000000010040000000000000400000000000004000000000000005000280000000000000000880000000000000000000140000000000000000000000000008000000000000004000000401000000000200000048a000000000018000400400000400000000000008000100000080000000001000004001000004000000040000000000000000000000100000900400a00000200000022000000000000400040000600000000000000000000000000002008008000000000002080000000000000000000002008080020000200090000002004000000000000001000400400000000008020040011000000000000000c000002000000000c000020000000200000080000000000018000000002000010200100000000440000004002008402002000000004000100010200010000000001006000000000400000000009001000000000004000000000200800000000040800000200000000000000000d000000000000000001044000000400286010000000000802000000004000000000000061020002060000000100020000000000000820000000000008080000000000000000000000080040000000000000004000002000084000000400000010010000000002000020000000000000000000004000004000200020000000000100000000000010000000000000000000000400010000000000001000000000400000000040200000000000000000800000000000000000000240000000000020000010000000401000000010000000000004000000000000040000000000000000100000002040002400000000000001000800300000000000100000040000000000080000000400000000081000000000200000000000000000000000000080204000000000000000004880000000000000000150000040000000040004000000000120000040000020000008004000100000000000000001006000000008000000400100040000020000000000200000000c0440000000000080000000000000020000021804000210000004000020001000800000080200004000010000060000000148000200000000001800000000000010000022010000008000008040180000001200000040000400020200000000020004100000020000020040000000100c8000040000841004000000028020001000001000000000008004008000000000c00000000000000200040800000000000000000000010004080000000000010001500020102000000410000400000020000080000001000080000000401000080000400000800000000000010080000400000000000000000000100010104000000040000000000000000000000010000000000008000010008000000002000001001000020000000000000400100000000000000000008001004000000000000000100000220000000000000400800002000000800000000000012000020000000010000000200000060000000080008000000000000002000080000000000000010000000010140008000000000000800200000000000000800000000004000000008000000020800022000000000004000000500100080000000100000000008000000000000000200000082010800000000020000100000100800000000080010000000020000040000000000004110000000040020040000000000048000000040000000100002000000008000008000000000001008000000000000400020000000000000001004000004008000030108a00000082000002000000008400201000000000200000000001000000000004000080010804800000002100000000010000400000000000080000000002000200000000000000004000000000000000000000000400100000000080000001000008000000000000000000000000000000000000040000000000800800600010000000401000000000000000000000000000080000000000000080000000000002000000200000000000000002000010040000002800000000000000050000002000000000100003000000001000000000000010008008000020000000000000280100001020010000082024000100000000c0000020000000000000010000008400080040000080000008000000000040000040000000000040000000000000000400000000000000000000000021010000000000000000204000000000000000000000000000000008800000000001100c00000000000440000020004000000000000000000100420000000000400002800022001000000000000200c00000020000000010000000000000140000000000008000104000008000000000000000002000000000000000010000000000000000000000020000000020004000006000000100000000000000000800010000000000000000000004400000100000000000000000000008000200040200040000000400000008004000000000000020080000010008000000001002000000800200010000000000011000800010000000000012000000002040060010000000000a00000000000000400000002000000000020000021000001000000080100000000030000400000000000080001000000001000000000002000000000000000000002000000000020000000000000000000000000000004400000000000000000000000080000000000000000000000000000000000000000100002000000101800010102000000000000008000000000000000410000000080010000000000800000000000000400000000000020002a0000000000000088000008000050000400020001000000200000000000020800000800000000000000000000000000400000008008000002000000000000000000100000000080000000000000002000400000000000000000000000000000000000200800002201000420102200000000000000800000000002100000040000200000000000000005004000001010000000000000000000000000000000000001020000000000000000040000000001080000000000000000000000000000000000000000000000000000000000000000044000000000100c00000080000000000000000040000000028000010020000000009000010000000000002000900020000000000000800120000008000400004000000000020000000000000000000000000000000800000001080000000002080010000000000000040000000000008000220000000800000000000000000000000000000000000004004000000004420040100000000000100001400000010000000042000002000000000000008000008000001000000000000000000020000000000000c00200010000040000080000000800000000000000000040000000000100400040000000000002000000000000000000000000080081000000000400000000000080000000000040020001000000000000000000000104000000000000000000400000000020080000000000000880000000000000000000004000044000180000000002020010040000000000000000000000000000000000002000400000000000208040000000000020000000000004000000082000020a00000020000100800000001000100000001000000000000000000000010000000000000210020000002000000000000000000000000000400000000000000000001200000000000000100000001000880000000000000000000080000000000000120400000200000000000040020000400140140000092020020044800010000000100000040001000400008000000080000000000000000001040010080000000000000000001004002004000000010000000000002800002000400000000000000000080084000008040000800000000000000000000000000000001000000000010040800000000000020200000000400000102000000000000800010020000000820000000000000000080000000000000000000000000400000000000480400000000400000041002000000000000000800000000000000020000004000000000400000000101000000000001002000000000000000000040008040000290200000000000800000000000102000000880080000000080000c00000100000000000010400000000000080000001000000000082000000080000000100000000101000000000080000216040000400000000000000000000800000002000110000000000100000001000000000080000000000000001000000000008020000000000420000000000004000000000000000000480000000000198040400000000040000400000008000000100102040000000000000002001000000000600000000000000000400000000000000000c08000000000000000000010000000000001000002000000000000000a0040800400000080010040000010000008000000000000004000200000204000000002010000001001000000000000000000040000090000000000000000000000000800000000000000008000000020000000440000080004000000090000002000100000000000000000000004000080000000000308002000000000000800004000008000000000000000080300000000000000000000000000400000000000000040082004000000000000000000000000100000000020000000000000000000400000000000100000000000000200000080000000000000000600000000000040000000000100400000000000000100000090000200001000000220080000000000800000000000000000000000040001000000200100000000000020000001000000000080000002000000010000002020000004000000000002000000000000000410000000001400000020200a200000000400001000000020800001000000800000000000000000080000000004001000000000000400000000400541000000020001200200000001200000000000000000000808080000000404000000000000000000000000020000800000082000004002000000100010000000000002000001000000004000000c00000c0002400000000000000000000000000001000008000000000000000000001080000000000004000840090000802000400000020400000000000000002000000000000000000000000000000010000000000000000400010000000000800002000000000000200000000000000000000000002000000002000000000000000000048000000002001000000100000000040001000010000040000000002000000000200000000000000011000000000000000000000000000000080000200000010008000000000000000000000000008000000000000000000000000000004000200000400000001000040000000000001000000000000000000000080000200000000000000000100000000000202000000080000000000000000100000000040000000000000000000004008000000000000000020000000000800000000000000000005040000000020000000000000100000000000000000000000010008000800000800000042a000000101004000002000400031000000001000400000000600000000002000000000a000000020010000000000001000000000002080000000020008000000000001000000000000000000002000400000002000000000000000000008080002040000080080000000000000000000010000000808000020000000001000000000000000000000002000000000000000000000000000010000001000010000100000000001000010000010004000000000000a100284000000020800000000080000170000018000200010040010000000000020000000101000000000400010000000000008040000000880008000000000000000000000000002000000040000000000000004002000000100080000080000010000000000008000002000000010000100100000020001002000000080000000488200000000000010002004000000000000000001000080000009004000404000000800000000000000000000000028000001000040402000000000000000000008086006000400004000000040004800000400000002000000000800400000000002000001000000000020808800000000000000000000000280004000020002800000101000100400000000040010000000001002000400000000001000000080800004000002202000800000040480000004000600100010001008800000000010301000002100000004080000408000801200000000000400200000010080000000000000200000000000040000508000000000000400800000000080001000400000000000000000000000000020000000000000010000001000010000000100000800200000008002001000000100000000002000000400000040080000000000100400000000000080000000000801000001800000004000400000000a0008000000000000000000000040020400000001000000000402000000000000000000000000004000008004000000000080000000000000000000000008000000000002000c00000000008000040000401000000100000000080020000000000004000000008001000000400000020000000000000000100008000000000000000000118800800000024002000000000000008000000000010200000000000000000001000200200000100000040002100000000000000000000200600100000000000000000040010000000040000020000000400004000004000200001000000002000100000080002000010000000002008008000000000006084000000000000000020000000400500000800008000010000000000000800000000000020080000000000200008000002000800000000000100000000002000000140000000028000500000000000020000000414001000000084000000100000020040200280040400200000a000000400001c0000000000000000410000000000000002000000000000000000002000000008000000000000004001000000000000000002000000000000800088000000000000881000000200000000012000000008004000080000024080010000100020028000040000000000000100000000000000000000040008000008000000020000000000004000000000000000000000200800000400000000020140800002000000000002008000000000042080000200804000002100000200000000001000004000080000a000100400000000020001404000000098200800008010000000020020000000a00004000000004200000000400040802000000000100011800401000000940000000000008000000000000000000000000000080000000002000000000000800000000000000000000000000800040c0100000000000000081000002000000000000000000000000008000000000000000000000000100002000000000000800000000000000000401000000000044000000002000001000000000000000000000000006000000000004000000800000000000000000000000200000000000000000800000400010040000000000000000080000000000000000000010001400000000000001000080100400a0000000020500018000000000a08004001001200000000000002041080080000000000000000400000400000000010000900008001000000000040000000000200100800000000020000040000000004000100400000810050001000002000000800000000000100800000000040020050000200020000008000001880000800200110080000000000000400000000101000040000020400000000000080000000000000000100020200100000000000000900000001001000800240000000002004000008100000000000000400600010000080000000000400004000020000100100041000080020000120800000800050400000000000090040008000000000000040000008000610100000000000020000000000000004000000050000010080000001002800000080000000000000020000000000000000000410040160000400000102400000004020004002400000108000000004000000080000000020000200000280000040000000000000000001002008000000000818400000000001040210000000000420002080000000000000000000000800004004000000000001000010200000000000010000041000001000c0000000040000100000000000800400020000002004220000000400044000000000000100004008000020000000000000000000600000000000080000000000000040800000200000000000000000006002000000200000000c00080020000000000008000000800800002040040000008000000000000008000001004000000000000000401000000020001000000000080200000000011800000000000002800000100000400011000000000000000000000000009800000000000000400000000000000000000000000000000000000000800000000000002000002040002404000000000000020100500040000000010400000000000080000000000000000008000000000000000000000010200000000000040001004800000100000000000000080004000000000000000000000000004800000000000002800000200000000000000000000100010000000000008004000000000000008000000000002000000000000000000000100000000000000000000081000000020000000011000000041000008020000000000000000200000002000200031800000000001000000000000000000003000000000040000000000800000000081000000000000000000000000000000000021000020000000080002000002010000000000000040000000000080000000010488002000000000000080040010000000400000000000000200000000000000000000000000001004000440001000004000002000000000000400000000000000000000000000000000000020004800000000100000000100080000000001020000000000000400000000000400000020010000601400000020040000000084000000000000040000080000014008000000000040020000800048044000000000000100000000000020000000000020000000000000000000000000001000000000000000000000482000000000000000000000000000008000000000404800410021000000008000010000800000010000004000000000200000000008001000000000220000000000004002000000180000000000000020000000020000000000080000000000002400001000000000080008000000000001000002000000010000000220000400000000000000000020200000400000000000000000400008100000000240000600000100000180000002000010400000040080080008020000008004000000000080000000000000000000000000004200004000020000000810824000004002408000000000000000000000000000000000000000000800000004000000001000000008000000000000000000000020000000400000040020001000000000018260000000000004001004000000000008100000000000200000010000000100000000001000000000000400000000200000000900000000100000020000000000800000000000002000000000000400000840000000000000180000000042800c000000000000a0000000000200000000020000000000002002a402002100000000000400400000000049000000000c10100000000000000000000000000000000200004000000000800000010000100000000000001000000000000000000000000040000000020084400000000018000000000020000000001000001000010000002002000000012001008000000000000000000208000002000000000000200000000000000000208100080000000010100000000008000404420010000082000040000000000000000000020002000000000000006000000008002000008800c0000010400000000000000000081000000000000140440000200000001000000200600200000010c000400000081000001024000011000200000000001004402200000000000000000040000008400000100000000000020000000020000000000002000800020000000000000200010000008024000000000080440100000000000000000000080001002000000c000020114000000002080800000100018002000000101000c000000000000000a26000000004002000000000000c0000000000000400400000000001000080000400200000001000000000000810000001200400000000000000140200000200000120000000000020000000002102000100000040c00000000900180000020002002400000020001080000000080000120800010000000080000040020010000000400100000000000040000042040008000000400000020000000000008000000000010000000000000000000000004000000000040000004800040400000000000800000000000000400000800000000000100000000002000000000000100000010000100080000000004000000000000000040000010144000200004000400000000010001000800000000000005048000000004400000000000080000200000000000000000200000000200000000041002000010000100000100800000000000cc0140000000080020400000008000088000004040000000000000000000020000000001008082000000000010008000000000000000400100400000000000800000000000000000000000000000000000000000000000000000004000400000000000280100080000001000000000000000000004000000020000000000000000002000000000800800000080200000000020040000000000000000000000100000002000000000000000000001800000000000000400001000000080000000008000200000040000040000000000000000000000000000000100810000000000000000000080000000000010000400000802000000000000801000000000001000000400000000000000000000000404800000020000000000100000800000000000000000002000000000000000008004008000000200000000000800000004000000000020000000800000000000000800000100040010800000000000000000048000000000000100840000000000080001000400010200008001000048000000200000080000000000000200000000000040000004000004000240010000000004002000000000000000000000000080000004000000040000002000000000000000000000000000000000000200000000000000000000000000000200000400000000200000400000080001040000008000000000000000002000008000001000000000480000100000000000020000000000000000000000000000112000000400020000008000000002000000004000002000000020000008000000000000420000002000044000000000000000000000000000000000000000400020000000000000001000000000000000000008000000008000800081000800000000004000040000000000000000000200000000000000080100000800040000000000004000000000000000000200810000000000000001c00000000000101000000000000a2000000000000800000000000002000000000000400000000000004000000000000000008800000000008000000000000000000000000000080000000000002000008000000000020000000000000000100000000040000000400000010000000000000000000100000200400000000040000001000000400120000000000000000000000000400002000000200000c002000020040001000000000000088000000000080000400005000040010000000000800000002000000000000000000000a004000040024000020000000000004000000000020000000000004020004008000100000010000800000000080620000008010040000000000002000000000000008000000000001000008001000000000000002800000020000041010220100000000000000000800010000100000800000010040000200010004000000100800080000000000000000000000000000000004000008000000000100000000000010000000002000010000000000000000020000000000000000000000000000000000000000000020000020000000080002000000000800c00000000040400008000008000101000000000000100004000080010000040000000000000000040020000000200000000000008002600000000000000000008000000008000000000001000000000400000000a00000000000000006001000000000010000001000002000102000001202000000400000040004000080000000000000000104000080000010000020200200000000040000800000400100100000000000000000000000202004004000000001000002000200040000020010200000000400010000000000010000100080000002400000000000000000002000300000000000040800a20000000100000000400000200000000000000020000002100000000000400000000000000000600088000000020000000000000080100000040000200000004100040000000001000000802000000000000008000000000000000000001000000000020000000000000000000400000000000000140004000200000000010000800000000000000000800000000000000018000000002000000000000000021800000000008000000200010000000000000000000200002010000000000000000000000000000000400000080008002200200800008020000000008040018010000000000000004000200008000040020000000000000002000008000002000000000400400000004000000000000000000000001004000100000005000000000000910048000000000000020000000000000001000000000000002000044000000200004000000000000004000008000000010000002011000000000000004002040084004800408008440001001001000012080000000000000000000022000018000004000010000000000000000008000001000000000000000010000000000100008124000000080000000000100080000002000010000000000004012000200000000000000000040000000000001000080000000004002000000000800008001000000001000000000000011400000000200000000000000000004000000010000500000000001000200200000000000000000000001000000200000090000000000000000000000000000010000000004400010000000000000000010000600240000000001000000200000400000000000000000000080400000008000000000080000000000400001800040004008000000040400000800100101000000080022000800000002004000400000000100000040108180000000000840100000000000140000400000020000080000000000040208000000000040310000000000030080000000000002080000000000000000000000200800000000000600010000000000200020020000000000020000000000000000001000104200400000800400001000000080000000000008000000020000000000100080040000402010000000008000000000000000000008020000000000040200000400208100000c0000002000040000820200001040000000100004000000810000804200100000100000000000000000000000408000000000180000000000000000001080080000000000280000080008040000000000000000000c00000000020080000000010040000005000000108100000000020000000010000100000000000408204001000001020000000000044400000000008000000000000020001100000004800000400000400000080000000000080040000000100000000010000000000400000100000000010000000000080200000002000000000080000004080000000000000004001000002000400000200081000000000000000001000000000000000500002000000200000000000000800008000000100000800040002600200060000000000800200000000100000000000000000000080000000000000000000000000000840000000001000000000000000000000000000000000000400000080000000000000100000000c0000000200008000000000000000000000108000000000008000100000002000100000200000000000000000010000000000100000000002004000000000000100800000000000000000200000000400000000000080000000000000200000000000000020020000000000000000000040400004000080000020001000000002000000000000000000080000000001000000202000000800000000000800000000008080000040000000000000120810000000020108004000000000000000002000000000000000000000000000000200080000000004000220408000004040500000001000000000000100800000000000000000000000080000000100008002000000400000000400000000000000000000000040010800000000100100000000020000000002000000000000000000000000042000000000000000001000080002000020000000010a0021200600400000000000000000000000000000408000004000a80000000000000000040224000000000002400000000008000002100500000000009000600000001000080000000004000000000000000400000000000204000088004000000040020000000000000090000000040000000000000200000000000004200004000300000a0004000000000000010000000002002000000000000000010000000000400000000020000042000000000000000000400420200008001010000880020000002000004140000080000820000080000004008000000000000008000000000000000100000000000800210100000008000000000000040004008000000000080000000004106200000000010040000000000200220010020000000040000400010008000000000010000000400010008000001000000000080008200000041002000c20000000000100000008020000001000000010000040000000001004041000008004040000001000800000000000000000000104000000000000220000002090080010000201000000040000000000000000000000400400000000002404010000800000060000000080002000000000040000200410000800000800000000010180000400010810040000000000004000200000000000000800000000804100218000002000000800000000000101000000001000000000000000000004000000008000010000220000002000000008000400021000000000002000000000000000040100000002000000c042010000000802000000000000000000000000000020000000001200021100000000000084080000000410a20004000000000000208000000000000041000000000180000000000008002000000000002008000008010001004002000000044000000000080100000000200020000000004000000000005010000000042302000000010000400000000000000000000010000002000000000000202010004100000800000000010000000000800000014000010000400a010001000000000040000042000008800002000100000000002000004000000c00200010000002000802000000400000000000000100010000000000000000000000000000000000000000001040000002000001000801000080000000000200000000000004000000000030001240001010000004102000000010800102002000000000000200000001004010808000000000100020000000000086000000800000840000000040014400000000000080000010000000200000000000000000000001008000040000400040200000008020000060000020000000000004000001000000000080000000000001000800000000000000001020000802000000000008000000200000000000000400000000010000000040000000000000000000800100000000100000402000000000080000400200010000000080000000000000000200200081100000000008004080000800000800000400000000000000000000000000008000000000000900000000000800000000000000000000000000004002080000100002000000000000000000400000008000000000000140000022000004000200000000080000100000000000000220000000000400000080000000008000000041000000000000100000110000020000080040100000000008000000200000000020000001000000000000000008000080000000040001180000500000000000000000000000000000808000000002000000000000002000000400000100100000200000000000000080000000000100000000000000010000040000000000020000000000000000210001000000000000030000000024008000000000080000000400018000000000000000000000000000400000000000000000000200000000002000100000000000000000000000000200008000000000000040002000000000000000100000000000800000000040000088100000004000000000000000000100000000000000010000800044000000000000800000000000000000000000000400000000800800000000008000000000000000000000000000008200000004000000000008000000000001000000000000000000000000000000000000400000000002000000000020000000000800000000002000000000000000a000000000080000000080000120000000000400002000800008000000000001000100000020000000000020000000000200000000000040000080080000000010010000000040202040010000000108000000000100000002000000000000000000000000000000400000000000002000000004801000000000000004000081000040800000004400000100000400020000000000000000003000010000000000000004000000050000000a0000000000000000008800010000800000000000180000000008000000000000010000000208000000000000020000000008000000000000040000004000000000010000000000010800000000000000000000000002000100800200000000080000000000000020008000480001000040000000000000000000000100000000400000000000000000080000000000000000000000020100004000080800000000001000000000000000000000004100000000401000000000042000200000000000000002020000004002080000080000008800080000001000008040000000000000008000000020000800000240002000000000000000000040000000000000000000000000094000000000000000000000000000000000000000100000000800002100800000000000000040000010000000020000001000000000410000000200101000000800000200000006000211000000000000050100000000008002000000000000000000000000100000000000000400020000000080000000000000000000000000000000000000c10002000000100000000008400004000000000002000000004000400040000000040000000020800020000000000000000000200000002000000000000000000800000400000000048003008000000000200000000000004000001000000000010000002000000020000001000000000400000000080000100000400000000000000000120000000000000000000000000004000000000004000000000000000000000800008011500800000000000000800000008000800000100000001000000010000000000010000000000440040008000801000000000011a000000000000020000000400004000000000000000100000000000010000000010040000200000000800000000000800010000102000000020000000000000020000000000000000000040600000000001000000000000104000000200080802000000000000000000000800000100000000000200002000000000080200000400000000000000000000000000008000000000000000000100100010001000000000004000000000020000c0004081000004000000000000000000000001000004040000000000000000000000001000000000000400210100008000000008000000000010040000002000408000000000000000000004000100000201010000000040002000000000010000001000000020000400000000000008000002200000000800000000000120000080010008000000800240004000000108610000040000000000002000000000000000000800000010400000080000010800000200000400400040010000000000604400010000003080000000000300000000020000000000000000000000800020000200000000000040000000000400000000000000100000000000000000000008000000040002040100000000000000400082800000800300200400810000040008000020200008001000000000000000000004000000080020000000000000200000000000000000010000000000000000100000000000000000000000800000000007000000000800040000000000000000001000300000000002200000000201000000000000000000000800000000040080000000000100200010000000440000000004080000000040000000000000000000000000000004000000000000002000000000000000008004000402c00000001000000000080120000000400000020000008080000000000040200000000804020010000000000100000000c0000004000000000000010000000000022000000000000000000000000000000000000000100800000002000084008000800000000000000000000020000080020000002010200400200000000000200000000000000000001000000400000000008000000000000024088008000004000000000000000000210000020003200900000000000100000000000000000000000000000800200020008000000000002000000000000000000000002000068000008100000002000100400000000200080000000400000800000000200100016000000000000080000004000000000000200000000000000c000000000001000000002000000000000000000000000180000000000002400200000400000000000008010200000030000000000094400000400000000000040000000010004008108000010011000000000242000040000008800000000800100000000002000040008000400000002030000000040004000000000000000000001020000000000201000000000000800000000000000000000044000000000000000020010000001000000000000800008000000000012000000900020208000100080041001400084000001000002000000080000000000000024000000080008000000100001000000000000000000040000000080400000400000000000200000200000020000008000010000204000000000000000000000006004000000080008800004040000040050010000000010082000800c000102000000600400000020200000044000000802000000000104104000000000010000000000002000000000000000000000000002000400000000000001000000000100000000000820000400000004000208000000000000000001000000000200001000000000100000000000000000100040000004000000001000040000000000000004000000000000000000000000000000000000000008000010000000800020004000000000000000000000000000000000000000000000000000010000000000000000000000000180000000100010000000002000000000400000080000000000000000000000800200200000000001020000000000000000000004000002860000000000004000000001000000000000000000000000000000000000000200001000000000820000000008000000000000000000200000002000000008180000000000000000000200000040000001080000000000000000002080004000000000200080000040040000000002010000000000000000000200082800010000000010000000002000000000000000000000000100000400008000000000000000048000000000000000000000000000000000000001000000008000000000000000000000040000000000000800000000000000008000000100000004000002000000000200800000000000080000040000000c0000000000000000000102000000000000020000000440020000000000000008000000000000000100000000010000044000000000000201000800002000040100000000000000000000100000000200000010000c000081000000020004000000004000800000000000000000000000000000040000000000000900100000000020000004000000000004000000110000000008010080000080100000800800200000000000040000000004000000000000000000000000000400000400000041000000204000200000000000000000000000020010000000000000000000000000000020300020000000010000000000000000201002000000010000000000000000004000000400000000000010080008000000001000802000000800000000010000000000000200000000000000100000000400000000004010001020040000404000000000000000000000000000000004000080000240080008000000000280000080000001100010000000000000000104001040000000000000180000000000020000000000000800400000000008000000000000000001007000800000000000000080000100000000000000840000000000102000400000810014800004000000000000000000000000200400000080000400000000008000000000000220080000800004000000200040000000000000000080040000000000000101000200000000240000000000000000000000010000001000000000000000000000000000000004000000000000a0040000008400000000200040000000000000001000000000008080000000100000004800002000000004000000800000000000000004000000080002010000000048402200000400008000080000000000000800000000000480000000000000000000000000000000200100000000040010002000800000000000000000000000000000020000080004010000008a80000000410064000000000004000000001200c0002000205000000004000800000000000000000000000008000000240000000000800100000000002020000000000421000020080400000000000000800080000800000008000000000000800000008010c00200000030000100000020040000000040000000000000000000000000000000008000080000000020200240000004008040000800000002013000000000002000220000406100000000000000000000000001000000000000200000000000000100000000000010000000000000880000000000010000000080000008000000000000040000000000000000401000000830000000000000600102008000000002010000406000400000000000008800000100400420000000640004000000080000000000000808001000010000000000000020000200008002200040800000000000100080000104060000000000188000000000200000000000000000000400000000000000000000041040804000800000000000000000000000000000000000000000000000000100000004080000000000400c000000000000000000000000040000c0000000000000000000000800000800000000000000000000000000000000000001000000000000000000004000000000000000000002100000800000020000000080000000000000000008000008000000000000000020000000001000000000000000000000000000000800010004000400000200000002000000400000000010000000000000800000040100080000100400000000020490010008000080000000008080000000400000000000000022000010000000000000000000000904080008800000010000000000003000000010000004000100008000800000002000000000000000000010000020000000000100080000000000000200000000000040000001000000000020000000010010000000000000000202000000000000000000008040010006010000012040000000000088100000000000000000000800000080009100001000000004000000000008800000000200000000010000800000020010000000000800100000000000000000008030000000004010000000000000000000000000000000000000000000800000010000000000000000000000000000000800000000000000000000000000040000000008000000000120000240100000000800000000000000810000000000000000020000008000200020000000000200000000000000008004001000001000200630000000000000000010000c0000000800008000020000000000000000000000000220000800008000001000004000000011008000000000042000000000008800000000200000008002000000402100008000000000011400080000000000000008000400000400000010000000000000010000000000000000400000000404000000200020080000000800000048000100000000220000000000204000008002000000000001100000000000000000000000080000000000800000400000180000000000000001000000000000040000000000040000020000000000002000000000400000000000400000410000000000000030000000000000000000000000080000000024000000000000000000001000000000810010041000080040000000080000100000004000020000000080040000000808000000010000040000000000100000000000040020002000000000000008000008000080000000022000010000004000000000000400001000000800000000000002200000010000000200801000000000000000040000000000000000800080000001000200204020000000000000000000000000000000000000000000000004100040000000004400000000000090000000000000000100000000000000001000000000000000000020040040080240000000008000000080000000000000000000000000000000000000001080000000000000000000000004009000400000000000100000000048c0410080000080200000000000040000000000000000000000000000014000000200008000000080002000000000200000000000002010000400000000000000000000000000000000040010000208000001000400000080004000000080000801020000008000000000000000000000000000000000800010080000200000000000000200000004000000000004000000000000000000000000000000000008200c00000000000000090000000000000000002004100300000100000000100008000000000400004000000000002000000000200000080000000000000200080020000040000000000000000000000000000040000000000000020000000000000002000004000000000022000000000000000000800000000000020800000000000000000080000000000000410000000080000000000000000100000000000000080008080002400000080002000004000008020080000000100000004000000001008400000000000001204900000000000000000000000000200000400100000000000000000a00001000200202010008000000480100000000008000420000010000081000000800020000000000000000000000010000400000004000000400000000000000000000000000000001080000400000000000000100104008000000080000000000010000000240001000000000100008000800020100000202002000800000000000008010000000000000000000281000080000000001000000003200004000000200080802000001000000000000080000000000000000c000400100000020400000000004000000000000000000040000000000040200008000004000800000000000100000000000000000020000200004040000020001000000000000200800000000080800000000008000000000000000002000010000020000800000000000000000200004000000000000010000000000002020000000000201000200000000000000040000000a020000000200000800000000000000010000100000000000000000000100000000000000000100000000000000000000000000001000000000000002000000002000000000402000800000000200040000000020001800000000000000000220010000000004000000100201000200000c0000000010108042000000000000000000000000002080c002100000020000000600000000000080000400000024000000010000000000000004080000020010000000000000200c000020000008000000080001000020030008000000000400000000000025000800001000200010000000001000000000000000280000400082040820000000040100000000400000400001000000000040008000080000900000080040020000000000000800000008000000000000020200000020004000000880000000000000000000000100000000000014000000000003000000004040008001000020001000028000000000022800040000000008000000000001000000010000002000000040000020000008020000000001000000000000000000000000000000200000400000000000000000000000000000000004000000000400000001000000200080000000800001000020000110000000200000180004008000004000002000000100010000001000200000402000000000000000000000004000000000000000000000080000000002000000000100040000001000000400000000000000003140400000000020100000004000020000000000000000000000000000000204000000010820808000000054100000001008000000000002000000000000001000400000000000001000000002040300000000008000000000020000800020000000002000000000100400000000000000000000004000000000000000000000010400000000000000010000000000400000004000000000000040002000100000000082004000000000000000020000000000000000000200000000000000080000020000000000800000000000010000000000020100000000000000000000000840000000800000000028000000000040200001000400000000000000010000000001000000100003000040040000000000000000000800002000000000000000000000000000000000000000000000200000000020000040000000000000000004000000000000000000000000000802000000000001800000010000000010080000000000800000002040000000000000000000000000000100000800000400000100040000011000000200000000000000000000800000200400004000000000000001000000000040008c008000800000000008000000000000000000000000000000000002000000000000000100080040000480000000000000040000502000800000000000000080040001000000000000000000000210000200000000000010802000000400140000100000800002100000000000000000000200008400000000044020000002004004001080000000000044000008010000800000800000000001000010000000000020000000020000000a400010800000000000102000000000000020000000000000000080000000000000080000000020000000020000800000100200000100000000000010000000004000000000000000020010040000000000000000000000000100000020000000000000000010000000000001040040004000008000200000000000000000000000020040020000010140000000000000000002000000010000000000000000000000000000000000200000000802001000800000000000000002000000100100000010000000000000100008000020000000000000000000000400200800000000000000008028000000000000800000000008000000400000000004000000100000000000000000040000140101080020000001800000000204000400000000080000010000000002000240000000000400100080000009020000000000200000000040010080000008000100404200000000000000280000080000000000000000004000000000000400000000000040210000008800000000004000000000000000000000809000004000000208000000002000020008000000004400000001000080028080000000000000000000000000000080000000000040000002000000005000400000000000000000400000044000000000004100000a0000002008000400000001100000100200000000004000020000000410000000000000240020000002008000408000000000000000000000020000000001000000000000011000000800000000000800000000000000000002000000100210000000800000002000002000000000808400100000000000000000000000020000000000040000000000000004000000000000008000002000000000000000010001000000010000000000080000000800000000000008000000001000000000400010008004000100410200000000000000000000000000000020000008000010000010000000002000000002400810001000000000000000000060080020000000000000008001000000000040000020200000000000000000000000208000000008000000000004000000a0100001000000000400000400000000002001080000000000200000044010000800000002000140000400100000004000800000800800000000000400000000000000080001200000000000000800000000400300008000001000000004000200004000000000000040000000020000000002000008100000200000000000000000000100000000000050040000000000000000000000200022000000000000000000000000010040000000420000008000a4000010008000000800001000000408000000000012500000002000001000000040000000000080000000000000000000001480000000000000a010000000000c20000401000004000201000000000000200000000010000000040000000000000001000020000000000000008002200000000001000002000000000000000000001400000000000440001000000000000004000000200000800000000200080004000000010000000800000000000000080001000000002000200200000000000000000000000000000020000000000000000800400200820000000000000000000010010001000000100000000080000000020040000000000000000000000200008000000000000000007000800040000000008004000100000000006001001010000000000002800000000010008000800400001000000280000004080020000000408200108000000000000000000000000400100000020000000400000300020080000020000000000200000004000000000008000000100201000000000001000000000000000000002000000000808000200000000402000000008000000800200000000001100200040040000000080004002400000000100040000004001080000080020010004000202000008000440000000040000000001000000400000000000000000000000000000000010000000002004000000000000000000000010000000000001000004000400000000000010002080000000000004000000050008001000000000200000800000020800000000010100000000000000000000100000000000200000000000000000000000000000020080000000000201000080000000000000200004020041020010820000000000000810400001000010040100000008c0400200204000000000000002000001204000000000004000000000400200190000001000800400000200100080000000000100000000002400000000000080040080000080002200000000001000000000400001000200000010004000000408000800000000000400980008120010002000000002048400200000200021000000100804020042000502000080180080000020020000000000000008000000000030200000300100040000040010008000000100000000000000000000001080000000000002400000000000100000002010000000000000200000100000080000001000800000000004000001000000800001030040200000000040400001000000100000000000020000000480000010000100400000040000000000009010000000000000000000000000100000000004004000000000040000000000000000008008008000000000400000000000000000100000000000000000000000000040002801100200000800008000000000001000000001800000000410000000000000040000002000002000000000000000020000000000804000000000000001200000004000000000008000000000100002208000010000040820000100000000000001000000004000040080002010000020200020000080040020080080000080010000000022000000800004080008000300010000000000800000001000100000220000000000000000000080201000000002020000008000004000000400000000000020000000000800002000000004000000000002100000000010008200000000001002000000000000000000000000000002100800000800000000100000100000000000000000000800000000001000000010000004040000000004820000000100000000200000088000000000080000001008000000000000000000080000000000000200000000000060000000000200000000084000080000000000020000000000000000210008100000000000000000000000000000020000000002000200000000000020000040000000000000000000000000000000000000004050000008000000000000000000000100000000100000000004000000080000000000000000000040c000050000040004082000000000000000000000000080000400000000000000000000000000004000120000000080080000000010000000002000000000200000200002000000000000020001000000000440004000000100000000000000100000008100000010000000000000200040000000011820000000000120000205000001000800000000000000000000000000000000001000018000200000000040000000c0000800000100000080008012000000004102000000000000000000000040000000000000400000000000000200000000000001008000000002100088000001000000040018010000000000000000000002000000020000080000800000000004000000400000000000000000000000020000000000000000800000001000000000080000200004000000000200000000000200000400000002000001000000800000200000000000080006000000200100000000008080020000000c80000000001041000000200000200000004001000000000000040000000240000000000000010008000000000000800000100000800000000000042020000400000200000001000000000040041000040000000000000000200040000000000000000000008200000200000000200000000000000048020000000000200080201000000010000002000048200000000000001000000280010000020000008080002000004000000080004000100010000400400120008808000000000000000000000080000004100000000010001020000001000000000400040002000000002000000080000800000000000100000000008000000000000400008000000000000010080020180000001000400000000000000002200010000000000800000000010100008800804040001080002008300100000440000004000040008100000000000000000000000020000000001000000004000040000000080000000000000214000000210040000000000040024001000048002000000108900000000000000000080000000000000010000400000020000040000400000000000001000008000000220000000004000000010000400000000040000000000008000000800800000000000000000000000000000000000000000000000080000080000000000080008000000040000000000200000000010002000002000010000000000000802000000200080400000100000000000000000004808000021400080020000000200004080000080110000000000020010000000000004000010000000000210000000000000010002000400000100002000500010800060000000000000000010024000081000800040080104a0000040000082000000000000008000000010001008400800004000000000000010000020000002000000000000008000400000800020008000000004000000000004000000000000080000000000000002008004008000000000050040000400002000000240000000000000b00008000020022001000000200500010000000002000000000000400000000000000005000000020000200004000000000c020000000044000040000000000000002401800020000001000000000000200000005000000000002001000000000500000010000000000200000001008000000040020000010000000030000004000000600000000001000000000000000000000020010004004000000104000000000000000000002042000000000000200200000000000000200000000000004000640020010804400000000008000000000000001000100000008000000a00004000000001800000000000100000000002080000008004400a00000040010080800800002000000402000004008000400004000008000000020000000000000000000001200000400000020001c080000000001000000000000204000e0000000040000000001410000800000000000002000000004000400020008000000280080000800000010000002400000000000402000000004002000000040000000000000900000100000020400000000200000000000020002000000000000400010003000000000200104000000044900000000000104000000000000000000000000000000020000000082000000008000408001240000041020000000008000000000000200000000000000050000000000000000080000000001000000002000000000000000001020000000090000080000000000010000000000000000002000108000082000000010000804008000000000000000000000000000010000000000000020000000080000000000000000000000000080000009000000c000000220000000000040004000800000000001001080000000000000200200000000000010008020000000000020000000204000002000000800000040000000000100000000000400000001000000100000000100000000600000000000000000000000000020000000000400080000000000000000000000000140000000220000010880080000800000000000000000000008002000010000000000000000040000000001000500800000002020004000000000000010000000000002400000000000090000080000204000010000400000010001000000000010000000000020000000000000000000000000a0800000000a00800000000080000000800000010000000008200100010040000000000042000000010008000000000000000000000000000000020000400000020080800010000010000000400800000000000000000000000200000000440000800000000000100000c000400000000800000040008000100000000000000000100000000400000a000000000001002000000000000050000000000008000800000000000000000001100000000200000000800040000000100000000000000001800000000000000000001080004000000000000010000000180000000000000000000000040000000000000002008000000001000080000000000000200020000080140000008000001000000000000004000000000000800010000000100000400000080044000040000000018000000000000400008008200000000030010000000004000000000020000000024800000000000000001040001000000000000000000000800000000010200000010804040081000100000000000000000000080000040000000000040002100004000001400048000001000000400010000020000000001001080000000001010000000000000004000000080000000000000000802000000000800040000080020010000000000000040100000000000000000000000000000000000000210000000000000000008000020000000002000001000080008010008000000000000008004001a1000000000000000000000000000800004000000000280000800100004000000000000000000000800204000000000000000040000004000000180400000410020002040008048000000000000002000000000000000000000000000000000200110018800400002000000000000000000000000000000400000000000010000000400000040000100100000802000000080004000610000000000000a000000200100005000040002000000006000008000000900000000000000000100002000800000400800202000080000000400000800000000000080000020000000002080400040000202001000000000000220008004000000000090300000000000080000040000000002000000001000000000000008008028001000900020880000002004000000011020000000000000000000000000000000000000000002000000c00200000100000000000000000000080000040004402000000010000020080000000208000c000400010000008000000000000010020000020100000000000000400000000000088004000202008004010000000000002000000000000000000000000000001000800000000000000000000000000820020000000000000000400000801400100000002009800300004400200001000000000000000000000002008002004000000020080002000002040200018000800040001000000000000000000000000000000000400000000000002000000000400000008000000001000000000000000000000400000000000000000000800000001000010002000000020001000002200000000000000800840000000100000000004000200000000000100000000000000200000000400000000008020002020100006000008000400001001080080000100000000000080000000044010084008801000004020000000000000000000800000008840000000000000000080000000020000000000400000040000000004000000000010030008000000002200000000000008000004000000000000102000000040000000000000200000000000010002000000000000040008000004800000080000001000000002000088000000000000020000104000004000000010000000000003000000000900084000000000000900040000000000000000000008000000400000000002000400000100400000000000801000000000008000000000000000000420404008000000002000800000010000000000000000000008000000000000001001200000000008200000000004020000000000000000000000000008000024000000410080000000000000000000000000000000040001000000101010000000000000080000020000000000000000000000000000000200000000042000000000000000000400000000000000000000000002048000000000800800000000000004001008000010000000000000000004000000040000010009000000002000000000800000000000110000000000000000010002000000000000000000000000000000000100000000004000000004000000000020040000000000000000000a400000000000040000000000400000000000000002000000400020010200000000000000000080800040020000000000040002000000000000000800000200000000000000080000040000400100800000000000400000000200002000000400000000048a000002000200004000008540000000001000100000000002000002000040000000000000000100080000200000200000400000000000008008020000000801001080000000000010000000000002000000000000000000000000000020080000000421020000000000000004000000004080200000100000000000400000000001041004002000000000020000080000000000080400000040000000000084040000020088000080000000000000000041000400000000100000000000020800000000400000001000000000000000000000200000000000000000000000000000000000002084000006000004000000040000000000100004000000000000100000000008000000008000000000040000000000200000000000020000200000000000008404000000400040110040000400002000000005000000400000020880000004200000000000000000000200800010000000000000000000040000000000000000000000804002000410000000000001004002000020200000000000080000000000011100001200080004000000000000800000000000000402010000000040000080000000000000000000010000040180000000000000000004080000000004000001000000000000000000040000000000000100000100800020004002000006000100004000100000000000000100000000000400000000024001800000000000a00000000820010008080000000000044000000000000000800000000000080000010020408000000040000002200008000800008000060000001100000000000000400000000000000020000010010000000000000008000000410000080008000000000002000001000000001000004002010000010002000000008000000000400000000000000000000000000000000008080000000000820000000000004000000000000800000000000000000020000000000202000000000000200000000040000000000000000000000040000000100000000000000000000020000000000108000000400000000000100000004000000000000000000000004010000000000000100000000400100400000040204002008020000200080000000000000200100000000440000000100000000000000020800000000080004400020000000000000000000000008000100000000002000800800000080000000080000000001000002040000080000080000000600a08000095041000000000400200800000000000012000000000000400000000208000000008000020000002000004001000000000000000000002100000000000800000800002000000010000800000400008002020100000000401000000080000000000100800000000000c00000000400080000021000000000800100000000080000000000000200000000c00040008004000240100200000000020800000000000000010000080011000000000010000000000100000000000000000000000200048204010000000000800000000000080000000008000200008000000040004100000000000020010000002000000000800000000106400000000000012000000000002000000000200800000000400000000000000010000000000000000080000000000000000000000200008000810040c10088008000100000000001000000000000805000400000080020000000000000080000200020080000000000000000800000000008002008000008000400000100000000000000400000000000080000100008200800002000001000000000000000000000400040000001000000020002000000040000000000000000000008800100000020000000000020000000000000000008000000000000006400000000000010000000300012000000000000040000000080004000200000000000000000080100000000000000800004000000000000000000000000010000000010400000080000000000200000000000080a0000000002000c00000000004002000000000000400000000000500024000800000400008000480000000010000000000001020000000000042000000080002000000080000000000000000004140000000000000010000000000000001400000000000280008000020000000000040000008800000000000020000000000014000004000000020000010200000000002000000004002000004000400000000000040040000000000000009001000100000800000000000004000000000000000060000200000040800040000080004000008000000080020000000100800000000000400000000010000000000002000000000004000000000001800042081000000000000008000001000000000000000000000000000200000104200001001000200100000000000000000000000040000420300000000000000c0008100000008200000000000240000000000001004000010000004000000000800800000040200000000000001800040000000000000020000010002000000000020000000000000080000000000010024000000000000000000008000000000000000000000020200080000020000000000000000000000000002000080040000000000042001000080000000000000000000400000000000000008008800000000000000000000000000000010000200000000000000800006000000120200010028000002002001000000000810000040024000000000000000000000000000000100000000000000000800000000800000000000000000000000000000000000000000000000400080042002001080000000041200000000000020011000000000008000000000000000000000100000000000000000000000000000000004020000001000210000000000002000000000000000100000080844000000080004000000000000000000000000240008000000c0000000000000000000000004002000000000010000000000000000040000208000001900800000000020000400000000000000000000240000000030400000000000010000000010000000004000000000000020040000000001080010008000010a000001000000040000000000000000020800000040001000400000000000800100000000000000200400000000000200000000000200008000000000000004000200008000c800000010820000000100000000002100c0000000000010000000002000002200004400200001400000004001008004001000004000000000000000040000010000006200000000000000000010000200002000208040022400040000060110000000000000008040000400000000404200000421000000000008006000000000000c0000000020040800101200080000400000810041000000100000000000040080000000800000080020002000000001000080000000000000140040000000000000000040001000000000100100000040022000000100008000000000000200000410000100200000000000001400000020000100010400080000100000000000000400000088020080000104000020000000000000040000100000000000100000000004100100000000000000800820000010000000000001000800000000000000000000000104088000201000000000041000048004000080000000800000000040082000000000080228008084000041000000000000200000000000040010000000001000000104000000000080010000000000002080002000010000000000000080000010000200800000400000000400000000040000000010080100000000800000000000000000004000200000000000000a000080004001000800220000000400040210000000010400400080000000000000000040000000000000080000000000400000200200000000000000800000000000100000000000000000000000000100200000000800400000008000080000000200020400000020000000100000080040000800010000000000004012000000000000000000010000000040000000002008000000040002021000000000008000000800001000000000004000000000000800000200480000000000000000000000001000800800000500000000000008000000000000000080000000000008000100080000080000000000002204080000002040020004000000011000000000002000a0004000020000008000002000200000000020080800800004000023000008000000420000000000000801010000020000200000000000000004000080000010800800000000800008000000000000020088000000004000000100000081000000000000006000000080000004000000040000000061080002088000020201000000800040000000010000000000000004400000000000000000000000200020008004000000000000000000000200000010800000800002000008100000000000020000004000004000220002000000000000100000000000000000000000000000000000000010000000000000000000000000000080000000000810010000031800040000400000000000200000001000004000002000000800000000000000000000000000000000004800001100000000000000000000000000000000000002000000080004000000002000002000020084100000000000000000004002000000000200000402000000400000000100000001011000002200000000000400200000200000000200010800000000200100000008000008000040004000008000410000000000000000000001000010040001000801000000000008000400000000000000000000000800000100008002680000040000401200000002000200200440000000000001000000000010000000000000040000008014000000000008000004000002000200000004008020000000000801820000000000000000000020000000000000000000000000000000000000440000000000000000000020000000000000002000122000000000001000001004400400000002000000028001000000400000000400000000000080000800000000001600000000002000000000000000020000800000040000040400000100000000040020000000004010000000000200100000800004008000018000000000000000212000000000000008008000840000000000001004000000000000010040000020002000000000000000000200000040000008000000000000000080000000008000000000202081000000000000000004000000000100000000001000000000004000000000000008000000000000008000000000000020000000000010000008000000011500080000000000000000000001002002102001000000000080000000000100002008000000000800400400000000000040000000400000810200000000000000000008000310000000000808802800082000100000000028000000000000000008000000060520080000000281008000800400004080000000000800008021802000280040000200000a000400000001400000210010000000800100000000008200400000000020c82004040000100000080c000000000000010000000100001040000000000000200001000000000800022000000120000000000001008000000000000000200800000000000003000100010400404000000040000800000008000000200000000000040000000080840000000021000000000000000000000000000000000010000000000020000000000080020200000000000000018000024000408000002000000020000000000004000000000008000080008008000000000002000000000008a0008004000000000040000020080000100000000000000000020000040000000008100800000000008000000000000000000800000100000000000000001000041000000100401000000100000000000000000000000000000201000800400410000002000000080000000000001200040000000040390000020020009400004000000080a00000000000000000000000000800000800000200040000000000020000000000040000000000000000000000000004100210000000020c00000000000080000000040000001020020080004000400080040000200010080000000000000000000000000000080400000100042000000400208000000000000020003020000000400140000000002000100100000000020020000000000000000000000000000081000000000000000102000000000000400020008000020000001000000100000000000000000000082000000008000000201800000000200100004000040000000400000010408000401200000100080000001010000000000000000000a0000000009004002002000000000004001600002008008000400000100000800001200001000000000001004000004000080800000100000000048400400000000001002000000000200000000040002000000000100020800000021000082002000000010000000080000000000020000100000040020400000000800000000000001000000008000000000002000040000100204000000800010800004000200100000800080042402000080004000000000000000801000000200000000a000000000000208000001200000000000000004000000000400010000000000002008004000000004000012000080000102010020200000001400080800400020000100000020800000000000000000000400000000a000000000100008042200000001000000000000000000000000000000000000004000000020020002400040080000000000811080000000000000000040000000400020000010000000000a01000800000200008000400002001000000300000000000200800000100001102000008400000000000080000040000000800000000000000000001000000000000000000002400000008010001000000000000080000000a00000000040002000100000000600000000000000200000200804200001004000000004000000000000100000000000001d00000000000080000000000010000000000000000020000000000000080000000000000200000000400040000000000000000000001000000000800000000000010000200082000000000001000000840000000102000000000000001200010000100000000000000000000000000000002001000000000000200000000010008000000000014004002000240000000001000004000004008002000001002000800080000000000000000402800000200800400000200000004010000000000000000000000040040400000040000201000900000000a08080400000100020080001008824000008000000081001000004010000080000000120000000000040000000400000200020010000000000000000000090008800008000001000008000008101010020000000400050000030080008000c0000000000000000200001000002000800000040800100000002002000000800000400400000000000000000400000080000084000000000000200000000008040100000080000100001001000008000000000002000000020000080010000000040000200080000010000000008200080004000000000000440000001100000100000000000000400000000004080000008000401020000004000000000000000004000000000100000000080000000000050000000000400040800000801008000000000008000000000000000000000020000000000400000008220001000000000000a000000000000000000000000000010800002000000004000000401000040000000100000000000080000008000000100000020000800080004010108000000000000000000000028000040000000000000000000000200100200020001000000020000010000000000000042000000000008000000000000100000008001400600100808000000108000000000000001002000000000400000000004040000000000000000400000000000000004000000010000000000000000000000100000010000000000000000000010020080004010000000000000020000000040000000020008000000000000100000020000200080044028000400000002000000000000000100000000400060018000800000002000000000010020400000000400000008000400000010003000000400000404000000000010000200000020040000000000000000000044000040002000880000000008001000000001004010000000810002000800000000000000000200000000000000000400000000020400000000020001000008800010200000000102000000000001000001000002000100000000001000000080000020014000800000000000000000020000000400000000000004000000000000000000008044000000000000000000000000000000002000000000800008004000000401000000000000180000002000000809200880801000000204000000000000000000000000000008200000000a00012408000000000410100000008000000800000000000100002001000002400000000000081000100000008000001000000000000001000c0000000000400202000000080040000000000040000000c0000080000010080000000080000000000200000081000008000080000180000008000000022000002000800010440800020081004400000000000010000400000082000000000000008000000000000010000008000000000000200108000000001c0000000000410000400000001000000000000040000000002200000080000000000000200a0000000004002000084000040000010000000000004000100200100010000000010008040000100020008000000082080000000000010020000000280008000000000000020800002000004000000000000000000000000008008000000000000000002010002000000000401000020000000000000001010488000000000001000000000020000001000110000410000000040000010000208000008000000000000002000000000000008000000000001080000400000000040000000004020000218000000005800000000202800000000040002000000008000000000400000080000000400000000028010000200800000400000080008000000000200020000200000000004800800000000010100000000002000000000400000000000000000041060000000000000000001000000080000100008000102000300000030000c00000090000000000000000040000020000080100008000000030002000200020000000400200400000001000100080000000000000000001008000000000004000000000000810200000000001100000000020100100000000020820000000140000088000604000000020000000000204000060080000020000002020000000000100080000000000410060010000080000000010000000002640040100000000008000000000000004000040000000000020000010001000000200000000004020200800000004000000000000008000010000210200000480000000000000000001000840000000040000004000010050000000400000000040010000200000000002000040000000000000008000000100000020000802000104000000000800204000010010000000000001400001000000c000000001080000000020000040000000000000000000080000d0000002000000008000000401001040004100004000000000000804200000000001000400080000008010000000000002000000000040000010600000004000048800000000000000400000000020010004010000000408001002004004000008008000000314001000800000a00000000000500002900000001000802000000200082400000400400008000801000001000000200000840000040000102000280000000400808100000000000008000000000020008000000000020040000000004004100000000000020004400000008000000000000020001000800000000200000000001000002000040000000008020290000001000400000100000001000000000000200000000000000000100000000200000c0002800000008000020000000000000000000000000000080000000000c020000000000200000000000000000000000200000000000000000000008000000010000c0000000000000000000000000004000100000000000000000000000000100000000000000000804000004080124000440000000000000000000200000000000000000c0000000000804100000001000021000400000000010000c000000000400000000004001000000100010604000000002000000002010080000004000000000080000008000000040000010000000000800000000000000000040020000000802100000000000000000000000004000010000000000400000004000040000010000000000100044004000000000000000000011000220200000000000020010000000000000000040000002000002000000000000000000000010000000000000040000000000008000000000000000000000000000400000008000000000000008000000000200001002011400000000000010000080000000000040004000400900041000000800000000000010000000000000000000000000000000000000002000000000000000008000000000000020000000000026040000080000400000000000000800000002000000000000020000000004000000000100001000000000000000000200000000020000000000000001000000000080000000000000000040000004000008100000000000000000040001000000001421000000800008000000000000000000000024000000000000000400000000000400040000400001000000000000300080000080000000000004000000200002000000000000000000000000100000040000800000040100020000000020800000000000020000000000008000004500001020800001000000180000200000010000002000000000001000100000000000000000040000000200000000000001000000001000000280000000000000203020000001040000080000004880210000000002000080000000400080000000080050000102000004000800500004000000089000000000002100100000000001000000060200002200800000000041000800000000140000000000000000000000101108000008000800010000000000000000000800800000040000008008000440000000201001008000000000000000000000000008000000002000000020000000000040020000080000000000044000000000000000000000000000000000400000001000000000000008000040000000002000000000000000000080004001000000000020000004000400000000000000000000000000000020200000000000000080004000200000000000010800000000008110800000800000400100000000000000040000000100080000000000000200800208000000000001804004000020000000020000000000000003000040000000001000000002000000210000400000c200400000000008080000000000020800000000005100000000000000000000000044000400200100000200000a0000000000400000000040000080000000000001004008800000800410020000001000044110000000008000001100000000000000000000010000004000000000008000800280000020000000000004000200000000000080001800000200000000800024002000000000800000000010000000000000800000000000002080240002000402000000000080008000000080000020004000000004000008020410004100000000001000000000000001002000000000000080000100000008000200000000000800200000000008091008000020040001000000000100100000000020800580010201000080401000000000080000000000400820000040002020000008000000000000020080000000004000000000000000000100000000000040000000000000008000000000000000000000000015000008002020080002000000000000040040000001000000a0000000000080400001010000401000000800000218000000000000042000000001002100050000000020000000400000000010001000800000000204800001000000000000004008000000001900000000000000020008040000080100000000000020010008000000080005000000000200000000000040000004010000000040018000000000000040000000000008000000000000802000000020000008000000000101020000000200104008000000000010000800000000400000000000004000000180000100000802008000000000000000100040000000122200002000100000804000001000000000000004000000400000c000000000000008000800400000000100008000000000000000000000000000000100010000200000000040000000000000000000000000000000000000000000000000080000040008000080000000000000000001001000001000000100020000000000000004080000000000000600000020010002010000000000000000080000000000001000000000100000100000100400000000020080000000404000000000000000000102020000400000010000008000000000004000040000010000014000000010000020800000040010000000018008002080040000000000a00080000000040000000000000000800000000000080000000000001400000000008001000000000010000020000000040000000000000000000000000000002000000400002000000000000000000000010000000000000000000000021000000000004000200000000000000000000000000000801020020000100000004000000000008002000000000000000000000004084000000004000000000000000000000000000000000000002802008000000200000000000200002400008000000000000c00000800440000008000001000000000000300000000000000010000204000041000000800020000000100000000020104000820000002000102000000c00000000400406000000000800480000000000000080000000000000081000800208200000000000000024002010000000000400000000000040040400000000100007000000020000209000000800810020001200040024000000001000082000000088010048000000000001000200000800040000000000000080000004001000800020000000000400020050000000000000000000000400000100100000022002000000001000000000080000000200000040001100000400000400800000000000000000000000000000820000000200000080200000000000000800000000c001400000000000000000000000000400000000000001020002400084200000600000000c00000000000000000000a0000008000000000000000000000400000400000000000000000004100000000008000000000080000000060000000004000000000000000000090000000000002000040000040000000100001040000020000001000000000002040000000000020000000008000000000004000000000000000000000000000021400008002001104000800000100010000000090002000000000001000000001000000000460002000000000004000000800420000000000800000000000802010010000000c00800040000000000009040000000000020000000000000000001010400000000000009000080004080200000002000000000000000001000000000000000000000000000000000000000000000000020000000011000002000000100800c80002000000000010000000000040000000400010000000000000004000100001004000000000100000000800000200000800000000800000400000100004800480001000000000000000010008000000000000000010000000000002200010000000000000080000000000000012004000000400000000000000000008000000080800000000400000000000000000080800080000000000000000000000040400000200000000000000800000000400300000000000000000020800000120000000040002200002008000000000049002100000000000100000000000000000010000000000000001000080040000222000000000000000000000000000000040000000000000000040000010800000300000040000100000008040002000000000000800000000000010004000400000000000000400000000000000040020000000000000000000000000000000100080300100000080000820040008000900082c20002004010000000000000010000004000040000000030008000801002020000000000000000000008020010002008020400428000004000001000000000000005000000800080000000400000000000080100000000008000000000000000000200000040000000000004000000000000000000000000040020000018000000000000000080000000000070000001008004001000000000824000000000000010000008000c0200000000000600308010000001000800000000300100800000000000000000000000000000408080000000000020000200002004000000000000000000000000000000000000000000004d001000000000000000020010000000000000000080002010000200002020200000000008400000000031041000000402200004000000100080100000000410000000040080000000000000a00400000002000800000000300100010002000000000000000000000400c00040000081020000000000a000000000010000800000008000880002000001101000008000000002003000000000000000008000000040001000044000100800020000020000080000100000019000000000000800000000000000000000008000000200002000001004000000000004410000000000003000200000000210800001801000000000006000208000200c00000108000400000000000000000000800400000001000000000000200000004000000800000000000100000008000000a000000000000000000000240000800000000080010004000100000000001000000180140800000040000000010004000028000000000400020000000008004020000000002000080800100100014000000100000040100000000008001200000001000000000c00004000000100000800200000000000004020000000001000208000400000000000441000010000000200020800000000000000000800200000003000000c20000020000020080000001000010000000000001000080000000030000000000000000000040000900000001080000000400000014080004000000000000000000040000000020002000000001800000000000000000000000000000000000000200008000800200500400000000008001000800000002201080100000000000004000000000000002000000040000000000018040000000080001000000000000000000000000808000000000000100000000000400000801000000000002004000000060c0000000000000008040010000000000200050000000204008080000000000000004000004008000020220010000021000002000004000100000000010004000004800000000000000000000000000000120020400000200000424000100020000000100000000100000000000000000000000040000000000020008000000000000800000000000000000000000009000000040000880000000300000000000000001002000001248000800202004008000000010000000000000000000000000000000900000002008002400000001000488000000002080000000000400800400000000000000200000000000000800000000000020000000000000000000000000000500000000000100400000000800080000800000020000000008000010000000000000000028000000000000100820004000000022000040000080000010020000000002000000000000000000008800021000001000000004000020000000800000001000000100000000000000000400200010040000000000000040400000000000080000010100048200000000000040000048070000000000000000044002202400200000000000040000000000204000800000000010001400000002000000000000040000000000000040000000000244000000200000000001000802000000000108000000000004000000000020003000840008000000000000000000000000000000008000000000000002000000000000000000400000000000101000000000000000020001004440000000000010000000000000000000020800006000000000080008000012000000000800000000000000100401020800000000000000000000001020000004010084000000000000e0000000080000180080000004010002000800200000012000114000010001000010000000000020010000000000010000002004000000800008000000000000020020000000004000000000800400000000000200000000000000000000000040400020000004000400000000004001000200000041200010080000000080000000000200000000000000000008004000008800800040000000002000100400000000020008100000024000000080000010000c0002000200000000000000000000000000003001000000000000010000900000000000400000000000000400000000800000800000002000000000000400002020000000000000200a20000000000a000000000001800000040002000000100010104000200000000020000000040000200000000020040100101000080000000080010001100080080000100000000000000000000000000000000001000002001000010000000004000000000000000200024000000000400000000400001000000000004000000101101000200000040000000200000000000000800000000200100000009000000000000000000000000000100000000000000080080000000000000000800000000800400400088840000000000000002000000000000000100500000000000001000000000000200000000010020000000080000000880200600000010280040000000840010000000000008200000000400000000100000000000820000010000020080000800000010000000400000000000000200200000000000240000200000000000400000000000020000020000000020080000000000000000080000080000000000000100000014000000000000000400000000800040004000000040100000000001023200000000000008020000000001000010000010000000040000100003020000000000000000100100084000000008002000020000000000000000000000020000000000000000000000000002020010000000000000040200000010008000000000040000000800008000000100000800040000000000000000400010000400000000008000008000000210000100000000000002000000004000000000004000000000000000000000000000000000009800000100804004000000000100800040000000010001000000000000080000200200120000000020000000000000000101000000000000000102000000000004000000000002010000000000000000000084000008000000000000102000000000000008040000000001000000000c0000000000000000020000001440000000000000000000008000001000000000000000000000000000000000000004000449001004000000000000010010000000846001000000000001000a000400400000102000000000000000000010000000401000000000001000000c0000000400000000000284000010004010000000000000000000004000000000000000080002100000010000001000000000000000000000000400090000000000000000000200000000200000000000408000000000008208002000000000020080100000024000002c01820000000080020000800000400000004000000000100000000000000000000000100000020080000000000000000a000000008000002000000000040000002200000000000840000000041000000010040000000000000080000100000000000000000200000400800000000080002048000000000400200000000000000000008000000000000000000000000000040000000020002000000000800001000000000000000000000200800000000000000000000080000000080000000000800a40400000000000100004000000412001000080000000300110020040020000000008000080102000000010000000044000000000000000000000000000000000000001000001000008004000000000000c400000000000080080000000000000000000002600200000800010000004010000000100000000800000000000040000000000000400002020000009004000000000221080200008004020000010000000080000840004050000000000001800080000000001000000000000800000000080100000000000000000000008000000000801000000000002008000000020400000000000010008000100100000000000401300000000080000000000002000000000000000000000000000000200800000000040002000000000100400080002080800000000100000020000000000000000000080000000000000000000400268000000000000000000200000000000000000040000004040000000000001000010000000000000000004000002001000000000020000000000080080000000100010000000080200000000000040020000200010000000400001000400000000480080100008000000000400080000084080000000000000010000000008000000004000000000000010000040000002000006100008008080020000020000000000105000001000000440000000000000000000000000000000010000100000000100000040000000008000000000000000000000030200000060000000004000010000200400040100000000100800080010021200000000040000002000008000000000000000000000000000000000000000000000000000200080000108004000000000000000101000000000000000001010000000000080000000000040000c0000000000000000000004020000000020880000000000088000000000000400002040000080000000000000000000001000000004000010000000010000000004002000000200001000000004010200008000000000000000040010020800000080800000000000000000080016000004008000000000800000000000000000400200000000000040010000004004020000000402010000000001002000000080002000000000000100001090000000000000000001000400000000000000000800200200000000040000000000000100000010000020000000000000000000180000000004008480000010000080040000000010002000000000000004000000000002000020000005000000000000000000000000000000000004402000000000040000000000000000010001040000000000000000000200000000012104840000000000100000010000100000800200000000000000000000040000000000000000000002000000040000008000000000000000000000000000000000000000000400021000000000000108080000002000000000610000200040040000000000010001010200000000002004000000040014800400800000000200002200040808000010000002020400800020404000000000080000000000010000000080004000800000000424000100000001008000000000a20800040080000001000000000000004000200000000820000040000000000000010020001008000000001000000000000000001000000000200000000000200000000040200008000000000000081040000000010400000000050000000000000000000000000800000000000000000000000000000000008100000000000102000800000000000004000000000000008000000000000000800000000000000000000800000000000000000014800000080000000000000000000100000000000000000000200000020000000000000000000000000000080001000008240200010000000040000000400000001000000460002081000000000001200000100000000001000040000001000800000000000000600000000000000100000400080000010800000000000000080000000100200000000000402000000000080000000000018000400040000000008000100000000000020000000000000000102008010000000000024000000800004000020000000000000300000020000010000000000100004400007000000010000000000000000000000000003000000800080000000002042200000000248070000000005004000200008000c000000000000010040400000002000000010000020000000000000000020000000000000000300000000000000800000000000100000200000000000000008000000000000000000000100000000040000001020100000080000002000000000080000000000000000080021000000000000080020010030010004000000040000000100010000000000000000200420000000000000000000000000080200001000000000000080000080000000000000000010024000800240080040000000100000040000028000000100000000000028000400000002022112008c000040000000000000000000000000000400000020008085100800080000020000000000000080000000008000000000000000010800000020000002000000004000400000000000060002081100000000000000400000000000080000001000008000400000200000000000000000000200000800010440000040000006100200000000830000802020002000108304010000000000000000000000002000000000000008001100000000000002000000000000008014000000000040000000000000800000018000002000000000000441000000000000000000000a00c0201000000000000000000002000000000000000000004000000000000084000008000001200100004000008020000000004002000000000000008000200000001000011000800400100000000080000000000020000802000110000000000000c00020080010082000000800010410000000000000200000000000000000000002008000000003000020000000000004010020000900280000000000100000000010001040000000000014400102242000800010000108000808000000000000000000000000000000080022080004000200c8000000004001000000000004000000000000002042020010002000000000008000000000020000400000000000800000002002000000001100040000000400000080000000000000800200100000000008010000800000002000002002000000020440000020001000000000000000c0000000000001000020008000000400000000000808020000000000000000000020003010000000000000200020004000c8084000000000010800000000000080000000020010200008000210048000100000801040000000108000001000400000000000005000200000100010000000200002010800000000000000200110808000800800001000102000000100000400000000400012001200080000000200000000000020000000000000080000000100019010c004080000a61020000000048004001000000000c0001000000008000804000000020001800080000000000000000000000000000000000000082000400000400440000000002001000005000040000808800100000000000000000000001000000000040800080140000020000000000400000000000020000000000000800000004000080000010000000200000040000040008008000000800000800001000000000000000400000001000200100480000000000000000800100000000000004000140240000010600000000000000000000000000000000000040000800000000000128000001002000020000400000014033000000000000000000000100000080004001000000008000000000000100000100020000000000080020000200000000010000000800001020000000000010020000000008042008000000008000000280400000100002100000800100008004000000001000000080000000110000c0000000042100104000008400000004000090000000800000200000000000000801800080020001004400200001000800040108000000000000000020400000000000001202000010000240000000000001100000000000000000000008008000000000000000000002000000000100000000020003000000000100000000000200000000000000000040002000400000080c00000000000002001000008000402008000080000000000200000000100001800000000004100000020000004800000008010010000000000802000000800000000002080002000000000000000000100000000000022000000c000000404000010000000000003000002000000045001000000803000000000400000000000002000400000000020000002000000000020408000000010001400008000000200000000000000800004000000100000000000000404030000020000082000000000804000000000000080000004200000000000000104000000008a000006000100000000010000000000082018000000000000000000004000002000020110000002004013000100000000000800010000000b0000000008000000040024010000000080010400000000200c4180000000000204000000000040800000000010000000018000400002000040020000080008002003000020000000080040000004000000000001030000002000446000000000000010000200000000004801000000040000000100000200000200004000802000080900180000000000000000000000100000000000000001000000000000000a0000000000401004000000000000000000000000000800800003000000080000000010000000000000000100500310000000000000082008000040008000002000140008080202030000000300000000000002000000020818000000008040000040001000000000100004000000020000800000000000000800220000000011200080000020000210000000080000000000040000000400008004000000000000000c4004100003000000800000002000100000000008000000000001820000400000000000000000000004000400000000000000040000100410800000000021040002000000208000000000008200000000000004000000020000400004000000000000000000000005000000800000010000000000002200000400000000800040000000180840001400001000101001000000000010200000200000000000000480000000000000a00100000020040000001000000000000000000000000040000008080400a000040002010001800000002000000020000002010000800000008000002001111000000420000004000000000000804201008400100000000001000080000000200000202000000800040008000000000025000800000000000000000000001000000000002000000000000000002000000000000008020000000801001000000000000000001c00000020000005001800200020200000000a000000000000000000000000000100080008010000000001000008000040004200000000000000000000000004008020000000000000000100000000000000000020010004004000000008000000000000000400000600000000000100000800000000000000000000000000000000000000010102100000200000400000200000001a400000000002000004000000040000080000000020000000000080000000000000000000000000010000008002080000010020000000000240000200008008042000000008001040002000020000001048024000000001048400000000000200000000000000000000000000004000000800000804208000000012011820000040002100000000000000000004000080000000000000004008001000000018008004040002010000100000000000000400200000004088001000008010000842001002000200000104000000000000000000001000800100800240002000000000c00400000000000010000000000000000800000000000100000100000400000000010000000404000000000000004200000010000000000040000000040000000400000000000000400000000000001000800000000000000000400008000000000008000000e004000000000048200000800400000000000001010000020000001000000000010000000400000000000900000000005000100c000000000100004000000000800000000200000000000000020010000000200094000000000010000000000000004200000000000000000000100000000000000000010004000040c000800000000000000000080000000000010009060000000000000280000c0000000080000100000010200020000000000400000000008000200000100220000000000004000100008000000000400000000000080000000010010120000040002001001000000008000000100000000000000000000004000002000000000000020000020000000000008004000040000000101000022000000040000000000010000000020002040000000001008000400000000000008000000000000000000000000000000000000000000080020000800008800000000600004080000000000400000000000000000010008000001000000010000000000000000000000000000000000000000000020020000000008001000000000020000000001004000000008000000400000000000000800000000020900000000000100000200000000400000000000002000000400000404002200000000080000010000000000000001800000000000040200000000004000000000800000000000100010040000020004000000200000000000100800008002004000000000000000080080008201100000004000000080000100080000200040000020040400004000800000000000000100000002000000000000000080010a000000000000020000000020000000000020000000000000800404004000008001000010000040204002000000800400000000c000002000100000000000000200000200001000000000400002100000000080000000000000000000001000000008a00200000040022080002000000c00300000800010040000002000000000000010000000000080040000000000008000000100120000000004000000020000000001000070004000002004000000040800810000000000002000400000000000000400000100000400020000000400800000000101000000000000200000200000000480000800000000040120040000000000000000000000000000000000000000008001000c00010080000000000042000000000008000000000000000014000000000000110004000000002100810000100004000000000000000000400000000000200000000010000021084000000004000004000000000000000000010000c000000000000000000000200008000000000000002000000400000000000010020000040000000000008000000080001080000000800000000004400000000020005000000400081000101000010000000000000040208100000018000000a010000000000020000000600004000000000000000000000100000000000080001040140000000000000000000000000000100100000022000000000000000000004000000000000000000000004000000002000000002000400200002000000000000010000a080010500000001000000800000000000009400001000000020000004000000000008010000000400002000000011000002000002200000000000210080000000080000040000020000000080004000800000002000000080002001000080010000002001000000000000020000020000000000040000020000000420000004000000800000000000000000000000000080010004000040a0000000800000080000000020010000000008000000000000280000140000240800000100004100000028000000000000000200000000140080501000002000200005001000050080000000004000000020000000004000000000800800000810000000004002000802080000400000080000000000000002000000000600000000000010200040004000000000000800400000021000000000400004040000080000800000000000010008004008000000004000004000000060000000000000082000001004010006000000000000008000000000001000004000020801800028000000004000010001000800100000000000000000000010000000004000000000000000401000000400000040004002800000000008000000000041000000000080000040000000000002001001000112009004000004001000800000400008001000400040002000001800000000000282000000000000400000080000000002082000000010840000800004100100000000000408000000000094008000000400000001000022000000000000000001000000000010000000000400000004000000210008000000000040000004000088800000020000000080000000000000000000004000040000008002002000000000008000000004000000000000000000004200000000001000002004000000400400000020000800000002000000000000000000004000080000010000001000000100020040010000041000000000040000000040000000000230104104002000020000000000000800000000000000000000000000000000000001000000080000004000040000000801000020010200000000000000000200000000000000000000002000000040000000000000000000000000000012000000000400040000000000020000800020080284011000000210000000080000000040010808000010100000000000000800000000000000080088000000000400000000400000000000408800000000100080080280004010000001000010000000000002000000000002010002000000000000002000000000000000010000800000020008000008000008000000020000000800004000000000000000000002000208000020000000000000000000280000080010000000082000002400000000004000000000000200000002000000000000004440000008400800001000200000201000000000083008000000000404000000800002c00001000000101000000000000a000000010100000000000000000000000200000000050000000000000000000000000000000000000080080000100000000020000c0000000008008000000001000000000000010000000400004000000001020010000004200000000000000400000000002000000000004000000800590000000100010000000400400000000000100000c00001012000000000002000000000001000000400220000000800000080001000000200000001000400400000004000000010000800000000040000000000008800000000001100000000200010002101020000000000810000400000000000000004000004004000004000000000000000000001000000000000001100000800000000001002000000c00000008000000000101000000000000000000000000000000800020081200004000040000480000020002000000020000000000000080000000040000000000000000000800000800000a0040004000000000000000000080000000080000000001008000000000000200000044000000001000000000080000000004000000004000100000000000000000000010000040000000830000000000000000000400000200008000000000000000002000240400060000000081080000000088200000004100000000000020000000000000010000080000000000000014000000000800001000000000000000000000000800010440000000020000014000001800000000000000000000002000000004000010000c00000000000040000000000000004010000001000000008000004000400122003800001000000000000200000400004000020000000000000004000000000000800000000000000000000000000800000000000500000000800000000000001000000000200110000000000000000000000010000000440000000800000000000000084000000004000200000000000040000100000000000000000000080000000000008001000000002000002000080000000010000200000000000040200000000000080400080000000000000004000000000000000000020100000000000000608000000010080800000000800300020000000000000000000000100400000000010040000000000000000040004000000020000000000000220000000002000200000000000000000000000000000040000040000000000001000000000000000000000000000010200000400000000204200000000000010000000000000000060000000000010000000000000900000000440000400000000000090020004020000000080100110000030200040000008010800004000008000008000000020000000000000000008000004000000000020000000002080000000000800000000080000000000400000000000008000000000210080020000000000000000000000000000000000000000240000010000040000000000080004010000000040080000000802002020080000001008082000000000010000004000000100000400040100000800009000000000000a0000800040000080000040000000000002020000001000000000000000044000400008000000000000000000010000400000000001000000000440100000044000000000100010280000004002040100000000004000000000044000020000000
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1283981311 4 lowWeights highWeights (1283457024+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1283981311 5 lowWeights highWeights (1283457024+i))

section Proof


private def parentMask : ℕ := 0x800000100000000000002000007000203008000000100042020010000300004800000800000000002000800000800080002000000008000400000080000000000080200000040200004006010000008000000000011000004000080200000008000000002000000000000000000000000800000000000400040000000000000001000000002000004800000000600850400000001000000000004640000400240000002000000180008000040010001000000000400000000004100400008000002008000042000000000040100000000000800020000000200000008100080860001009040104000804000800008002800000040000000000021000100000000100000100000008000000000800000110000c00000000000000002000082005c9000000020000120001004005004000000200000000000000000000088000000020e0020080000000004000000000000004000000020000000000002000010000400800000040a00000000008080200000000040000000000000000100021000000000000014040000020200000000000000000008000008000000000000000000008020000004080020082000000004010000000000081000000000400000000000000000000000000000044000000c00200000080000040000002001000000020000008000080000000000080080408040200000400040100400000000428004000000000000010000040004002008020000010000003001002000020000000400010000000000000040004010820400000010040000000002008100000010200000008000010000000000800860000000000020000000000000000000000000000000100060000000000000000014090000002100404040000000000208000080000000000000200420000408340000b0000002000000000002100000000000000000000000008000010804a1000110400100a00000000100000000000000040000048000000000000040000000000000000000000000000000001040014000000200000080000000000000001020010000000401000000800000002200802001000800000400000010000000040000000000000440000090000100200940000620000000000000000000c0000080003002000002000000008020040000081200000200000008000000000000a000000000400020000000000004400000000000000a000000004000000003000005200000004000000022108000000400818000004000401040000000000004000000001800000000000200000040000000000200000000300000c00000080001900000030008002000000002000400000002000000000000200008000000c01000004000400004002018000004000c22040000000000200010300000000000008200004000000000c00000000130100002101000080000080000018000000100010000000008000400000001000000100000100000400020000000041800000000000000e000500000000000000000000004000003000000000002800000002101000000000002004000000400000a00001800400000000406000000200000c00000000002000040c00010000000000240000000a00200800000010800100200000100060000002004000080004084000830000012000004000000000000000010100008000800000000002000000000004000000000800000044000002000800000410000000000001000000000000200001000000400800400008040000040002000000000100000000000000000000400008000000000004001800000000000410300108000000008080100000000001800900000000000000001020008004100000000000000000000400001400480000008001000201000000208040000000040100000060000000000000000000000000000004000004800200000040000200002000010000042000010000000000000100000080000000000000100000200c0200240000000020008c0000000000800000400201000000000000c0202803000010100801004000000108000800040000000000020000440000002000208a000000610000200044000000000040100000000000020000400001000000200000004020000000000800200000000000000100010200008000000040808000000000102400008000000040800204000804200000020088000000000000005000000448000000000000400000490041008000000018004000000000800001005000002000080011001400000c02200000000002000000000001400400004008600040000004800000100000002004060000a00480000021000000020100000000000000400000000100080000004180040824004820500100000002080020000000400000008000000001000000c000030000040000008880010000001810000008000000001002000002000000000000008040000100021800000000000000000040c00000000100003000000000000600080006004000008200000021000040000000002000800000000102100a000000000044000180000000800000000000000204000000000000004400000000000010000400000002000800000000080001000800000a0200001000002000000003100004820000000010041000008010008000001100000000008000000000000002000000084010801100800000102000001004000400000400000000001080100000000014800400004000802080000000000400000002080000000000000000000808200400000000040480000004000180004008000000000000000002400008000000001000400000002200800000000008000000008001100000000800000010000400000048000001000000400000200000000800000000000002000000100010400000002800000000000100020000004002440000000002000801000002040000000000000400001000002200000000000002081000000000080004020000000000800000000800008000000000008000000000000000000000000000044000000200000000000000002000020000000000000009040000000002000000000020040016000820000000000004000000000000000000018000000005000000000001000010000000000800000100002100004400208002000006400020000000000000000800000000180001002200880000006000000001000808000010000000040002000008000800000000000200000001000000000000008204408000000900000000020000200001042008400800000800000022000100000000400000000000000800000000000020010408000000000000080000014000000600100000000042000000000000000000000000400000080080000000001040081000002000000000000004000000000000100000060000000010000100000800010020000000000010000000000000000010000000000100400000040001000000000000100000000000000002002000000004080020000000000220020000800040001001000004008200020000000000000000000000000010100000200000040000000000008000000000000100200000000040008000000000000200000000002001000000000004000401000800100000000000000000000000000000081000000000200000002200080000000000000000000020000000100200000000080191000000000000400008020300080000000050000000800010001000000000000000000000400000000000000000020001000a0002848000000020003004000000000400000008040010000008000010000000000000040000040000008000020800000100000000000000090000000000000000000000000040800020000000000084000000000000000000000000000a0000000000002001000080000001004000040000102800000000002000000402200000000000040000000122000182000000400020001000400004200000000000020880400000000100020000000000000000004000000002080002200000000000000000000010020000080000000000000080400020000000000000000800400000000008000900000400000084002200000000000000c000400200001000000010000000001000000000000004410000010000000010000000000000000200000000000000004010000410008020001810000002000100000000100000000000000402401080000080000000408000000005000000800000000000000000001000800000000004002a000040008004008000000000001000008000000000000000000000000000000000480000000000004000810000800000000080100000020000000000000000002000500000400000000002000000004000000200000008000000020000000000000001000008006010040002000000000800008000000000201000000000800000040000800000000000000000000000000040000000100000000200008000048000020000000000001020000000000000000004000000001200000000000000000400004000000000400000004000000000000000804000000000c02000000000000422100100000100014000000001000000000400000020000000200002000084002000002000000000100080008020000000000000000000004000000001000001002000004000104000000800002800000010000000000000200102000000010800400000800100000000008000400000000000000000000000080000c10000000000080000000002001200002002004020001040200000000000000024000000000200000000000000000000040000002000000000000000000000000010000000400000000000000020080000000000182200080000010000800004000000000000000008000080000000000000008020000000800004000000000000080002000000040004028000022001000000000400000000000001004000000000200501008000000000000000000000048000000010000000400080100000000040002080000000000200000402000000008000000000050008020002000108101020000020000000001000000100802204000000404000800040000010200001000002000000000040200001040000000200004000000200800800000000100000040000020000000000004080000200020810000001000000800000000020000002004000080280000000410000040000000000000000000400800000000000100000080002000100040000200000000000080000000000008000000000000040000000000000100000110000020800003000000000000000000002000520200084000000000080000020000008e000000100000020000000000804000080008000008000000480000000000000000000020010000004000000200000402000004000600000000004040c00008000080100000000000000400000010010000000008000000100011000000100002130080000000000000000000000000004000090000088011000000000022040000000004010120000008000020000410000a0000000000000000000000000000100000000000000000000080000002000000000000000000000000000004000800000400000000400000000000400018000000040000000000000001000000000000400a000006000000008400000000001000000000800000000000000000000100000040000000800000080000000002000020000001040002000000800000000000000000200000000000000008000000400000010000010000000000100000010100100010200000000000200200000040000000800000400000300000010440000000000000000000000000000004800000000200000008000000008080800000020000000000000000200002000000000800804000000200000510400000800003040000000000200010000000000000000080000000000000200100000020440000001200080001080100010000000000000041100100200000000021000000000020080400000020a000040000000000100080000000000000000000008180041000008000400000000000089200080000000000020080000000000000800000000000003080000000004400000000040004000080001000c00000002000000200c00180800000002040010080000400002080000001004002000000004000040020000080000002000000080000000020010000000000000000000000000000000000004000000040004000000000000000000000000050080008000020008000000080080200000000000040042000000000000000400000080400000008000000000000000000000001000202008000000000000000080008000000000000000000000400100208100000000000000000000100000000000000481000020000000000080000801000000000080200000000000000020002000410010000000800040000000008018800000002000000008000002000080034000000000000000000002000000000000000210001000001000000200000004000000400000800000000040000100800800000000010000000000080001000001000008080100000000001000000000000000000400200100000000000000004500002000000010000c00000002000080000100000000004000c0140040000008020008000000000000000000100000000080001000000220000000000100082000000080010848000400000000080000000000400000000000200080000400000001000000010000000000000000000000000002000000000006000000000280000108000000000000020000020000004080000000000084200800000000000000001000000000000000080028000209000000080000000000100000000041000011000008000800200000001000000000480000100000000000000440000000000000010000000000000000000802100000020140000000008000000000000000000000000100006044000000880000000000400000000400000040000100080000010040000000000000004000000000000000000200400004000002000000000000000a0001000880000000000020000000000001000020000000408800200040001000080400100000500100020000008000100008000000000100000000000000400000040800081000000008000000100000001000000004010000000101000040000000800020000040002080002000000c002000002000000c00000480000002000000180100400000008c800004004000800000000000001000800000100000000001000000002004003008000400000208002001000001000000000000200000000000000000000000000002184000000200080400000100000080680300010408000000800000000200000000000026004000201008000000200400002000000000001000000000480000018000000000000040000000000088000000000500000000000280000040040000800001000010100000000080010100002000000080000000000000400420080200000000010000040000100000000100000000000020000022003000000000008801000000000000000000000000001004002000028000100000200010060000000010000100000001c000000080000000002001000000000000000000000040004000400000000800000000402020081800001000000000000000800000002000802008040000200000000000200000000042000000000000000000002004000000000000000040000000400080200000000000000000800008200000100000400001000010400200020000000000806000000000120000004080440020100000008000000000000c20000000000004000411080024000000040000040200008800000000400000000020001000202040800208000000120089000000020000000000000001000000000100200000008020010000080000008200000000000082000060040000000008000020009040000000000000000001440000004000000020000000000200080400100000090020000000002a00200000000000a000000000001040000040000004000000200000804000200010000010000000a000020009000000200008000000040000000000004080000000000000000800000001000004000000000080000000020400002000800800000000000000008800000003000002000000000000400000020010000000000000180200000004000004000000084201021083000800000001000408000020080000000000000000004010000000001000000100010004000400000000802000000802000000000090004800000000240020040000800004000000000200c01000001000005004040000000200800000000000000000000081000200004800004000000020000000000800280000000024010000040000100000400000000400000200020090000000000001002400404040000008000000000001000005000000010001000400400000081801010000000000200002800000d002000000000000100000000000002088000000000801040a00004020104100004000000000000800000000000000800000040000100000000008000400001000004084000000000000020000008008000400000000200200004018002000008040001000080000000004000000040002000000144000000000000600010000000080000008001000020020002882000500080000000000110008010000000400820000000080004200404000000000000000002000000000000000000000000000000800000100000000040000000001020000010000004040000000000a00400000000000001000000080000200000800000180400040000000010004002200000000000000000000000000800000000200020000000801100080000000020010400000000000008000880000000000005000000010000202400000080000000000000000000000000088000800008000000201000000000000001000000002001000000000000000008000202000000000000000000008800080000000000000000000000800800000000100000810000400000000000044010000000000100080210000100000400000000001801000000080000100000000040080000000000100208100011000040000000000000000000000000000000000000000800000000800000000000000800800000000200100000000008000000000012000000000000000000001000002000080000000400000000400000000000000000100020000000001000000000020000420000000200000000000000800000000100300000000010000001008000100000000000000000000000000200004002001001000000080100000000100000000800000200000000000200011000400100000004000004000009c00000000000000008010000000000000002230000000001000000000000000000000000000000000100040000080000000804001000002000000020020400000000000000000030800000002200088000000000010080040000001200000004000008002000000000100000002000004c000400600000808021000000100000b20000000000010000004200000000000000000004008000020000010000403100002000000000000080000000000000000000000000004000000100000000010000000800000010008000001000000010000000010000000000000000000004000000000000000008000000020030000000800002004008400000010000400000000001080080180010000000000004002006000008000000800000000000000000000000000410008082200000000000000000000010008000000000000000404000000000440000008000000002000000000801100030000000000000044000080000000012002080001000020000000404001840000800800000020010008400004000000080006010400100008000040010400000008000001004000000000200000010001000080080080000040200000800a80040000000000000000001000000811000200020042000000020000400002000c00c01000000010000200088008000800002820000000000004002010000020000000100000000000004001000800020010000000000022000000020020000000400000200000040000100000000c00000000000000000210100000a00000049100000000008180400000000000080100200810008800000200000004000000400000090000002004002200000210800040000000180000020000000c000000000000800008001000000000000000000000000001001000001000000002000000000000800000042000002000000000020c100209004000020000000040004000010000000001004000000000000000000002000000040000208000800030401000004000000000001020000000000000400000000080000000000002000000200000080100200000000000008000400000000002000400000004000000440200101044004010000000000000428000100000000000000000400020000002020800180000080804010100000000080200001010100000000008004000000000080000000080000008000002080002000004000800800000002020000000000085000000000000000040100044800000500000002008023000000000000a01080c9800010281000002000040000480501000080000000000000000000082000000140000001000000100000200001022000000800000040000000000024080100800000084200000000000040100110000200000000010000000000000040030800000028000020080004b0010040004000002000000000001002000000400200400003000004001080004000000c0000080000000008804100000000000000110000000040000410000000000190000080404000000000000012000000800003000040000002000000080000100000000000500000010800000000000000000000001008000042008004010000122a00800000020004820000000000100800000000000004004000000001000000040000004010220000000800120000080000a01002000080000000088200000400101000000000000000040000031000000000000000000000000000000000020000000000000220811004000000080000508000010000080100080000100000010400120000000000000400400000200080000000820000000000040000080200000008800400042000000001000000004010008000000000040000200000008040000020080000000000081020000104010000080000030400200000003080080000000000000000000800000000000800000010000200000000000000000040000000011000000200200000000200800080100000000000000400000020000080000000000000000010000000008000420000000000000000000000c8000000804000240000040420000002004008000000200000000000000000002080008020000000010040080040244000010002010000000000000004000000000800050004000800002028000000000000080000000000010040000800004008200c0040000100000000100000400100020880000000000008000000800000000000400000000000000000000000400000000c000090000000020002000800000000040011440000000011000000000000000000002000000001000004000000002000000000000800000020000002020000304000400000000000400004000000000100008000000000000000000000000000000000000000000820000010000000000000000000200000200000010000310000000000010000880000200040202000000008000000000808020000000000000000400001040080000000000920000101000800000000000200000008000000000424202000000000080000200a0003000000001200000000000240400220000000080004000000000000001000000040000040084200000008004000000000002800000000000008100000000001001040000808000000100000040000020000000000200000000000000041000108640120008000081002080040000200000000080008000008088800000020000084000000000000010000002000002000004008000040020010000000044042008000000000004000000008000000000000010001000000000000000000040000000000000104000000000000000820000020000000000000820000800000000000800400000000040000002000000000000000008000000100000001000000000010000080400000c00008011020000000000000000000000000000000000040200000000000000000808000000000002800080000000c080000000000400000010004000000000200000000000000000000000060200000202002110200100000020000000000000040000000000000000c00000020000000000000000000000000000000000000000000000000820000000008100800000000000020000000201000000000804000000000400000048050400000000000000004000000000000000002080008000000008040000080001080000000100010000900000000000002001100000000000000008000010000800000c008000008008000000404000800000000000000000001008004000010003000100000000000000000000000008000000000000010000000000000800000080000002900000000000600000002000090000000000000000000800082000100008002008000000000001000080000000004100040400000800080002010000000000000002000010000000010000801000203400000000000020000000004800000004000000000000040022000000000000000001004000000040008000000200000000000020000004000001080000040000010800000002000000000000004080400000200014000080000000000008000009000400008c0000008000400002008200400000008000600000010000400000000040000600000a00100000001000020000000000002080000000000020000040001000000000000000880040000000002000000200000400000000a2000000000000008000000810001000002000000200000000000000010000800000100000000000000000000400000100000000001000000000000010008004000840000000000000180000008000000000000002001000400008000802002000010000000000000002000001201000005000800100018006042000000008800400000000220004000000004000000000000000000000000400000000000080000100084100000001401000000200080000022000000040060002000000000400000200000000000010000000000102000000400008000020000040100108100002100000000400101000002081000000000400000080020000000000000080008000000010000000000800000000040002080202000000400000800000000200000000000000000020000080000000000000100000040002100000200012000000010000000000000000000040010080021001040000200000000011040000004000000200002000000000000000000000000020000004000000000040002000200001903000008000004000000000803801000000000040000000000100008000000000400000400180090000080000000020000020001001000008080200100000010400000080000000000000820000000000008010000040010000002008008000000000860000000001000000000000c00010000400000000000000000001000000000001000030010000200020080000300100000200000800000000000102000080060000000000000020080402000020000020080000000000001000000020080004001004090400801000010040000006000008000000000000000000008080000000000000000800400000800000000012000000000004000000000040000010040004000200000000000200800000001000100000000000000000201000000000800241002000000200010100000400000000106000000c0080000000000400400100202000008040000004000000000800003000000080000002010000000503100000400000404100005000080c0006100004800000000000010408100000006000000008200000000020020000000000004008000101000400000000200000000004000000012400001000000030010000000000000008300010004000200000200000008004084040000004100000000000000400040000020000000000000820002000000000000008220000000041000020000024000100888000080000030000080000020020000000000000000201000000000488040000100000000408000400044000040080000040000000000000000000100000000000000460008000000000200281000000000000a40010008000400000400000000004000042220008012900008005002000000000000000482000000000400200020100000040008084400000000010090001400000006000000220840000082000800000000200100000200048000100280040020000002000004000000000000800000000800100000000080000410000000000080000000000000000100040000010100000020040000000000000000000400000001000400080600400000018240a00000004040000010020000008000000004200000000000000824100000000100010100403000002000040000000000002104000000000062000100000000000001000000000800000040410000082020000000010008c00040000041000100100000100041000000000000000800000000e0000000001000000008010000000200020000040000024000000000000300000400000000000018000000000000000000000008000040140004c00000000000000000200000000000000001008041004000220002000000000080000200000010000000000008080000040201000000000000800008100000040000000000001002004440000020000010100000080002008000010040000001000000000000021000000200200080000400004010400000000008000000080002000804001182008018000000080000000000000000000402400040000000000000100002010000060003020000000020000008000200002400020100802000004008100000000000020002000000084080020000000010000001108002000000004000c08000000800000000040000000002080100000000040220000040202000000000000000004000000001200180068000000008000800000000000800000020000000000000210000000000000000004008000000000010400000000002142000000080000000100000000020000000000000000400020000000071000000201000484000180000010800000000000000100010000000000000040100002000008100000000000000000000800000000002000000000004020040008000000000800000000200000000000000400100000008000000000b0041000010000000000000800008200000000000000000400000000000109000000a0008020000000000c0000000000000100000000000020000400000000000000000000404000000100001010001000000000000000200000000000000800000000200102002000000002000010000480000010000010000400000000200000001000000000080806000004000000800005000000000000000040000000000000002000400000000000001000000000000204010800040000000000480000d000000002000000000000400020008020000000081000080000080200210000011480000000004204000000004a018100000501001020000102000000600001020000000000000000401000081020088004010000000200800040000040000000200002080000000000000000000000000440000010000000002000000000000000000000000240080000c00001002000002000000001a000000001000300000000001804000000000400000000001000240000000020000000000000000000c0000000040000300000820080060000000001200000000000044020004004000800000000800420000000000001000000000008200a010001008000010001402000000000001008000000000008802000004000100000280410000000000002000000400000008000e200000800800180000000400000000200001000010000000240000300000000000000000040000000000000800000000000100000006000080000000008000202000008000040000000428203000000080000080000010000404000020000002010000000000012000020010000040101000000408200000000000000a0000021000010000c00000800000800000002001000000000c000000800000400000200000000000000a2002280000000000000020400000000000002000040420000000800244200108000000120001400010020000080011400000500008804002000000020800000800004000000000280000002100000800000400000100200311000000000002200000000800008000000000400020000000080000000004000a00800100000080000001000000010800000010100c80000100200000018010880000000000010a00040000001442400000000000c000004000000000008001400000000404004000000000000900002100000000000000202000244000008000000003000000400000400000200000001000000002000000804000200040200000000000040000002008000000000000000800000100010140000000008400c000200000004820000801000008240100000000001000000000000000000000010000000400004800000000000402000000004000400c08000000000030000000100000200000020028400000080000000000801000000040000080000000000000000020004000000000000010000000000002000002000000000110000800400000000002000000004000400000000001000000000200000000100000200001001022000000600200000000000001800000020080000000200000000000000000000004000000004000001001000190000004000100050000800004c0800000800008000400000000800200a00080628000000000440000040000000100080100000000000320040000000000008000000000000020000000000000800008080000000000200000000c00000080080004010000000000000202400000000000001940000000000000000000100001000000080100020000000000100000480000080008630220000000000060000040000000000000900040000001120400020010000003000000040800000000008000000004000000000000000000000000000000400000040000000000000000000000000040001000000000100010000000000001000000000002040000019020000046080000000000000000000000084000600000000085010000c00000000000000000040000000000000402404200000040002000800608080008100001802001200000300010080000002000000000020000000000000000000200000004010000000420001000008000001000010000000001000000000001028009000000200000020000000c000040020001000000000050a000000000800420040000000000000000008002000000000402000080000000000001200000000000040800001200000000000000300000000000200800000002000180000040000000000202000100000000000000000100000000000000400080020000080000000080000000020010000040000410000100040000000000000000000080400000000020000000010000000200000080040400002000000000100000000000000000000800000000000080000000004004800000010004100000000020000200000000080010440040040000000100000009000025200000000040000001008020000000400030000000002000000020002000000000004008000200000001000000000080000000200000204800000001000000000000000004000012000000002000000100000000000002010000000000200440000000000000000100000010000000402004000000400020000000010100000200418000100000000000000201020000000008804020080024100800000000400000000000000000000001008000000000010000000010000040000004000008000000000040000800000000000002000000016000400000000000010048000000000000000000000000010000020400000000000000000010004000000000000010400004000002000000000000080000200000000000000000000000000001004000000401000080000100000000000000000000000800000800000003000800000000000000000000000000000100800000100000400000000800001010000c000002000001001000000800000000000002084100000002400000840000000000000002800000000000042200000000400400000008000000000002212008000000008000940010000200a08218000000040000800000001000100000040006000400040003810000040000002090010200000000000000800000201040100120001804001104090006800000010020c80004220400000000101080100000000000200000020200000000000000000000000001200000000000100000400000000000001000000000000000210000000000000000010000000000000000000000000000000000000000000140020200000000000000100000000000010004002000000000000000800000800011000000000000400000000000000180000000000004100c00002002000000040200000000000080100000000000000000008080000800000040200000020000040200000100000000000004000000410000000000a00000000040020000000000000800000001002100000000108400000010000000000100012000000000180000002000080080200080008000000400200000000000040000000000000000000000040002400000040100108010004020000000040000000000410000001000000000000000000000200000000000000000002000000000010000000000080000000000000000000000000000000005002000000040004000000000002800000100000001000100000001002001000000000000005000008000000800008000000008020400080000000000100000000000000000000000000004008000000000200a800200100008000408200001400042000000000000000800500040200000180000144300001400000400000080000600000100000088000000000000200021000840040000180010008000050000000000008000400000000000800000000000100000000001080080000108000000081a00110000000000000000000000000010040020082008000040000140010080000000100008212001020000048110208400080028020000000204020080002000804010000400000000010000000000000204000010000010000001000002000000004080008002400800000000000020000000020000000004000000000000000040000000002000000000000001000010000800000000000000000000008000000000000020210000800000100000020000000001000800002000000000000000020100008000040000400000000000080000040000000000000000800088008000000200000400000000100000000000000000002200000058000004000000000000010000004100002020010000044004000100000010000000004200000800000000000000008000000100210410000000000000000110000000400000000000001024000010000208010000000040022000100000004000120000008002014001000000000040004000200208000820014000001008000000001404100000000004000102000600800000400002000000801000008000002000041008000400000400000000048000004020001000000000000000008000000000000000000800080400000008000800000000001000c000000000200000400000000000000001100000000000840000008021802008000420000000000004000000002800000000000002000001000000600000000000100000000000010000080900000000000000000800020000800002000000000080420040000000000000000000000000000000000000020800010244010000000000000000000420208000000000084100000000200000000000000000200020000010000080000100000000000100000000000004000000000004000000000000400004000020000000000000004000401000000000000080000000800000000020011020000000000044000100000008002000004000000480040000000001080008204000200000000000000080000001008000008080010001000000400000000240001000000009000202000000000000008088000800000000000002020180000100400800080001080002040000004000400000000000100100000100010000080021420080000800080000000000000000000010000800000008004000000e045200000000408040000400021040000000001000004000020000100000000080000080020010000418000010000000460000000000008000400000000000040002080000000100084000400020400000000400000000000000000040000012000000000042000000000000108004000000021200000000000000000000000000008000000400004000000000000000000000000000000000000000000000000008000000000000000080000000000000001000000400800000000018000000000010000000000000000002080000000000000201000020000000000000c08220100000000020000000000004400000000800004000004402000002000000400000000000000000000020000000000000000000000009020010000010100000000000004000200050200000c000000009000000000000000080022000002000000000001000002000400080000000000000000000000824000000000000000000800000500402012000000008000411000000000000000000004400000080000000400000000008000000008000000000c000000004000200000400100000000001000000100008208000020000000000000000040020004000000000004201000000000000000000000000008000800000001000000010000000000000010080040008000000000004000001000000010002000000002002000001000000000000000001002000000000000000200000040001000000002800004000000002000900000020400002004000000000000012100000100020000000000004200008000000000002000000080000000010040002004000008000002400000000000008010008000001000000400800000000040040000000000000000000000000000000000000000200500000000000809040100000100200002000000800080008008000000000000000002000100180000400000000000000000000000004080000000000008100800000000000000000900008000800000000020000010040000082000000000000080140000000000000000000001000000080000200000000000101000000104010000088000000000001000000000020000000200000200000000001010000000100000040800001000200000000140100008000000000400c000001001801020000400000004040000000202001080000000a00000000000100001000080200024000000400800040000000100840000000000000000004000000000082000002300000028000000800001000000100801800000200400000000000001000000000000601000004004000002400800000000001000010800100a00010000000100000000088000400000000200180000010060004000000000000000001000100000001000000000100000000000020001000000000088020100800000010000002000000000000c0020200000001100000000080080020040000000000000802000000000000000000000080000000004100200008000000040000000002008000008000000000000000000000000000880200402000020000000000000000000000800000000080000000020000804000000000000000000000040000008100000000000c000040000000040000000000000000040010000000000000000000000004000040000000000004800400800000008000000000001020000080000004000000002000100000000000000000028000000010040000080000000400004000000000000000000004000800000020419040000000000020000001000004000600000000000000100000004808010000000000220002000000004400004c004400000002000000000000000000000001000000000000004010000000000800c000000000040100000000040200000000020004000000001000002040080000020000000200000000000000000010000800001000a6001004000000a2000000000006000000002000001000000000080000000000080000002a0000000000000000010000800000000080000000400000010400000000080044000002000000800010000000004004100081000008000400004000120000000800004000008100080000000020040080000084000100020001000020021000002002000000001000004000041000000800200100000000000820000200000000088000001200080000200000000100000000100000600000000000080000000000040000001010000000000000004000000480000000000000000000000020000000000000080810000010010001800000000080000000000000000000000000004000400000001002001000100004000204002000000000000000000000000200020002004008800008001400008000088101000004000020010042000000000000000401000000200001000000000c002004000201040000002200000000000000000401000010001000400000000010001000010010040010010000001000000080880004000100c00040002000001008100000000200020000000000004020000000001000000001000400000000004000100008000808000404090000000080002040000000002028000002000000100000400100000004001020080000800000008000400000080000000040000000020004000000000000000000000000000080000000000000020000400000000080000000000010000000000000200000004000000000040018000000000402000001000080000000000000000000000020000000088000000000001000010000000004040400800000080000000000000020000000000000000008000080008000000000000000008010000010000000000008020000000000010000008440000000400400000000000000000008009400000001000008000000020008000040010000000000040000000100210000000000004000200000400011000000000002000020003000000100004000008000c00040000000080000000000010008012001008040000040104000000008000c0000000040000000000000000004000000000000008000000000000020000000000004000000028000000000000000000000800000040000004000100000000000010020800000000004020000010080800080000080000008000000000c0000800000080000020000000000000000000840420000000000200000000004400000000000002000000000000000001000000000000000000400200000000040000020080100000000008400000000000030000800000010004002000000000000000004080000002100000000000000000000100050000000000000000000000000000011000000000000000000404000088200000000000100000000000001004200000000000004000048000102040000000010008000000000200000000000800000400440828000000010000080000080000050000000008040000400000000000001200000800000210108012000000000000000000000000000000000000000010000000000002000000000000000024000000020004110001000200000000000000100000000080000010040000040000000200000200000002044000020200000000400000000000100000010200002000100000000000000080000000000000040000000000000000200000000000000800000000000001008804080000000000000008000040000000000400000000000000010014100000400000014002000202402080000000000004000000000008000000000801020000200201004001040000004000008100400200000020000000400000000000001000000000000200000020000020000000000400000000e00000020000000000000004020000000000800000008000100100000000000045000000000020002000080002000008000000000181000000002000200000008000041000000000000000000000000000000040000000000000000000000048000005000000000040001000200008002400000000000000000000000014000000000000000000000000000000010400022000000000000000004000000000000000020000082000080000000000400800000000080040000000000000101000002001000000000080004080020000022800000800400020000800a00000000000000000000000000800000000800000400000102020000000002000000000000008000000100008000020000002000000000000008000000140000000040000008200000000000200000000000000200040000000000000000000000000000010000000040204010000010000000000080200000000000000122000800000000000000008000000000000040000000480000000000002000002000000001000000000004000000000080000000000000080000000010018060000000100000000012000004000800001000000001000004040000000800000000000000000000000202000000000000400000002000000008000008000000800001000000100000004000000600000001000080000018000000000000002000008002000030480000000000a00800000000000002001000000000400000010040000000000880000000000800000000000000000004000200000008002000800200020000100020006000004000000000000000000000000080400000200002000000084800000000000000000004000000401200000000000000000041100100408028000001001010000200000200020000000000000000000001000000000000000020002000100000010000000400100000080081000800040008000002024100000002400000060200080000080230000a0300000000000000000020000000004200001000000000000004004000080020c000008002000080000000400000000000001000000004000800000000000000000044000000000000100000800840000004000800400000000050001000000000020200010400100000000000800000208000000001000000000008000010080000040000040000000001008000000000000200000000040000001000000000000000000090082000080000000000000000002000000000000000000800000000000000000000200000040000000000000400000000010000000000000000100200200000000000002000200000008001000000000100000040000000000a000004000000000080000000000040000000000000000000400000000000002100000000000008000000000801002000000000c00210040000000000800000000000100000000480400000000000000000000000004200000000080011020000000000200010804000000c00000000000100000000440020000000000000200000810400000001080003000200000001200801000100000000100088000004010000208000000000040000402020080040800000000080000000000000300100128000040060000000010020080800000440000002008008000000000028000002000000000000010100000004490000000000000000002000404000000010000810000000000002080200000000000000800004000200100800010000800040000000100800000800000000000000000080420000000000000004000400000000200000000020000008000000050000000000008000000000208000000440000000280010040400000000080000000000090000001000000000000000000000000000000000000002000008000000000000000000000400000000000000000040000000000000020000000040000000000000000400001000000000000000000000000000000000000000000000000001100100000200000000000020002040082000000000000000000004000004000000200000000002000080000000000000000800400000000004000000000004000012000000000000000140000040014000400020800000800000000880008000000020000020280000000006000200400004000050000000000000080000000000000000000000080000000008000080008000020000800024000000020004000800000051004000001000100000000000020000244004000004400402008000000a000000000000020000000000006000028000000001000080000000001010000000000004000000000000c00004000000000000014000020000002000000000000000100000000000000080000000000000000000000000000040000000000000000000000040000000000010040000000000000400000000000004000000000000005000280000000000000000880000000000000000000140000000000000000000000000008000000000000004000000401000000000200000048a000000000018000400400000400000000000008000100000080000000001000004001000004000000040000000000000000000000100000900400a00000200000022000000000000400040000600000000000000000000000000002008008000000000002080000000000000000000002008080020000200090000002004000000000000001000400400000000008020040011000000000000000c000002000000000c000020000000200000080000000000018000000002000010200100000000440000004002008402002000000004000100010200010000000001006000000000400000000009001000000000004000000000200800000000040800000200000000000000000d000000000000000001044000000400286010000000000802000000004000000000000061020002060000000100020000000000000820000000000008080000000000000000000000080040000000000000004000002000084000000400000010010000000002000020000000000000000000004000004000200020000000000100000000000010000000000000000000000400010000000000001000000000400000000040200000000000000000800000000000000000000240000000000020000010000000401000000010000000000004000000000000040000000000000000100000002040002400000000000001000800300000000000100000040000000000080000000400000000081000000000200000000000000000000000000080204000000000000000004880000000000000000150000040000000040004000000000120000040000020000008004000100000000000000001006000000008000000400100040000020000000000200000000c0440000000000080000000000000020000021804000210000004000020001000800000080200004000010000060000000148000200000000001800000000000010000022010000008000008040180000001200000040000400020200000000020004100000020000020040000000100c8000040000841004000000028020001000001000000000008004008000000000c00000000000000200040800000000000000000000010004080000000000010001500020102000000410000400000020000080000001000080000000401000080000400000800000000000010080000400000000000000000000100010104000000040000000000000000000000010000000000008000010008000000002000001001000020000000000000400100000000000000000008001004000000000000000100000220000000000000400800002000000800000000000012000020000000010000000200000060000000080008000000000000002000080000000000000010000000010140008000000000000800200000000000000800000000004000000008000000020800022000000000004000000500100080000000100000000008000000000000000200000082010800000000020000100000100800000000080010000000020000040000000000004110000000040020040000000000048000000040000000100002000000008000008000000000001008000000000000400020000000000000001004000004008000030108a00000082000002000000008400201000000000200000000001000000000004000080010804800000002100000000010000400000000000080000000002000200000000000000004000000000000000000000000400100000000080000001000008000000000000000000000000000000000000040000000000800800600010000000401000000000000000000000000000080000000000000080000000000002000000200000000000000002000010040000002800000000000000050000002000000000100003000000001000000000000010008008000020000000000000280100001020010000082024000100000000c0000020000000000000010000008400080040000080000008000000000040000040000000000040000000000000000400000000000000000000000021010000000000000000204000000000000000000000000000000008800000000001100c00000000000440000020004000000000000000000100420000000000400002800022001000000000000200c00000020000000010000000000000140000000000008000104000008000000000000000002000000000000000010000000000000000000000020000000020004000006000000100000000000000000800010000000000000000000004400000100000000000000000000008000200040200040000000400000008004000000000000020080000010008000000001002000000800200010000000000011000800010000000000012000000002040060010000000000a00000000000000400000002000000000020000021000001000000080100000000030000400000000000080001000000001000000000002000000000000000000002000000000020000000000000000000000000000004400000000000000000000000080000000000000000000000000000000000000000100002000000101800010102000000000000008000000000000000410000000080010000000000800000000000000400000000000020002a0000000000000088000008000050000400020001000000200000000000020800000800000000000000000000000000400000008008000002000000000000000000100000000080000000000000002000400000000000000000000000000000000000200800002201000420102200000000000000800000000002100000040000200000000000000005004000001010000000000000000000000000000000000001020000000000000000040000000001080000000000000000000000000000000000000000000000000000000000000000044000000000100c00000080000000000000000040000000028000010020000000009000010000000000002000900020000000000000800120000008000400004000000000020000000000000000000000000000000800000001080000000002080010000000000000040000000000008000220000000800000000000000000000000000000000000004004000000004420040100000000000100001400000010000000042000002000000000000008000008000001000000000000000000020000000000000c00200010000040000080000000800000000000000000040000000000100400040000000000002000000000000000000000000080081000000000400000000000080000000000040020001000000000000000000000104000000000000000000400000000020080000000000000880000000000000000000004000044000180000000002020010040000000000000000000000000000000000002000400000000000208040000000000020000000000004000000082000020a00000020000100800000001000100000001000000000000000000000010000000000000210020000002000000000000000000000000000400000000000000000001200000000000000100000001000880000000000000000000080000000000000120400000200000000000040020000400140140000092020020044800010000000100000040001000400008000000080000000000000000001040010080000000000000000001004002004000000010000000000002800002000400000000000000000080084000008040000800000000000000000000000000000001000000000010040800000000000020200000000400000102000000000000800010020000000820000000000000000080000000000000000000000000400000000000480400000000400000041002000000000000000800000000000000020000004000000000400000000101000000000001002000000000000000000040008040000290200000000000800000000000102000000880080000000080000c00000100000000000010400000000000080000001000000000082000000080000000100000000101000000000080000216040000400000000000000000000800000002000110000000000100000001000000000080000000000000001000000000008020000000000420000000000004000000000000000000480000000000198040400000000040000400000008000000100102040000000000000002001000000000600000000000000000400000000000000000c08000000000000000000010000000000001000002000000000000000a0040800400000080010040000010000008000000000000004000200000204000000002010000001001000000000000000000040000090000000000000000000000000800000000000000008000000020000000440000080004000000090000002000100000000000000000000004000080000000000308002000000000000800004000008000000000000000080300000000000000000000000000400000000000000040082004000000000000000000000000100000000020000000000000000000400000000000100000000000000200000080000000000000000600000000000040000000000100400000000000000100000090000200001000000220080000000000800000000000000000000000040001000000200100000000000020000001000000000080000002000000010000002020000004000000000002000000000000000410000000001400000020200a200000000400001000000020800001000000800000000000000000080000000004001000000000000400000000400541000000020001200200000001200000000000000000000808080000000404000000000000000000000000020000800000082000004002000000100010000000000002000001000000004000000c00000c0002400000000000000000000000000001000008000000000000000000001080000000000004000840090000802000400000020400000000000000002000000000000000000000000000000010000000000000000400010000000000800002000000000000200000000000000000000000002000000002000000000000000000048000000002001000000100000000040001000010000040000000002000000000200000000000000011000000000000000000000000000000080000200000010008000000000000000000000000008000000000000000000000000000004000200000400000001000040000000000001000000000000000000000080000200000000000000000100000000000202000000080000000000000000100000000040000000000000000000004008000000000000000020000000000800000000000000000005040000000020000000000000100000000000000000000000010008000800000800000042a000000101004000002000400031000000001000400000000600000000002000000000a000000020010000000000001000000000002080000000020008000000000001000000000000000000002000400000002000000000000000000008080002040000080080000000000000000000010000000808000020000000001000000000000000000000002000000000000000000000000000010000001000010000100000000001000010000010004000000000000a100284000000020800000000080000170000018000200010040010000000000020000000101000000000400010000000000008040000000880008000000000000000000000000002000000040000000000000004002000000100080000080000010000000000008000002000000010000100100000020001002000000080000000488200000000000010002004000000000000000001000080000009004000404000000800000000000000000000000028000001000040402000000000000000000008086006000400004000000040004800000400000002000000000800400000000002000001000000000020808800000000000000000000000280004000020002800000101000100400000000040010000000001002000400000000001000000080800004000002202000800000040480000004000600100010001008800000000010301000002100000004080000408000801200000000000400200000010080000000000000200000000000040000508000000000000400800000000080001000400000000000000000000000000020000000000000010000001000010000000100000800200000008002001000000100000000002000000400000040080000000000100400000000000080000000000801000001800000004000400000000a0008000000000000000000000040020400000001000000000402000000000000000000000000004000008004000000000080000000000000000000000008000000000002000c00000000008000040000401000000100000000080020000000000004000000008001000000400000020000000000000000100008000000000000000000118800800000024002000000000000008000000000010200000000000000000001000200200000100000040002100000000000000000000200600100000000000000000040010000000040000020000000400004000004000200001000000002000100000080002000010000000002008008000000000006084000000000000000020000000400500000800008000010000000000000800000000000020080000000000200008000002000800000000000100000000002000000140000000028000500000000000020000000414001000000084000000100000020040200280040400200000a000000400001c0000000000000000410000000000000002000000000000000000002000000008000000000000004001000000000000000002000000000000800088000000000000881000000200000000012000000008004000080000024080010000100020028000040000000000000100000000000000000000040008000008000000020000000000004000000000000000000000200800000400000000020140800002000000000002008000000000042080000200804000002100000200000000001000004000080000a000100400000000020001404000000098200800008010000000020020000000a00004000000004200000000400040802000000000100011800401000000940000000000008000000000000000000000000000080000000002000000000000800000000000000000000000000800040c0100000000000000081000002000000000000000000000000008000000000000000000000000100002000000000000800000000000000000401000000000044000000002000001000000000000000000000000006000000000004000000800000000000000000000000200000000000000000800000400010040000000000000000080000000000000000000010001400000000000001000080100400a0000000020500018000000000a08004001001200000000000002041080080000000000000000400000400000000010000900008001000000000040000000000200100800000000020000040000000004000100400000810050001000002000000800000000000100800000000040020050000200020000008000001880000800200110080000000000000400000000101000040000020400000000000080000000000000000100020200100000000000000900000001001000800240000000002004000008100000000000000400600010000080000000000400004000020000100100041000080020000120800000800050400000000000090040008000000000000040000008000610100000000000020000000000000004000000050000010080000001002800000080000000000000020000000000000000000410040160000400000102400000004020004002400000108000000004000000080000000020000200000280000040000000000000000001002008000000000818400000000001040210000000000420002080000000000000000000000800004004000000000001000010200000000000010000041000001000c0000000040000100000000000800400020000002004220000000400044000000000000100004008000020000000000000000000600000000000080000000000000040800000200000000000000000006002000000200000000c00080020000000000008000000800800002040040000008000000000000008000001004000000000000000401000000020001000000000080200000000011800000000000002800000100000400011000000000000000000000000009800000000000000400000000000000000000000000000000000000000800000000000002000002040002404000000000000020100500040000000010400000000000080000000000000000008000000000000000000000010200000000000040001004800000100000000000000080004000000000000000000000000004800000000000002800000200000000000000000000100010000000000008004000000000000008000000000002000000000000000000000100000000000000000000081000000020000000011000000041000008020000000000000000200000002000200031800000000001000000000000000000003000000000040000000000800000000081000000000000000000000000000000000021000020000000080002000002010000000000000040000000000080000000010488002000000000000080040010000000400000000000000200000000000000000000000000001004000440001000004000002000000000000400000000000000000000000000000000000020004800000000100000000100080000000001020000000000000400000000000400000020010000601400000020040000000084000000000000040000080000014008000000000040020000800048044000000000000100000000000020000000000020000000000000000000000000001000000000000000000000482000000000000000000000000000008000000000404800410021000000008000010000800000010000004000000000200000000008001000000000220000000000004002000000180000000000000020000000020000000000080000000000002400001000000000080008000000000001000002000000010000000220000400000000000000000020200000400000000000000000400008100000000240000600000100000180000002000010400000040080080008020000008004000000000080000000000000000000000000004200004000020000000810824000004002408000000000000000000000000000000000000000000800000004000000001000000008000000000000000000000020000000400000040020001000000000018260000000000004001004000000000008100000000000200000010000000100000000001000000000000400000000200000000900000000100000020000000000800000000000002000000000000400000840000000000000180000000042800c000000000000a0000000000200000000020000000000002002a402002100000000000400400000000049000000000c10100000000000000000000000000000000200004000000000800000010000100000000000001000000000000000000000000040000000020084400000000018000000000020000000001000001000010000002002000000012001008000000000000000000208000002000000000000200000000000000000208100080000000010100000000008000404420010000082000040000000000000000000020002000000000000006000000008002000008800c0000010400000000000000000081000000000000140440000200000001000000200600200000010c000400000081000001024000011000200000000001004402200000000000000000040000008400000100000000000020000000020000000000002000800020000000000000200010000008024000000000080440100000000000000000000080001002000000c000020114000000002080800000100018002000000101000c000000000000000a26000000004002000000000000c0000000000000400400000000001000080000400200000001000000000000810000001200400000000000000140200000200000120000000000020000000002102000100000040c00000000900180000020002002400000020001080000000080000120800010000000080000040020010000000400100000000000040000042040008000000400000020000000000008000000000010000000000000000000000004000000000040000004800040400000000000800000000000000400000800000000000100000000002000000000000100000010000100080000000004000000000000000040000010144000200004000400000000010001000800000000000005048000000004400000000000080000200000000000000000200000000200000000041002000010000100000100800000000000cc0140000000080020400000008000088000004040000000000000000000020000000001008082000000000010008000000000000000400100400000000000800000000000000000000000000000000000000000000000000000004000400000000000280100080000001000000000000000000004000000020000000000000000002000000000800800000080200000000020040000000000000000000000100000002000000000000000000001800000000000000400001000000080000000008000200000040000040000000000000000000000000000000100810000000000000000000080000000000010000400000802000000000000801000000000001000000400000000000000000000000404800000020000000000100000800000000000000000002000000000000000008004008000000200000000000800000004000000000020000000800000000000000800000100040010800000000000000000048000000000000100840000000000080001000400010200008001000048000000200000080000000000000200000000000040000004000004000240010000000004002000000000000000000000000080000004000000040000002000000000000000000000000000000000000200000000000000000000000000000200000400000000200000400000080001040000008000000000000000002000008000001000000000480000100000000000020000000000000000000000000000112000000400020000008000000002000000004000002000000020000008000000000000420000002000044000000000000000000000000000000000000000400020000000000000001000000000000000000008000000008000800081000800000000004000040000000000000000000200000000000000080100000800040000000000004000000000000000000200810000000000000001c00000000000101000000000000a2000000000000800000000000002000000000000400000000000004000000000000000008800000000008000000000000000000000000000080000000000002000008000000000020000000000000000100000000040000000400000010000000000000000000100000200400000000040000001000000400120000000000000000000000000400002000000200000c002000020040001000000000000088000000000080000400005000040010000000000800000002000000000000000000000a004000040024000020000000000004000000000020000000000004020004008000100000010000800000000080620000008010040000000000002000000000000008000000000001000008001000000000000002800000020000041010220100000000000000000800010000100000800000010040000200010004000000100800080000000000000000000000000000000004000008000000000100000000000010000000002000010000000000000000020000000000000000000000000000000000000000000020000020000000080002000000000800c00000000040400008000008000101000000000000100004000080010000040000000000000000040020000000200000000000008002600000000000000000008000000008000000000001000000000400000000a00000000000000006001000000000010000001000002000102000001202000000400000040004000080000000000000000104000080000010000020200200000000040000800000400100100000000000000000000000202004004000000001000002000200040000020010200000000400010000000000010000100080000002400000000000000000002000300000000000040800a20000000100000000400000200000000000000020000002100000000000400000000000000000600088000000020000000000000080100000040000200000004100040000000001000000802000000000000008000000000000000000001000000000020000000000000000000400000000000000140004000200000000010000800000000000000000800000000000000018000000002000000000000000021800000000008000000200010000000000000000000200002010000000000000000000000000000000400000080008002200200800008020000000008040018010000000000000004000200008000040020000000000000002000008000002000000000400400000004000000000000000000000001004000100000005000000000000910048000000000000020000000000000001000000000000002000044000000200004000000000000004000008000000010000002011000000000000004002040084004800408008440001001001000012080000000000000000000022000018000004000010000000000000000008000001000000000000000010000000000100008124000000080000000000100080000002000010000000000004012000200000000000000000040000000000001000080000000004002000000000800008001000000001000000000000011400000000200000000000000000004000000010000500000000001000200200000000000000000000001000000200000090000000000000000000000000000010000000004400010000000000000000010000600240000000001000000200000400000000000000000000080400000008000000000080000000000400001800040004008000000040400000800100101000000080022000800000002004000400000000100000040108180000000000840100000000000140000400000020000080000000000040208000000000040310000000000030080000000000002080000000000000000000000200800000000000600010000000000200020020000000000020000000000000000001000104200400000800400001000000080000000000008000000020000000000100080040000402010000000008000000000000000000008020000000000040200000400208100000c0000002000040000820200001040000000100004000000810000804200100000100000000000000000000000408000000000180000000000000000001080080000000000280000080008040000000000000000000c00000000020080000000010040000005000000108100000000020000000010000100000000000408204001000001020000000000044400000000008000000000000020001100000004800000400000400000080000000000080040000000100000000010000000000400000100000000010000000000080200000002000000000080000004080000000000000004001000002000400000200081000000000000000001000000000000000500002000000200000000000000800008000000100000800040002600200060000000000800200000000100000000000000000000080000000000000000000000000000840000000001000000000000000000000000000000000000400000080000000000000100000000c0000000200008000000000000000000000108000000000008000100000002000100000200000000000000000010000000000100000000002004000000000000100800000000000000000200000000400000000000080000000000000200000000000000020020000000000000000000040400004000080000020001000000002000000000000000000080000000001000000202000000800000000000800000000008080000040000000000000120810000000020108004000000000000000002000000000000000000000000000000200080000000004000220408000004040500000001000000000000100800000000000000000000000080000000100008002000000400000000400000000000000000000000040010800000000100100000000020000000002000000000000000000000000042000000000000000001000080002000020000000010a0021200600400000000000000000000000000000408000004000a80000000000000000040224000000000002400000000008000002100500000000009000600000001000080000000004000000000000000400000000000204000088004000000040020000000000000090000000040000000000000200000000000004200004000300000a0004000000000000010000000002002000000000000000010000000000400000000020000042000000000000000000400420200008001010000880020000002000004140000080000820000080000004008000000000000008000000000000000100000000000800210100000008000000000000040004008000000000080000000004106200000000010040000000000200220010020000000040000400010008000000000010000000400010008000001000000000080008200000041002000c20000000000100000008020000001000000010000040000000001004041000008004040000001000800000000000000000000104000000000000220000002090080010000201000000040000000000000000000000400400000000002404010000800000060000000080002000000000040000200410000800000800000000010180000400010810040000000000004000200000000000000800000000804100218000002000000800000000000101000000001000000000000000000004000000008000010000220000002000000008000400021000000000002000000000000000040100000002000000c042010000000802000000000000000000000000000020000000001200021100000000000084080000000410a20004000000000000208000000000000041000000000180000000000008002000000000002008000008010001004002000000044000000000080100000000200020000000004000000000005010000000042302000000010000400000000000000000000010000002000000000000202010004100000800000000010000000000800000014000010000400a010001000000000040000042000008800002000100000000002000004000000c00200010000002000802000000400000000000000100010000000000000000000000000000000000000000001040000002000001000801000080000000000200000000000004000000000030001240001010000004102000000010800102002000000000000200000001004010808000000000100020000000000086000000800000840000000040014400000000000080000010000000200000000000000000000001008000040000400040200000008020000060000020000000000004000001000000000080000000000001000800000000000000001020000802000000000008000000200000000000000400000000010000000040000000000000000000800100000000100000402000000000080000400200010000000080000000000000000200200081100000000008004080000800000800000400000000000000000000000000008000000000000900000000000800000000000000000000000000004002080000100002000000000000000000400000008000000000000140000022000004000200000000080000100000000000000220000000000400000080000000008000000041000000000000100000110000020000080040100000000008000000200000000020000001000000000000000008000080000000040001180000500000000000000000000000000000808000000002000000000000002000000400000100100000200000000000000080000000000100000000000000010000040000000000020000000000000000210001000000000000030000000024008000000000080000000400018000000000000000000000000000400000000000000000000200000000002000100000000000000000000000000200008000000000000040002000000000000000100000000000800000000040000088100000004000000000000000000100000000000000010000800044000000000000800000000000000000000000000400000000800800000000008000000000000000000000000000008200000004000000000008000000000001000000000000000000000000000000000000400000000002000000000020000000000800000000002000000000000000a000000000080000000080000120000000000400002000800008000000000001000100000020000000000020000000000200000000000040000080080000000010010000000040202040010000000108000000000100000002000000000000000000000000000000400000000000002000000004801000000000000004000081000040800000004400000100000400020000000000000000003000010000000000000004000000050000000a0000000000000000008800010000800000000000180000000008000000000000010000000208000000000000020000000008000000000000040000004000000000010000000000010800000000000000000000000002000100800200000000080000000000000020008000480001000040000000000000000000000100000000400000000000000000080000000000000000000000020100004000080800000000001000000000000000000000004100000000401000000000042000200000000000000002020000004002080000080000008800080000001000008040000000000000008000000020000800000240002000000000000000000040000000000000000000000000094000000000000000000000000000000000000000100000000800002100800000000000000040000010000000020000001000000000410000000200101000000800000200000006000211000000000000050100000000008002000000000000000000000000100000000000000400020000000080000000000000000000000000000000000000c10002000000100000000008400004000000000002000000004000400040000000040000000020800020000000000000000000200000002000000000000000000800000400000000048003008000000000200000000000004000001000000000010000002000000020000001000000000400000000080000100000400000000000000000120000000000000000000000000004000000000004000000000000000000000800008011500800000000000000800000008000800000100000001000000010000000000010000000000440040008000801000000000011a000000000000020000000400004000000000000000100000000000010000000010040000200000000800000000000800010000102000000020000000000000020000000000000000000040600000000001000000000000104000000200080802000000000000000000000800000100000000000200002000000000080200000400000000000000000000000000008000000000000000000100100010001000000000004000000000020000c0004081000004000000000000000000000001000004040000000000000000000000001000000000000400210100008000000008000000000010040000002000408000000000000000000004000100000201010000000040002000000000010000001000000020000400000000000008000002200000000800000000000120000080010008000000800240004000000108610000040000000000002000000000000000000800000010400000080000010800000200000400400040010000000000604400010000003080000000000300000000020000000000000000000000800020000200000000000040000000000400000000000000100000000000000000000008000000040002040100000000000000400082800000800300200400810000040008000020200008001000000000000000000004000000080020000000000000200000000000000000010000000000000000100000000000000000000000800000000007000000000800040000000000000000001000300000000002200000000201000000000000000000000800000000040080000000000100200010000000440000000004080000000040000000000000000000000000000004000000000000002000000000000000008004000402c00000001000000000080120000000400000020000008080000000000040200000000804020010000000000100000000c0000004000000000000010000000000022000000000000000000000000000000000000000100800000002000084008000800000000000000000000020000080020000002010200400200000000000200000000000000000001000000400000000008000000000000024088008000004000000000000000000210000020003200900000000000100000000000000000000000000000800200020008000000000002000000000000000000000002000068000008100000002000100400000000200080000000400000800000000200100016000000000000080000004000000000000200000000000000c000000000001000000002000000000000000000000000180000000000002400200000400000000000008010200000030000000000094400000400000000000040000000010004008108000010011000000000242000040000008800000000800100000000002000040008000400000002030000000040004000000000000000000001020000000000201000000000000800000000000000000000044000000000000000020010000001000000000000800008000000000012000000900020208000100080041001400084000001000002000000080000000000000024000000080008000000100001000000000000000000040000000080400000400000000000200000200000020000008000010000204000000000000000000000006004000000080008800004040000040050010000000010082000800c000102000000600400000020200000044000000802000000000104104000000000010000000000002000000000000000000000000002000400000000000001000000000100000000000820000400000004000208000000000000000001000000000200001000000000100000000000000000100040000004000000001000040000000000000004000000000000000000000000000000000000000008000010000000800020004000000000000000000000000000000000000000000000000000010000000000000000000000000180000000100010000000002000000000400000080000000000000000000000800200200000000001020000000000000000000004000002860000000000004000000001000000000000000000000000000000000000000200001000000000820000000008000000000000000000200000002000000008180000000000000000000200000040000001080000000000000000002080004000000000200080000040040000000002010000000000000000000200082800010000000010000000002000000000000000000000000100000400008000000000000000048000000000000000000000000000000000000001000000008000000000000000000000040000000000000800000000000000008000000100000004000002000000000200800000000000080000040000000c0000000000000000000102000000000000020000000440020000000000000008000000000000000100000000010000044000000000000201000800002000040100000000000000000000100000000200000010000c000081000000020004000000004000800000000000000000000000000000040000000000000900100000000020000004000000000004000000110000000008010080000080100000800800200000000000040000000004000000000000000000000000000400000400000041000000204000200000000000000000000000020010000000000000000000000000000020300020000000010000000000000000201002000000010000000000000000004000000400000000000010080008000000001000802000000800000000010000000000000200000000000000100000000400000000004010001020040000404000000000000000000000000000000004000080000240080008000000000280000080000001100010000000000000000104001040000000000000180000000000020000000000000800400000000008000000000000000001007000800000000000000080000100000000000000840000000000102000400000810014800004000000000000000000000000200400000080000400000000008000000000000220080000800004000000200040000000000000000080040000000000000101000200000000240000000000000000000000010000001000000000000000000000000000000004000000000000a0040000008400000000200040000000000000001000000000008080000000100000004800002000000004000000800000000000000004000000080002010000000048402200000400008000080000000000000800000000000480000000000000000000000000000000200100000000040010002000800000000000000000000000000000020000080004010000008a80000000410064000000000004000000001200c0002000205000000004000800000000000000000000000008000000240000000000800100000000002020000000000421000020080400000000000000800080000800000008000000000000800000008010c00200000030000100000020040000000040000000000000000000000000000000008000080000000020200240000004008040000800000002013000000000002000220000406100000000000000000000000001000000000000200000000000000100000000000010000000000000880000000000010000000080000008000000000000040000000000000000401000000830000000000000600102008000000002010000406000400000000000008800000100400420000000640004000000080000000000000808001000010000000000000020000200008002200040800000000000100080000104060000000000188000000000200000000000000000000400000000000000000000041040804000800000000000000000000000000000000000000000000000000100000004080000000000400c000000000000000000000000040000c0000000000000000000000800000800000000000000000000000000000000000001000000000000000000004000000000000000000002100000800000020000000080000000000000000008000008000000000000000020000000001000000000000000000000000000000800010004000400000200000002000000400000000010000000000000800000040100080000100400000000020490010008000080000000008080000000400000000000000022000010000000000000000000000904080008800000010000000000003000000010000004000100008000800000002000000000000000000010000020000000000100080000000000000200000000000040000001000000000020000000010010000000000000000202000000000000000000008040010006010000012040000000000088100000000000000000000800000080009100001000000004000000000008800000000200000000010000800000020010000000000800100000000000000000008030000000004010000000000000000000000000000000000000000000800000010000000000000000000000000000000800000000000000000000000000040000000008000000000120000240100000000800000000000000810000000000000000020000008000200020000000000200000000000000008004001000001000200630000000000000000010000c0000000800008000020000000000000000000000000220000800008000001000004000000011008000000000042000000000008800000000200000008002000000402100008000000000011400080000000000000008000400000400000010000000000000010000000000000000400000000404000000200020080000000800000048000100000000220000000000204000008002000000000001100000000000000000000000080000000000800000400000180000000000000001000000000000040000000000040000020000000000002000000000400000000000400000410000000000000030000000000000000000000000080000000024000000000000000000001000000000810010041000080040000000080000100000004000020000000080040000000808000000010000040000000000100000000000040020002000000000000008000008000080000000022000010000004000000000000400001000000800000000000002200000010000000200801000000000000000040000000000000000800080000001000200204020000000000000000000000000000000000000000000000004100040000000004400000000000090000000000000000100000000000000001000000000000000000020040040080240000000008000000080000000000000000000000000000000000000001080000000000000000000000004009000400000000000100000000048c0410080000080200000000000040000000000000000000000000000014000000200008000000080002000000000200000000000002010000400000000000000000000000000000000040010000208000001000400000080004000000080000801020000008000000000000000000000000000000000800010080000200000000000000200000004000000000004000000000000000000000000000000000008200c00000000000000090000000000000000002004100300000100000000100008000000000400004000000000002000000000200000080000000000000200080020000040000000000000000000000000000040000000000000020000000000000002000004000000000022000000000000000000800000000000020800000000000000000080000000000000410000000080000000000000000100000000000000080008080002400000080002000004000008020080000000100000004000000001008400000000000001204900000000000000000000000000200000400100000000000000000a00001000200202010008000000480100000000008000420000010000081000000800020000000000000000000000010000400000004000000400000000000000000000000000000001080000400000000000000100104008000000080000000000010000000240001000000000100008000800020100000202002000800000000000008010000000000000000000281000080000000001000000003200004000000200080802000001000000000000080000000000000000c000400100000020400000000004000000000000000000040000000000040200008000004000800000000000100000000000000000020000200004040000020001000000000000200800000000080800000000008000000000000000002000010000020000800000000000000000200004000000000000010000000000002020000000000201000200000000000000040000000a020000000200000800000000000000010000100000000000000000000100000000000000000100000000000000000000000000001000000000000002000000002000000000402000800000000200040000000020001800000000000000000220010000000004000000100201000200000c0000000010108042000000000000000000000000002080c002100000020000000600000000000080000400000024000000010000000000000004080000020010000000000000200c000020000008000000080001000020030008000000000400000000000025000800001000200010000000001000000000000000280000400082040820000000040100000000400000400001000000000040008000080000900000080040020000000000000800000008000000000000020200000020004000000880000000000000000000000100000000000014000000000003000000004040008001000020001000028000000000022800040000000008000000000001000000010000002000000040000020000008020000000001000000000000000000000000000000200000400000000000000000000000000000000004000000000400000001000000200080000000800001000020000110000000200000180004008000004000002000000100010000001000200000402000000000000000000000004000000000000000000000080000000002000000000100040000001000000400000000000000003140400000000020100000004000020000000000000000000000000000000204000000010820808000000054100000001008000000000002000000000000001000400000000000001000000002040300000000008000000000020000800020000000002000000000100400000000000000000000004000000000000000000000010400000000000000010000000000400000004000000000000040002000100000000082004000000000000000020000000000000000000200000000000000080000020000000000800000000000010000000000020100000000000000000000000840000000800000000028000000000040200001000400000000000000010000000001000000100003000040040000000000000000000800002000000000000000000000000000000000000000000000200000000020000040000000000000000004000000000000000000000000000802000000000001800000010000000010080000000000800000002040000000000000000000000000000100000800000400000100040000011000000200000000000000000000800000200400004000000000000001000000000040008c008000800000000008000000000000000000000000000000000002000000000000000100080040000480000000000000040000502000800000000000000080040001000000000000000000000210000200000000000010802000000400140000100000800002100000000000000000000200008400000000044020000002004004001080000000000044000008010000800000800000000001000010000000000020000000020000000a400010800000000000102000000000000020000000000000000080000000000000080000000020000000020000800000100200000100000000000010000000004000000000000000020010040000000000000000000000000100000020000000000000000010000000000001040040004000008000200000000000000000000000020040020000010140000000000000000002000000010000000000000000000000000000000000200000000802001000800000000000000002000000100100000010000000000000100008000020000000000000000000000400200800000000000000008028000000000000800000000008000000400000000004000000100000000000000000040000140101080020000001800000000204000400000000080000010000000002000240000000000400100080000009020000000000200000000040010080000008000100404200000000000000280000080000000000000000004000000000000400000000000040210000008800000000004000000000000000000000809000004000000208000000002000020008000000004400000001000080028080000000000000000000000000000080000000000040000002000000005000400000000000000000400000044000000000004100000a0000002008000400000001100000100200000000004000020000000410000000000000240020000002008000408000000000000000000000020000000001000000000000011000000800000000000800000000000000000002000000100210000000800000002000002000000000808400100000000000000000000000020000000000040000000000000004000000000000008000002000000000000000010001000000010000000000080000000800000000000008000000001000000000400010008004000100410200000000000000000000000000000020000008000010000010000000002000000002400810001000000000000000000060080020000000000000008001000000000040000020200000000000000000000000208000000008000000000004000000a0100001000000000400000400000000002001080000000000200000044010000800000002000140000400100000004000800000800800000000000400000000000000080001200000000000000800000000400300008000001000000004000200004000000000000040000000020000000002000008100000200000000000000000000100000000000050040000000000000000000000200022000000000000000000000000010040000000420000008000a4000010008000000800001000000408000000000012500000002000001000000040000000000080000000000000000000001480000000000000a010000000000c20000401000004000201000000000000200000000010000000040000000000000001000020000000000000008002200000000001000002000000000000000000001400000000000440001000000000000004000000200000800000000200080004000000010000000800000000000000080001000000002000200200000000000000000000000000000020000000000000000800400200820000000000000000000010010001000000100000000080000000020040000000000000000000000200008000000000000000007000800040000000008004000100000000006001001010000000000002800000000010008000800400001000000280000004080020000000408200108000000000000000000000000400100000020000000400000300020080000020000000000200000004000000000008000000100201000000000001000000000000000000002000000000808000200000000402000000008000000800200000000001100200040040000000080004002400000000100040000004001080000080020010004000202000008000440000000040000000001000000400000000000000000000000000000000010000000002004000000000000000000000010000000000001000004000400000000000010002080000000000004000000050008001000000000200000800000020800000000010100000000000000000000100000000000200000000000000000000000000000020080000000000201000080000000000000200004020041020010820000000000000810400001000010040100000008c0400200204000000000000002000001204000000000004000000000400200190000001000800400000200100080000000000100000000002400000000000080040080000080002200000000001000000000400001000200000010004000000408000800000000000400980008120010002000000002048400200000200021000000100804020042000502000080180080000020020000000000000008000000000030200000300100040000040010008000000100000000000000000000001080000000000002400000000000100000002010000000000000200000100000080000001000800000000004000001000000800001030040200000000040400001000000100000000000020000000480000010000100400000040000000000009010000000000000000000000000100000000004004000000000040000000000000000008008008000000000400000000000000000100000000000000000000000000040002801100200000800008000000000001000000001800000000410000000000000040000002000002000000000000000020000000000804000000000000001200000004000000000008000000000100002208000010000040820000100000000000001000000004000040080002010000020200020000080040020080080000080010000000022000000800004080008000300010000000000800000001000100000220000000000000000000080201000000002020000008000004000000400000000000020000000000800002000000004000000000002100000000010008200000000001002000000000000000000000000000002100800000800000000100000100000000000000000000800000000001000000010000004040000000004820000000100000000200000088000000000080000001008000000000000000000080000000000000200000000000060000000000200000000084000080000000000020000000000000000210008100000000000000000000000000000020000000002000200000000000020000040000000000000000000000000000000000000004050000008000000000000000000000100000000100000000004000000080000000000000000000040c000050000040004082000000000000000000000000080000400000000000000000000000000004000120000000080080000000010000000002000000000200000200002000000000000020001000000000440004000000100000000000000100000008100000010000000000000200040000000011820000000000120000205000001000800000000000000000000000000000000001000018000200000000040000000c0000800000100000080008012000000004102000000000000000000000040000000000000400000000000000200000000000001008000000002100088000001000000040018010000000000000000000002000000020000080000800000000004000000400000000000000000000000020000000000000000800000001000000000080000200004000000000200000000000200000400000002000001000000800000200000000000080006000000200100000000008080020000000c80000000001041000000200000200000004001000000000000040000000240000000000000010008000000000000800000100000800000000000042020000400000200000001000000000040041000040000000000000000200040000000000000000000008200000200000000200000000000000048020000000000200080201000000010000002000048200000000000001000000280010000020000008080002000004000000080004000100010000400400120008808000000000000000000000080000004100000000010001020000001000000000400040002000000002000000080000800000000000100000000008000000000000400008000000000000010080020180000001000400000000000000002200010000000000800000000010100008800804040001080002008300100000440000004000040008100000000000000000000000020000000001000000004000040000000080000000000000214000000210040000000000040024001000048002000000108900000000000000000080000000000000010000400000020000040000400000000000001000008000000220000000004000000010000400000000040000000000008000000800800000000000000000000000000000000000000000000000080000080000000000080008000000040000000000200000000010002000002000010000000000000802000000200080400000100000000000000000004808000021400080020000000200004080000080110000000000020010000000000004000010000000000210000000000000010002000400000100002000500010800060000000000000000010024000081000800040080104a0000040000082000000000000008000000010001008400800004000000000000010000020000002000000000000008000400000800020008000000004000000000004000000000000080000000000000002008004008000000000050040000400002000000240000000000000b00008000020022001000000200500010000000002000000000000400000000000000005000000020000200004000000000c020000000044000040000000000000002401800020000001000000000000200000005000000000002001000000000500000010000000000200000001008000000040020000010000000030000004000000600000000001000000000000000000000020010004004000000104000000000000000000002042000000000000200200000000000000200000000000004000640020010804400000000008000000000000001000100000008000000a00004000000001800000000000100000000002080000008004400a00000040010080800800002000000402000004008000400004000008000000020000000000000000000001200000400000020001c080000000001000000000000204000e0000000040000000001410000800000000000002000000004000400020008000000280080000800000010000002400000000000402000000004002000000040000000000000900000100000020400000000200000000000020002000000000000400010003000000000200104000000044900000000000104000000000000000000000000000000020000000082000000008000408001240000041020000000008000000000000200000000000000050000000000000000080000000001000000002000000000000000001020000000090000080000000000010000000000000000002000108000082000000010000804008000000000000000000000000000010000000000000020000000080000000000000000000000000080000009000000c000000220000000000040004000800000000001001080000000000000200200000000000010008020000000000020000000204000002000000800000040000000000100000000000400000001000000100000000100000000600000000000000000000000000020000000000400080000000000000000000000000140000000220000010880080000800000000000000000000008002000010000000000000000040000000001000500800000002020004000000000000010000000000002400000000000090000080000204000010000400000010001000000000010000000000020000000000000000000000000a0800000000a00800000000080000000800000010000000008200100010040000000000042000000010008000000000000000000000000000000020000400000020080800010000010000000400800000000000000000000000200000000440000800000000000100000c000400000000800000040008000100000000000000000100000000400000a000000000001002000000000000050000000000008000800000000000000000001100000000200000000800040000000100000000000000001800000000000000000001080004000000000000010000000180000000000000000000000040000000000000002008000000001000080000000000000200020000080140000008000001000000000000004000000000000800010000000100000400000080044000040000000018000000000000400008008200000000030010000000004000000000020000000024800000000000000001040001000000000000000000000800000000010200000010804040081000100000000000000000000080000040000000000040002100004000001400048000001000000400010000020000000001001080000000001010000000000000004000000080000000000000000802000000000800040000080020010000000000000040100000000000000000000000000000000000000210000000000000000008000020000000002000001000080008010008000000000000008004001a1000000000000000000000000000800004000000000280000800100004000000000000000000000800204000000000000000040000004000000180400000410020002040008048000000000000002000000000000000000000000000000000200110018800400002000000000000000000000000000000400000000000010000000400000040000100100000802000000080004000610000000000000a000000200100005000040002000000006000008000000900000000000000000100002000800000400800202000080000000400000800000000000080000020000000002080400040000202001000000000000220008004000000000090300000000000080000040000000002000000001000000000000008008028001000900020880000002004000000011020000000000000000000000000000000000000000002000000c00200000100000000000000000000080000040004402000000010000020080000000208000c000400010000008000000000000010020000020100000000000000400000000000088004000202008004010000000000002000000000000000000000000000001000800000000000000000000000000820020000000000000000400000801400100000002009800300004400200001000000000000000000000002008002004000000020080002000002040200018000800040001000000000000000000000000000000000400000000000002000000000400000008000000001000000000000000000000400000000000000000000800000001000010002000000020001000002200000000000000800840000000100000000004000200000000000100000000000000200000000400000000008020002020100006000008000400001001080080000100000000000080000000044010084008801000004020000000000000000000800000008840000000000000000080000000020000000000400000040000000004000000000010030008000000002200000000000008000004000000000000102000000040000000000000200000000000010002000000000000040008000004800000080000001000000002000088000000000000020000104000004000000010000000000003000000000900084000000000000900040000000000000000000008000000400000000002000400000100400000000000801000000000008000000000000000000420404008000000002000800000010000000000000000000008000000000000001001200000000008200000000004020000000000000000000000000008000024000000410080000000000000000000000000000000040001000000101010000000000000080000020000000000000000000000000000000200000000042000000000000000000400000000000000000000000002048000000000800800000000000004001008000010000000000000000004000000040000010009000000002000000000800000000000110000000000000000010002000000000000000000000000000000000100000000004000000004000000000020040000000000000000000a400000000000040000000000400000000000000002000000400020010200000000000000000080800040020000000000040002000000000000000800000200000000000000080000040000400100800000000000400000000200002000000400000000048a000002000200004000008540000000001000100000000002000002000040000000000000000100080000200000200000400000000000008008020000000801001080000000000010000000000002000000000000000000000000000020080000000421020000000000000004000000004080200000100000000000400000000001041004002000000000020000080000000000080400000040000000000084040000020088000080000000000000000041000400000000100000000000020800000000400000001000000000000000000000200000000000000000000000000000000000002084000006000004000000040000000000100004000000000000100000000008000000008000000000040000000000200000000000020000200000000000008404000000400040110040000400002000000005000000400000020880000004200000000000000000000200800010000000000000000000040000000000000000000000804002000410000000000001004002000020200000000000080000000000011100001200080004000000000000800000000000000402010000000040000080000000000000000000010000040180000000000000000004080000000004000001000000000000000000040000000000000100000100800020004002000006000100004000100000000000000100000000000400000000024001800000000000a00000000820010008080000000000044000000000000000800000000000080000010020408000000040000002200008000800008000060000001100000000000000400000000000000020000010010000000000000008000000410000080008000000000002000001000000001000004002010000010002000000008000000000400000000000000000000000000000000008080000000000820000000000004000000000000800000000000000000020000000000202000000000000200000000040000000000000000000000040000000100000000000000000000020000000000108000000400000000000100000004000000000000000000000004010000000000000100000000400100400000040204002008020000200080000000000000200100000000440000000100000000000000020800000000080004400020000000000000000000000008000100000000002000800800000080000000080000000001000002040000080000080000000600a08000095041000000000400200800000000000012000000000000400000000208000000008000020000002000004001000000000000000000002100000000000800000800002000000010000800000400008002020100000000401000000080000000000100800000000000c00000000400080000021000000000800100000000080000000000000200000000c00040008004000240100200000000020800000000000000010000080011000000000010000000000100000000000000000000000200048204010000000000800000000000080000000008000200008000000040004100000000000020010000002000000000800000000106400000000000012000000000002000000000200800000000400000000000000010000000000000000080000000000000000000000200008000810040c10088008000100000000001000000000000805000400000080020000000000000080000200020080000000000000000800000000008002008000008000400000100000000000000400000000000080000100008200800002000001000000000000000000000400040000001000000020002000000040000000000000000000008800100000020000000000020000000000000000008000000000000006400000000000010000000300012000000000000040000000080004000200000000000000000080100000000000000800004000000000000000000000000010000000010400000080000000000200000000000080a0000000002000c00000000004002000000000000400000000000500024000800000400008000480000000010000000000001020000000000042000000080002000000080000000000000000004140000000000000010000000000000001400000000000280008000020000000000040000008800000000000020000000000014000004000000020000010200000000002000000004002000004000400000000000040040000000000000009001000100000800000000000004000000000000000060000200000040800040000080004000008000000080020000000100800000000000400000000010000000000002000000000004000000000001800042081000000000000008000001000000000000000000000000000200000104200001001000200100000000000000000000000040000420300000000000000c0008100000008200000000000240000000000001004000010000004000000000800800000040200000000000001800040000000000000020000010002000000000020000000000000080000000000010024000000000000000000008000000000000000000000020200080000020000000000000000000000000002000080040000000000042001000080000000000000000000400000000000000008008800000000000000000000000000000010000200000000000000800006000000120200010028000002002001000000000810000040024000000000000000000000000000000100000000000000000800000000800000000000000000000000000000000000000000000000400080042002001080000000041200000000000020011000000000008000000000000000000000100000000000000000000000000000000004020000001000210000000000002000000000000000100000080844000000080004000000000000000000000000240008000000c0000000000000000000000004002000000000010000000000000000040000208000001900800000000020000400000000000000000000240000000030400000000000010000000010000000004000000000000020040000000001080010008000010a000001000000040000000000000000020800000040001000400000000000800100000000000000200400000000000200000000000200008000000000000004000200008000c800000010820000000100000000002100c0000000000010000000002000002200004400200001400000004001008004001000004000000000000000040000010000006200000000000000000010000200002000208040022400040000060110000000000000008040000400000000404200000421000000000008006000000000000c0000000020040800101200080000400000810041000000100000000000040080000000800000080020002000000001000080000000000000140040000000000000000040001000000000100100000040022000000100008000000000000200000410000100200000000000001400000020000100010400080000100000000000000400000088020080000104000020000000000000040000100000000000100000000004100100000000000000800820000010000000000001000800000000000000000000000104088000201000000000041000048004000080000000800000000040082000000000080228008084000041000000000000200000000000040010000000001000000104000000000080010000000000002080002000010000000000000080000010000200800000400000000400000000040000000010080100000000800000000000000000004000200000000000000a000080004001000800220000000400040210000000010400400080000000000000000040000000000000080000000000400000200200000000000000800000000000100000000000000000000000000100200000000800400000008000080000000200020400000020000000100000080040000800010000000000004012000000000000000000010000000040000000002008000000040002021000000000008000000800001000000000004000000000000800000200480000000000000000000000001000800800000500000000000008000000000000000080000000000008000100080000080000000000002204080000002040020004000000011000000000002000a0004000020000008000002000200000000020080800800004000023000008000000420000000000000801010000020000200000000000000004000080000010800800000000800008000000000000020088000000004000000100000081000000000000006000000080000004000000040000000061080002088000020201000000800040000000010000000000000004400000000000000000000000200020008004000000000000000000000200000010800000800002000008100000000000020000004000004000220002000000000000100000000000000000000000000000000000000010000000000000000000000000000080000000000810010000031800040000400000000000200000001000004000002000000800000000000000000000000000000000004800001100000000000000000000000000000000000002000000080004000000002000002000020084100000000000000000004002000000000200000402000000400000000100000001011000002200000000000400200000200000000200010800000000200100000008000008000040004000008000410000000000000000000001000010040001000801000000000008000400000000000000000000000800000100008002680000040000401200000002000200200440000000000001000000000010000000000000040000008014000000000008000004000002000200000004008020000000000801820000000000000000000020000000000000000000000000000000000000440000000000000000000020000000000000002000122000000000001000001004400400000002000000028001000000400000000400000000000080000800000000001600000000002000000000000000020000800000040000040400000100000000040020000000004010000000000200100000800004008000018000000000000000212000000000000008008000840000000000001004000000000000010040000020002000000000000000000200000040000008000000000000000080000000008000000000202081000000000000000004000000000100000000001000000000004000000000000008000000000000008000000000000020000000000010000008000000011500080000000000000000000001002002102001000000000080000000000100002008000000000800400400000000000040000000400000810200000000000000000008000310000000000808802800082000100000000028000000000000000008000000060520080000000281008000800400004080000000000800008021802000280040000200000a000400000001400000210010000000800100000000008200400000000020c82004040000100000080c000000000000010000000100001040000000000000200001000000000800022000000120000000000001008000000000000000200800000000000003000100010400404000000040000800000008000000200000000000040000000080840000000021000000000000000000000000000000000010000000000020000000000080020200000000000000018000024000408000002000000020000000000004000000000008000080008008000000000002000000000008a0008004000000000040000020080000100000000000000000020000040000000008100800000000008000000000000000000800000100000000000000001000041000000100401000000100000000000000000000000000000201000800400410000002000000080000000000001200040000000040390000020020009400004000000080a00000000000000000000000000800000800000200040000000000020000000000040000000000000000000000000004100210000000020c00000000000080000000040000001020020080004000400080040000200010080000000000000000000000000000080400000100042000000400208000000000000020003020000000400140000000002000100100000000020020000000000000000000000000000081000000000000000102000000000000400020008000020000001000000100000000000000000000082000000008000000201800000000200100004000040000000400000010408000401200000100080000001010000000000000000000a0000000009004002002000000000004001600002008008000400000100000800001200001000000000001004000004000080800000100000000048400400000000001002000000000200000000040002000000000100020800000021000082002000000010000000080000000000020000100000040020400000000800000000000001000000008000000000002000040000100204000000800010800004000200100000800080042402000080004000000000000000801000000200000000a000000000000208000001200000000000000004000000000400010000000000002008004000000004000012000080000102010020200000001400080800400020000100000020800000000000000000000400000000a000000000100008042200000001000000000000000000000000000000000000004000000020020002400040080000000000811080000000000000000040000000400020000010000000000a01000800000200008000400002001000000300000000000200800000100001102000008400000000000080000040000000800000000000000000001000000000000000000002400000008010001000000000000080000000a00000000040002000100000000600000000000000200000200804200001004000000004000000000000100000000000001d00000000000080000000000010000000000000000020000000000000080000000000000200000000400040000000000000000000001000000000800000000000010000200082000000000001000000840000000102000000000000001200010000100000000000000000000000000000002001000000000000200000000010008000000000014004002000240000000001000004000004008002000001002000800080000000000000000402800000200800400000200000004010000000000000000000000040040400000040000201000900000000a08080400000100020080001008824000008000000081001000004010000080000000120000000000040000000400000200020010000000000000000000090008800008000001000008000008101010020000000400050000030080008000c0000000000000000200001000002000800000040800100000002002000000800000400400000000000000000400000080000084000000000000200000000008040100000080000100001001000008000000000002000000020000080010000000040000200080000010000000008200080004000000000000440000001100000100000000000000400000000004080000008000401020000004000000000000000004000000000100000000080000000000050000000000400040800000801008000000000008000000000000000000000020000000000400000008220001000000000000a000000000000000000000000000010800002000000004000000401000040000000100000000000080000008000000100000020000800080004010108000000000000000000000028000040000000000000000000000200100200020001000000020000010000000000000042000000000008000000000000100000008001400600100808000000108000000000000001002000000000400000000004040000000000000000400000000000000004000000010000000000000000000000100000010000000000000000000010020080004010000000000000020000000040000000020008000000000000100000020000200080044028000400000002000000000000000100000000400060018000800000002000000000010020400000000400000008000400000010003000000400000404000000000010000200000020040000000000000000000044000040002000880000000008001000000001004010000000810002000800000000000000000200000000000000000400000000020400000000020001000008800010200000000102000000000001000001000002000100000000001000000080000020014000800000000000000000020000000400000000000004000000000000000000008044000000000000000000000000000000002000000000800008004000000401000000000000180000002000000809200880801000000204000000000000000000000000000008200000000a00012408000000000410100000008000000800000000000100002001000002400000000000081000100000008000001000000000000001000c0000000000400202000000080040000000000040000000c0000080000010080000000080000000000200000081000008000080000180000008000000022000002000800010440800020081004400000000000010000400000082000000000000008000000000000010000008000000000000200108000000001c0000000000410000400000001000000000000040000000002200000080000000000000200a0000000004002000084000040000010000000000004000100200100010000000010008040000100020008000000082080000000000010020000000280008000000000000020800002000004000000000000000000000000008008000000000000000002010002000000000401000020000000000000001010488000000000001000000000020000001000110000410000000040000010000208000008000000000000002000000000000008000000000001080000400000000040000000004020000218000000005800000000202800000000040002000000008000000000400000080000000400000000028010000200800000400000080008000000000200020000200000000004800800000000010100000000002000000000400000000000000000041060000000000000000001000000080000100008000102000300000030000c00000090000000000000000040000020000080100008000000030002000200020000000400200400000001000100080000000000000000001008000000000004000000000000810200000000001100000000020100100000000020820000000140000088000604000000020000000000204000060080000020000002020000000000100080000000000410060010000080000000010000000002640040100000000008000000000000004000040000000000020000010001000000200000000004020200800000004000000000000008000010000210200000480000000000000000001000840000000040000004000010050000000400000000040010000200000000002000040000000000000008000000100000020000802000104000000000800204000010010000000000001400001000000c000000001080000000020000040000000000000000000080000d0000002000000008000000401001040004100004000000000000804200000000001000400080000008010000000000002000000000040000010600000004000048800000000000000400000000020010004010000000408001002004004000008008000000314001000800000a00000000000500002900000001000802000000200082400000400400008000801000001000000200000840000040000102000280000000400808100000000000008000000000020008000000000020040000000004004100000000000020004400000008000000000000020001000800000000200000000001000002000040000000008020290000001000400000100000001000000000000200000000000000000100000000200000c0002800000008000020000000000000000000000000000080000000000c020000000000200000000000000000000000200000000000000000000008000000010000c0000000000000000000000000004000100000000000000000000000000100000000000000000804000004080124000440000000000000000000200000000000000000c0000000000804100000001000021000400000000010000c000000000400000000004001000000100010604000000002000000002010080000004000000000080000008000000040000010000000000800000000000000000040020000000802100000000000000000000000004000010000000000400000004000040000010000000000100044004000000000000000000011000220200000000000020010000000000000000040000002000002000000000000000000000010000000000000040000000000008000000000000000000000000000400000008000000000000008000000000200001002011400000000000010000080000000000040004000400900041000000800000000000010000000000000000000000000000000000000002000000000000000008000000000000020000000000026040000080000400000000000000800000002000000000000020000000004000000000100001000000000000000000200000000020000000000000001000000000080000000000000000040000004000008100000000000000000040001000000001421000000800008000000000000000000000024000000000000000400000000000400040000400001000000000000300080000080000000000004000000200002000000000000000000000000100000040000800000040100020000000020800000000000020000000000008000004500001020800001000000180000200000010000002000000000001000100000000000000000040000000200000000000001000000001000000280000000000000203020000001040000080000004880210000000002000080000000400080000000080050000102000004000800500004000000089000000000002100100000000001000000060200002200800000000041000800000000140000000000000000000000101108000008000800010000000000000000000800800000040000008008000440000000201001008000000000000000000000000008000000002000000020000000000040020000080000000000044000000000000000000000000000000000400000001000000000000008000040000000002000000000000000000080004001000000000020000004000400000000000000000000000000000020200000000000000080004000200000000000010800000000008110800000800000400100000000000000040000000100080000000000000200800208000000000001804004000020000000020000000000000003000040000000001000000002000000210000400000c200400000000008080000000000020800000000005100000000000000000000000044000400200100000200000a0000000000400000000040000080000000000001004008800000800410020000001000044110000000008000001100000000000000000000010000004000000000008000800280000020000000000004000200000000000080001800000200000000800024002000000000800000000010000000000000800000000000002080240002000402000000000080008000000080000020004000000004000008020410004100000000001000000000000001002000000000000080000100000008000200000000000800200000000008091008000020040001000000000100100000000020800580010201000080401000000000080000000000400820000040002020000008000000000000020080000000004000000000000000000100000000000040000000000000008000000000000000000000000015000008002020080002000000000000040040000001000000a0000000000080400001010000401000000800000218000000000000042000000001002100050000000020000000400000000010001000800000000204800001000000000000004008000000001900000000000000020008040000080100000000000020010008000000080005000000000200000000000040000004010000000040018000000000000040000000000008000000000000802000000020000008000000000101020000000200104008000000000010000800000000400000000000004000000180000100000802008000000000000000100040000000122200002000100000804000001000000000000004000000400000c000000000000008000800400000000100008000000000000000000000000000000100010000200000000040000000000000000000000000000000000000000000000000080000040008000080000000000000000001001000001000000100020000000000000004080000000000000600000020010002010000000000000000080000000000001000000000100000100000100400000000020080000000404000000000000000000102020000400000010000008000000000004000040000010000014000000010000020800000040010000000018008002080040000000000a00080000000040000000000000000800000000000080000000000001400000000008001000000000010000020000000040000000000000000000000000000002000000400002000000000000000000000010000000000000000000000021000000000004000200000000000000000000000000000801020020000100000004000000000008002000000000000000000000004084000000004000000000000000000000000000000000000002802008000000200000000000200002400008000000000000c00000800440000008000001000000000000300000000000000010000204000041000000800020000000100000000020104000820000002000102000000c00000000400406000000000800480000000000000080000000000000081000800208200000000000000024002010000000000400000000000040040400000000100007000000020000209000000800810020001200040024000000001000082000000088010048000000000001000200000800040000000000000080000004001000800020000000000400020050000000000000000000000400000100100000022002000000001000000000080000000200000040001100000400000400800000000000000000000000000000820000000200000080200000000000000800000000c001400000000000000000000000000400000000000001020002400084200000600000000c00000000000000000000a0000008000000000000000000000400000400000000000000000004100000000008000000000080000000060000000004000000000000000000090000000000002000040000040000000100001040000020000001000000000002040000000000020000000008000000000004000000000000000000000000000021400008002001104000800000100010000000090002000000000001000000001000000000460002000000000004000000800420000000000800000000000802010010000000c00800040000000000009040000000000020000000000000000001010400000000000009000080004080200000002000000000000000001000000000000000000000000000000000000000000000000020000000011000002000000100800c80002000000000010000000000040000000400010000000000000004000100001004000000000100000000800000200000800000000800000400000100004800480001000000000000000010008000000000000000010000000000002200010000000000000080000000000000012004000000400000000000000000008000000080800000000400000000000000000080800080000000000000000000000040400000200000000000000800000000400300000000000000000020800000120000000040002200002008000000000049002100000000000100000000000000000010000000000000001000080040000222000000000000000000000000000000040000000000000000040000010800000300000040000100000008040002000000000000800000000000010004000400000000000000400000000000000040020000000000000000000000000000000100080300100000080000820040008000900082c20002004010000000000000010000004000040000000030008000801002020000000000000000000008020010002008020400428000004000001000000000000005000000800080000000400000000000080100000000008000000000000000000200000040000000000004000000000000000000000000040020000018000000000000000080000000000070000001008004001000000000824000000000000010000008000c0200000000000600308010000001000800000000300100800000000000000000000000000000408080000000000020000200002004000000000000000000000000000000000000000000004d001000000000000000020010000000000000000080002010000200002020200000000008400000000031041000000402200004000000100080100000000410000000040080000000000000a00400000002000800000000300100010002000000000000000000000400c00040000081020000000000a000000000010000800000008000880002000001101000008000000002003000000000000000008000000040001000044000100800020000020000080000100000019000000000000800000000000000000000008000000200002000001004000000000004410000000000003000200000000210800001801000000000006000208000200c00000108000400000000000000000000800400000001000000000000200000004000000800000000000100000008000000a000000000000000000000240000800000000080010004000100000000001000000180140800000040000000010004000028000000000400020000000008004020000000002000080800100100014000000100000040100000000008001200000001000000000c00004000000100000800200000000000004020000000001000208000400000000000441000010000000200020800000000000000000800200000003000000c20000020000020080000001000010000000000001000080000000030000000000000000000040000900000001080000000400000014080004000000000000000000040000000020002000000001800000000000000000000000000000000000000200008000800200500400000000008001000800000002201080100000000000004000000000000002000000040000000000018040000000080001000000000000000000000000808000000000000100000000000400000801000000000002004000000060c0000000000000008040010000000000200050000000204008080000000000000004000004008000020220010000021000002000004000100000000010004000004800000000000000000000000000000120020400000200000424000100020000000100000000100000000000000000000000040000000000020008000000000000800000000000000000000000009000000040000880000000300000000000000001002000001248000800202004008000000010000000000000000000000000000000900000002008002400000001000488000000002080000000000400800400000000000000200000000000000800000000000020000000000000000000000000000500000000000100400000000800080000800000020000000008000010000000000000000028000000000000100820004000000022000040000080000010020000000002000000000000000000008800021000001000000004000020000000800000001000000100000000000000000400200010040000000000000040400000000000080000010100048200000000000040000048070000000000000000044002202400200000000000040000000000204000800000000010001400000002000000000000040000000000000040000000000244000000200000000001000802000000000108000000000004000000000020003000840008000000000000000000000000000000008000000000000002000000000000000000400000000000101000000000000000020001004440000000000010000000000000000000020800006000000000080008000012000000000800000000000000100401020800000000000000000000001020000004010084000000000000e0000000080000180080000004010002000800200000012000114000010001000010000000000020010000000000010000002004000000800008000000000000020020000000004000000000800400000000000200000000000000000000000040400020000004000400000000004001000200000041200010080000000080000000000200000000000000000008004000008800800040000000002000100400000000020008100000024000000080000010000c0002000200000000000000000000000000003001000000000000010000900000000000400000000000000400000000800000800000002000000000000400002020000000000000200a20000000000a000000000001800000040002000000100010104000200000000020000000040000200000000020040100101000080000000080010001100080080000100000000000000000000000000000000001000002001000010000000004000000000000000200024000000000400000000400001000000000004000000101101000200000040000000200000000000000800000000200100000009000000000000000000000000000100000000000000080080000000000000000800000000800400400088840000000000000002000000000000000100500000000000001000000000000200000000010020000000080000000880200600000010280040000000840010000000000008200000000400000000100000000000820000010000020080000800000010000000400000000000000200200000000000240000200000000000400000000000020000020000000020080000000000000000080000080000000000000100000014000000000000000400000000800040004000000040100000000001023200000000000008020000000001000010000010000000040000100003020000000000000000100100084000000008002000020000000000000000000000020000000000000000000000000002020010000000000000040200000010008000000000040000000800008000000100000800040000000000000000400010000400000000008000008000000210000100000000000002000000004000000000004000000000000000000000000000000000009800000100804004000000000100800040000000010001000000000000080000200200120000000020000000000000000101000000000000000102000000000004000000000002010000000000000000000084000008000000000000102000000000000008040000000001000000000c0000000000000000020000001440000000000000000000008000001000000000000000000000000000000000000004000449001004000000000000010010000000846001000000000001000a000400400000102000000000000000000010000000401000000000001000000c0000000400000000000284000010004010000000000000000000004000000000000000080002100000010000001000000000000000000000000400090000000000000000000200000000200000000000408000000000008208002000000000020080100000024000002c01820000000080020000800000400000004000000000100000000000000000000000100000020080000000000000000a000000008000002000000000040000002200000000000840000000041000000010040000000000000080000100000000000000000200000400800000000080002048000000000400200000000000000000008000000000000000000000000000040000000020002000000000800001000000000000000000000200800000000000000000000080000000080000000000800a40400000000000100004000000412001000080000000300110020040020000000008000080102000000010000000044000000000000000000000000000000000000001000001000008004000000000000c400000000000080080000000000000000000002600200000800010000004010000000100000000800000000000040000000000000400002020000009004000000000221080200008004020000010000000080000840004050000000000001800080000000001000000000000800000000080100000000000000000000008000000000801000000000002008000000020400000000000010008000100100000000000401300000000080000000000002000000000000000000000000000000200800000000040002000000000100400080002080800000000100000020000000000000000000080000000000000000000400268000000000000000000200000000000000000040000004040000000000001000010000000000000000004000002001000000000020000000000080080000000100010000000080200000000000040020000200010000000400001000400000000480080100008000000000400080000084080000000000000010000000008000000004000000000000010000040000002000006100008008080020000020000000000105000001000000440000000000000000000000000000000010000100000000100000040000000008000000000000000000000030200000060000000004000010000200400040100000000100800080010021200000000040000002000008000000000000000000000000000000000000000000000000000200080000108004000000000000000101000000000000000001010000000000080000000000040000c0000000000000000000004020000000020880000000000088000000000000400002040000080000000000000000000001000000004000010000000010000000004002000000200001000000004010200008000000000000000040010020800000080800000000000000000080016000004008000000000800000000000000000400200000000000040010000004004020000000402010000000001002000000080002000000000000100001090000000000000000001000400000000000000000800200200000000040000000000000100000010000020000000000000000000180000000004008480000010000080040000000010002000000000000004000000000002000020000005000000000000000000000000000000000004402000000000040000000000000000010001040000000000000000000200000000012104840000000000100000010000100000800200000000000000000000040000000000000000000002000000040000008000000000000000000000000000000000000000000400021000000000000108080000002000000000610000200040040000000000010001010200000000002004000000040014800400800000000200002200040808000010000002020400800020404000000000080000000000010000000080004000800000000424000100000001008000000000a20800040080000001000000000000004000200000000820000040000000000000010020001008000000001000000000000000001000000000200000000000200000000040200008000000000000081040000000010400000000050000000000000000000000000800000000000000000000000000000000008100000000000102000800000000000004000000000000008000000000000000800000000000000000000800000000000000000014800000080000000000000000000100000000000000000000200000020000000000000000000000000000080001000008240200010000000040000000400000001000000460002081000000000001200000100000000001000040000001000800000000000000600000000000000100000400080000010800000000000000080000000100200000000000402000000000080000000000018000400040000000008000100000000000020000000000000000102008010000000000024000000800004000020000000000000300000020000010000000000100004400007000000010000000000000000000000000003000000800080000000002042200000000248070000000005004000200008000c000000000000010040400000002000000010000020000000000000000020000000000000000300000000000000800000000000100000200000000000000008000000000000000000000100000000040000001020100000080000002000000000080000000000000000080021000000000000080020010030010004000000040000000100010000000000000000200420000000000000000000000000080200001000000000000080000080000000000000000010024000800240080040000000100000040000028000000100000000000028000400000002022112008c000040000000000000000000000000000400000020008085100800080000020000000000000080000000008000000000000000010800000020000002000000004000400000000000060002081100000000000000400000000000080000001000008000400000200000000000000000000200000800010440000040000006100200000000830000802020002000108304010000000000000000000000002000000000000008001100000000000002000000000000008014000000000040000000000000800000018000002000000000000441000000000000000000000a00c0201000000000000000000002000000000000000000004000000000000084000008000001200100004000008020000000004002000000000000008000200000001000011000800400100000000080000000000020000802000110000000000000c00020080010082000000800010410000000000000200000000000000000000002008000000003000020000000000004010020000900280000000000100000000010001040000000000014400102242000800010000108000808000000000000000000000000000000080022080004000200c8000000004001000000000004000000000000002042020010002000000000008000000000020000400000000000800000002002000000001100040000000400000080000000000000800200100000000008010000800000002000002002000000020440000020001000000000000000c0000000000001000020008000000400000000000808020000000000000000000020003010000000000000200020004000c8084000000000010800000000000080000000020010200008000210048000100000801040000000108000001000400000000000005000200000100010000000200002010800000000000000200110808000800800001000102000000100000400000000400012001200080000000200000000000020000000000000080000000100019010c004080000a61020000000048004001000000000c0001000000008000804000000020001800080000000000000000000000000000000000000082000400000400440000000002001000005000040000808800100000000000000000000001000000000040800080140000020000000000400000000000020000000000000800000004000080000010000000200000040000040008008000000800000800001000000000000000400000001000200100480000000000000000800100000000000004000140240000010600000000000000000000000000000000000040000800000000000128000001002000020000400000014033000000000000000000000100000080004001000000008000000000000100000100020000000000080020000200000000010000000800001020000000000010020000000008042008000000008000000280400000100002100000800100008004000000001000000080000000110000c0000000042100104000008400000004000090000000800000200000000000000801800080020001004400200001000800040108000000000000000020400000000000001202000010000240000000000001100000000000000000000008008000000000000000000002000000000100000000020003000000000100000000000200000000000000000040002000400000080c00000000000002001000008000402008000080000000000200000000100001800000000004100000020000004800000008010010000000000802000000800000000002080002000000000000000000100000000000022000000c000000404000010000000000003000002000000045001000000803000000000400000000000002000400000000020000002000000000020408000000010001400008000000200000000000000800004000000100000000000000404030000020000082000000000804000000000000080000004200000000000000104000000008a000006000100000000010000000000082018000000000000000000004000002000020110000002004013000100000000000800010000000b0000000008000000040024010000000080010400000000200c4180000000000204000000000040800000000010000000018000400002000040020000080008002003000020000000080040000004000000000001030000002000446000000000000010000200000000004801000000040000000100000200000200004000802000080900180000000000000000000000100000000000000001000000000000000a0000000000401004000000000000000000000000000800800003000000080000000010000000000000000100500310000000000000082008000040008000002000140008080202030000000300000000000002000000020818000000008040000040001000000000100004000000020000800000000000000800220000000011200080000020000210000000080000000000040000000400008004000000000000000c4004100003000000800000002000100000000008000000000001820000400000000000000000000004000400000000000000040000100410800000000021040002000000208000000000008200000000000004000000020000400004000000000000000000000005000000800000010000000000002200000400000000800040000000180840001400001000101001000000000010200000200000000000000480000000000000a00100000020040000001000000000000000000000000040000008080400a000040002010001800000002000000020000002010000800000008000002001111000000420000004000000000000804201008400100000000001000080000000200000202000000800040008000000000025000800000000000000000000001000000000002000000000000000002000000000000008020000000801001000000000000000001c00000020000005001800200020200000000a000000000000000000000000000100080008010000000001000008000040004200000000000000000000000004008020000000000000000100000000000000000020010004004000000008000000000000000400000600000000000100000800000000000000000000000000000000000000010102100000200000400000200000001a400000000002000004000000040000080000000020000000000080000000000000000000000000010000008002080000010020000000000240000200008008042000000008001040002000020000001048024000000001048400000000000200000000000000000000000000004000000800000804208000000012011820000040002100000000000000000004000080000000000000004008001000000018008004040002010000100000000000000400200000004088001000008010000842001002000200000104000000000000000000001000800100800240002000000000c00400000000000010000000000000000800000000000100000100000400000000010000000404000000000000004200000010000000000040000000040000000400000000000000400000000000001000800000000000000000400008000000000008000000e004000000000048200000800400000000000001010000020000001000000000010000000400000000000900000000005000100c000000000100004000000000800000000200000000000000020010000000200094000000000010000000000000004200000000000000000000100000000000000000010004000040c000800000000000000000080000000000010009060000000000000280000c0000000080000100000010200020000000000400000000008000200000100220000000000004000100008000000000400000000000080000000010010120000040002001001000000008000000100000000000000000000004000002000000000000020000020000000000008004000040000000101000022000000040000000000010000000020002040000000001008000400000000000008000000000000000000000000000000000000000000080020000800008800000000600004080000000000400000000000000000010008000001000000010000000000000000000000000000000000000000000020020000000008001000000000020000000001004000000008000000400000000000000800000000020900000000000100000200000000400000000000002000000400000404002200000000080000010000000000000001800000000000040200000000004000000000800000000000100010040000020004000000200000000000100800008002004000000000000000080080008201100000004000000080000100080000200040000020040400004000800000000000000100000002000000000000000080010a000000000000020000000020000000000020000000000000800404004000008001000010000040204002000000800400000000c000002000100000000000000200000200001000000000400002100000000080000000000000000000001000000008a00200000040022080002000000c00300000800010040000002000000000000010000000000080040000000000008000000100120000000004000000020000000001000070004000002004000000040800810000000000002000400000000000000400000100000400020000000400800000000101000000000000200000200000000480000800000000040120040000000000000000000000000000000000000000008001000c00010080000000000042000000000008000000000000000014000000000000110004000000002100810000100004000000000000000000400000000000200000000010000021084000000004000004000000000000000000010000c000000000000000000000200008000000000000002000000400000000000010020000040000000000008000000080001080000000800000000004400000000020005000000400081000101000010000000000000040208100000018000000a010000000000020000000600004000000000000000000000100000000000080001040140000000000000000000000000000100100000022000000000000000000004000000000000000000000004000000002000000002000400200002000000000000010000a080010500000001000000800000000000009400001000000020000004000000000008010000000400002000000011000002000002200000000000210080000000080000040000020000000080004000800000002000000080002001000080010000002001000000000000020000020000000000040000020000000420000004000000800000000000000000000000000080010004000040a0000000800000080000000020010000000008000000000000280000140000240800000100004100000028000000000000000200000000140080501000002000200005001000050080000000004000000020000000004000000000800800000810000000004002000802080000400000080000000000000002000000000600000000000010200040004000000000000800400000021000000000400004040000080000800000000000010008004008000000004000004000000060000000000000082000001004010006000000000000008000000000001000004000020801800028000000004000010001000800100000000000000000000010000000004000000000000000401000000400000040004002800000000008000000000041000000000080000040000000000002001001000112009004000004001000800000400008001000400040002000001800000000000282000000000000400000080000000002082000000010840000800004100100000000000408000000000094008000000400000001000022000000000000000001000000000010000000000400000004000000210008000000000040000004000088800000020000000080000000000000000000004000040000008002002000000000008000000004000000000000000000004200000000001000002004000000400400000020000800000002000000000000000000004000080000010000001000000100020040010000041000000000040000000040000000000230104104002000020000000000000800000000000000000000000000000000000001000000080000004000040000000801000020010200000000000000000200000000000000000000002000000040000000000000000000000000000012000000000400040000000000020000800020080284011000000210000000080000000040010808000010100000000000000800000000000000080088000000000400000000400000000000408800000000100080080280004010000001000010000000000002000000000002010002000000000000002000000000000000010000800000020008000008000008000000020000000800004000000000000000000002000208000020000000000000000000280000080010000000082000002400000000004000000000000200000002000000000000004440000008400800001000200000201000000000083008000000000404000000800002c00001000000101000000000000a000000010100000000000000000000000200000000050000000000000000000000000000000000000080080000100000000020000c0000000008008000000001000000000000010000000400004000000001020010000004200000000000000400000000002000000000004000000800590000000100010000000400400000000000100000c00001012000000000002000000000001000000400220000000800000080001000000200000001000400400000004000000010000800000000040000000000008800000000001100000000200010002101020000000000810000400000000000000004000004004000004000000000000000000001000000000000001100000800000000001002000000c00000008000000000101000000000000000000000000000000800020081200004000040000480000020002000000020000000000000080000000040000000000000000000800000800000a0040004000000000000000000080000000080000000001008000000000000200000044000000001000000000080000000004000000004000100000000000000000000010000040000000830000000000000000000400000200008000000000000000002000240400060000000081080000000088200000004100000000000020000000000000010000080000000000000014000000000800001000000000000000000000000800010440000000020000014000001800000000000000000000002000000004000010000c00000000000040000000000000004010000001000000008000004000400122003800001000000000000200000400004000020000000000000004000000000000800000000000000000000000000800000000000500000000800000000000001000000000200110000000000000000000000010000000440000000800000000000000084000000004000200000000000040000100000000000000000000080000000000008001000000002000002000080000000010000200000000000040200000000000080400080000000000000004000000000000000000020100000000000000608000000010080800000000800300020000000000000000000000100400000000010040000000000000000040004000000020000000000000220000000002000200000000000000000000000000000040000040000000000001000000000000000000000000000010200000400000000204200000000000010000000000000000060000000000010000000000000900000000440000400000000000090020004020000000080100110000030200040000008010800004000008000008000000020000000000000000008000004000000000020000000002080000000000800000000080000000000400000000000008000000000210080020000000000000000000000000000000000000000240000010000040000000000080004010000000040080000000802002020080000001008082000000000010000004000000100000400040100000800009000000000000a0000800040000080000040000000000002020000001000000000000000044000400008000000000000000000010000400000000001000000000440100000044000000000100010280000004002040100000000004000000000044000020000000
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1283981311 4 lowWeights highWeights (1283457024+i) || R86RankSplit.branch 1283981311 5 lowWeights highWeights (1283457024+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
