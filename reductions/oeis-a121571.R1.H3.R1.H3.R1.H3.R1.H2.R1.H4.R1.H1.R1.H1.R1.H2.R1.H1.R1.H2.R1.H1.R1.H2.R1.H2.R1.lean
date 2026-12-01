import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x20008214000014008000000000000000000041810000000000000000000000000000000000002020000040020010000020000200180000000000000000000000000000010000000000000040000200000008000000000000402200042000200800000008008000002001000000021000010000100000000000001000000001004000000000000801000000000002008000000000400041000000400000000000041000110000000000100000108000000000000000000000000002200000000000000000000000440010000000000000100100000040800004040000000000000000800009040080000100000800080000000400000000000000012000000000000202000000010000001000000000000000002000000000000001000000000000000008000000000000021000000081404001000000004000000000040a0000000c000000000000000000000000000000028000004006003001004000000800000000000000008000000000000000000400004000000000000000000000002000000000000000000008000000200000000002000800000040000140000000010000000000000000200800000000000000000000000000002000000000000000000000400000000000000800000000000200080005000000000000004000000000000800000000000000000000000000008000000000040800004000080100000000100000000000008080000000000000000000000001000000000100000000000000000000000000000000004120000000400200000004000000000000000002000240010000000000100001000000000000020000000500000000000400040030000000001100000000080000000020000000000000000000000000000400000400400000000000002000010000000000000060080000000088000000000000000000000000300000000000000000010000000000240800000400000100000000200020000000002000000000200000000000080000000240008000020000000000040000000000000002000000000000000000000000401000000004000000020000000000000000008008000000000000000000001004000000000001000002000002000500404000000800040800040200000000000000000008000080000000000000000004000200000008000800100000004000000000040000000000400100000000200020000024001084000000000000000401001040800000000a00000000000004800000000000000000000000020010000000000000000004000000000400000000400009000000000040200001000000000080080000000000800000000002000000000400000000080000000004000000a0010000000000002000000800000000000000400000000000000000000008000008000000800000000000000800000000000800000000000000000000300008000001000000000000000000000020400000000000800000000000000000000000080000200001000000000000008000000000040020000000001000000008000000022100000200000000030000000000000210024000000000000080000000000000000002000000002100000000120000000000000400000000040080000000000000000000000000800010000000000000010000000000000000000084000000000000000000000044000000800000000000000080000000000000000000000000000050000008008020000000000c00080100010000000024001000000000000000000000000000000000004000000004000000020080000000000000000000000000000000001000000000002000000008000008040000002001080000010000020001000200000000000000000000000000000002028000000004000200000040000000200000000000002002000000000000100000000000000010000000800001000c00000004000004000060000001000000000000400000600000000000000000002400000000000000000008000000000010000000000100000000000000c000000000000000000000080000000000000000000000002000080000002000100000000000004000004000000001000000000000000000000000080004004820000000000000100000004008030000000400000001000000100000420000002000001004003000000a0000000000000000080000204000000000000400000020100120000000200000400000000100080000000000000000000000800000000000200200000000000000000040200000000040021000000000000040000010000000000000000004008000400000000000200000000000020000000000000080900000000018020000000000000000000400000004200000000000010200000000000004000000000000000000000001000000002000004000800000000000000000000000000080000000000000000000101000000000000000000200000000001000000000000000000000000080000000000800600000010000040000000000000040040000000000000008000000000000100001001000000000000000000001000000000000000000010000000004000000008000801000000000000000108000000000002c00000000000000400000000000000000000010000000400000000000400002000000000000000044000002000020000000020000000000100000400001000000040000000100001000004800000804000000000020c000000000000000004000008000000001020000000000000080400000000010800000000000000000000010000800000000000202000000000000402040000000000800000000040024000000000000010000000000000000000000040001000008020400000000000030000000400000000000000000000000000000000000200000000000000001800000000000000000000000000000200000000000000000000000000200000000200001000000000000000008400000021000000000100000000000000000804400000200000000000000600000000000000000400000000010000000000000800400000800000000000400008000000000001400200000000000001010004002000480000000008000000000000000400000020000000004800000000000040010800000100100000008000020000800100000008000000000000000000002080000200000000100100000000080000000000000200000000080040000000000000000084000008000000210000000000040000000000000010000000000000200080000000020000040000000000002000000000000004000004000000000000000000000100000010000000000020000000004000000000000000800000000080000040000001002000004000000900020000000000000000000000004000000000000000000020000000000000200000000000008060000421000000080880000000030000000000000040000004000008000000000002090000000810000400000000280000000100002000400000020008000008000001000001000000000000000800000000000104001000001000000044000000000408000000010000000000080200020000010000000000000010004000000000200004000000000000100000000000000400000410000280008000000000000040000012000001100000000000000000000000020000000000800000400000000000100000000000000000024000440000000000000000000020000000040001000100400000080102000000000000008200000000001000500000000000000000008040000000000000100000000000020000000000000800000000008000000000000000000000060000000202000000000000000000000000000000000000000000000000400000000000000000000000008000000000400000000000000000800200080020820002800000000000300000000000000000000000000000000000000000008000000000000020000000000020000004020000020000100000010000000000000080000000000000000010040020000000002000000000000220002000000002010000000c0000000000000400000000000000000000000000000000000050000004800000000000001000000000004000000000000000000000800028000000000020040000000000800000000010000000000000000400000000000001008084120000200000000000000002000000000800004000000000000800408004081200000000080002000000002000008000020000001080000000000004000001000020020008000000000010000000000000800000080000002400000000000401800000000000000000000288100000000010000000000000000000000042000100000003100000000000002000000044a0002000020000000000000100000002080010200100000200002001002040000000000000000000000200000000000000000000000000000000000020000006000000000000000000800000440004000000001000000000000000000000004408000000000000040000000900000000000000000000000000400410040000000100000002000000060001000000004000204100200000000000000000000000200c0000000000200000000000800000000000000400040000000000800000000000000000100000000008000000001000001000000000000000000000020000000081000000000000200000000000040000000000404000000002000100000800004000880002000000000000490000400000100000000000000080000000002000000000000000000040041020000000100000000004820c0000400000400000100000c400000004000000002001800c00000000200000000110000800200804000100000000010008040000003000000000008000000000000048002000000008000000040000000000000000040002800008000000000100000000010002000100000000000000010480002000004000004000400010000c00000002000800000000800000400000400000000002c08000004000102200000000800000000000010000000002408000021000000000000004028014008000c000000000000000000040000000000080000000000100000810800000000000000000000020020040000000000080000000000012200000000400000000000002100000000000000004400000000000000000000000000000000000000000000000400100000000000000000000000000001800000001080000000000000000000000040000000000000000000000000080080000000200000800000000000000000000008010000004000000000000220500000200001102200000400000010000000000000008000000000000000090000040100000000080000800000000000000000000000002000080000000000000000000000040000000100000000000000400001000100000000004000080080000800010000000000080000000100000002480000000000000000002000a200200000090040440402000080001000000000000a00001000090000000000000040020000000008000080000110014010040000000200000001004002000000000010000000051002080010000008000200000000480040000000000000008000000000001000000000000004010000100200000000001000800000000002100000410048000000000008000000000000020000000400004004000900400000000000000000000000000000020000000004000000088000000020000004008000000000000081000002000000000000204000002000000000000000000008001000100000000000010000800400000000000000020800000040000000000002000000120000200000000000142000001000000000000000000000020000040000000000000000000040000000000020000000004200000010000000000000040000000000108000080010002a0010800400000080000000000000000000001002000000010000000040000000000000300000000000020000000000000000000000000000000000000000000000000000008000000c0000020010000101100010000001020000000000000000010000000002000120008000000200040020840000000004000004000000000000401000010010000004000040040000800408010000000100000010000000000000000000002040000000010400000046000001000000200001000400000000000100000000100000000020000000000000000020000001010000000000000008000000000200000200000004000000004000000000000000100020080040000000001000000100002000000000020008000040000001000000020008000000010080000080002010000002200000000000002000400000000020010004000000000000000800200000000000000000000000002000000040120000000000002000800000000000000004000004800000c048000002400000000000001000000200000000002000000600000000000000080000000000800002010000000000020000008000000000040004000020000000000000000000000006002000000090020100000000000200000000000008000000200008000002000004000000000000001000880000000000000000010010000000021400000000004004000000000000800000000000000000000010000000000000000000000080002000000004000000020000000008000000000000000000000400200080000200000001000020000000000004008200000000000000000000000000000001000020000000001050000400000041000000008000006000000000000000000000000000800000000400002300000000000401002000000000000000200000002000004020000000000000000010000002000300000000000000000480000000010200009400000040000000000008200000000000000000008000081000000002000000000021001004000000000020008000000000000000c000210840004020000000000014000000000001000000000000040002000000000000208000000000001000004000008010000000000020080000000000080000000003010000000004000000040000000900000200200000000000128100002402000000000201000000000000000000004000000100000000800000000000020001000000000000000100040020001000000000040000080040000000000000000400000000000000000000000000000400000440000001000000000000000000080000100000000000400880000000000000000002000000000004800000000440000400000000000080000000000000080000000080040000000000000800400020000000000002000000000000020000100000000000001000000000000004000010000040000000000000000000300200000000000000000048000000100000000000000000000400000000100000012000008c00020050040880000000000200020000000100040000000000000000000010800000000000840002000000008000000008000010000010000000240000000000000000000400000000000002108000000040000004040010000000600018000000000000000004001000000020000004000000000400800000100000000000400008000000000000000000000000000000001000000000000000010020000000000008040100000000000000000000000000002000001000800001000000000000000000000040000008000200400001040000000000014810000110800802800000102040400000400400000000120000000000000008100201000004008410000000404000000000000000001000000000400000004000000000800000020000000200000000000000000000000000004000000000000080000000000000000020040000000200000800080400000000000002020000000004010000080000008000000000400000800000001000000008800200000000000224000000000000000200002000000000000400040000000008000000205000000400020000000000000000200002800010000000000000000000000000000000000004010000000000000080080000000000008002000000000108000000090000000000000200000000000000000001110000000400000000000000010020000000010000000000400400000000000000000020000004000008000000000000020401004801000000100000000000002020002000000a1240002804000000080100402000000000100000020000000010001000000000108000000400000000000000022020019001000800000000002000000a00000080001000000000004000000000000000000000000240000010800000000800800800000000000000002000000000000040120000000000000080000208402010000800001000004000008a00000080000200010000200400880000040084000802000000000000000000000100000000000000600000020000000800400000000120001004000100800600088000000000000000000000020000600000000210000080000001100000200000000000002000000000800400000000000000260800000000001180000400001021000000000088000000400010000150000000000000440000000000088000000000010800400000000000010000000000000000800000000000000000000000000000000004000000000000000002000000400000000000000000000480000000000000000001400880000020090400000000010010000002000000080000020000000200000000000000c0000000000010800000000000002000006000000400000000840000010400080000440040080040000400000000000000000000010100030000000000020000000000000000600000600110000800000010000508020000000000120000000000004004020200008000000000000000200000000000000c0000000000000000000010000000800000100000000000000000000040000040000000100000000000020000000000000000000008000000020000020400c000000040000000000000008000000000000000020080000000b00000b088000200540000000000800000000000020000000000000000000200000000000002001800000008000000001000000008000000000000000002000000000000000001000000000000020000000001000000000000000000000000000800000000000001000000008000002000000000000000000410020000010200080000000010000000001002000804000000000000001000000000000000000000000000000004000000000002000001000000008000000008000110000000000000000002000000800000000000000004000000000000000000140000000000000000000000000040000000000000100100280000000004000020000000400200000000000000020040042000000008000000000000000080000000000008204000000000480000080000000000040000000000800001000000010000000000010000000000000000000000000000000000000c8008000000000200000800400040100002200000000000404040000020200002008000100000101000008000220000001800400000000000000008030000000004000020000004000000000000000000004200008000000000048000000000000000000000000000000000004200018004000000000000010000802000010000802100000020802802000810000000000000010000000000000000000000000010000001000000000000004000400000202808000000000008080000040020000000010000011001400000001000000408020000480004000000000200000000200000000000c000001000000000008000010000000000000a08000001001000000000004000000000000c0400000400000001000000000000280800000000200000000000000000000204000000000000080000002000000000000000000000200800000040000000002000008000200004400040000000000100000000000008000000000000009000000000000000000080000000002040000000800000000200800408008400050000000000000004010000000000000000100000500000000400000400000480040080000010000080020000084000440080000000010000010108000002602000000000000020080040000000000000100000000000020001001000000000000004000010402004800000000000000000002000000000004000000000000400100000000000010080000000002000000003008000150c000000000000000000000000000000000000100800000200000000400020000000000000200000000000000000080000020008500000000000280c000010000800a0000000000040000002000200000400000000000000400180e0000000000000000000004000000002000000000204408000000000000004000000000000000002028000000000008000000000101000002080084200000000000000080000001000000000010000000000000000000000000000000000080000000000002200040000004000040000001000000000000000000800000000000001000000000000004000000000040800000000000000000000000000004000000010040000001000000000000000000000000000000080000000000000000000080400002100024030000000000842000000000000000010000812000000000020000000000000000020000060010000004000020000000002000000000820000000184000004400000000000000000000000200001020000000000000002000000404000000001000800040000800000000002000000000010200000000000000040002000000020000000000000080000040000810010000008000010000000000801000000000000000000100000100000000000104000020000100010000000000002000000000080400001000080208000000000040000441044000800000000010000004002000000002000200000000008000000000000200000200000080000800000000400000008000000000000800c00000000000000001000040000000000200000000080020020004000000100000000100000004000080000000000220100010800000000000000000000000800000000800000000001000000000000000000000000002000000000400001000000803108000000800208004400000400200000000c0000000000400200000400080000001080881008000024000000020100080000000008011000000000000000000000000000000020080000000010000000080100000001000000000000800200000000010000000000000060000880040008000000000000000020004000001000000000001080010000000000000050001104008008000008020000000000000040000000100000000020000000000000000000000040000000000000010000010400000000080000008000020001000040000002080000000000000000000080001000000000000000010000180000800800040000000000000000000000800000000081002000000000000400100800000000008284000000040040000000000000080000020008800000080040804000000000000000000000000000000a00001000000000104000000000002000040102000000000000000000000000000000000400004000008020000000000000000000000000000100000000100000000000000400050010010020820060000000000008800000004080024100000000000000000000200004000000000000011004000800000002000000000000000000000001000000000880000000040001400000000000001000001800240200004002000000000000000000000000000048000004000000000000100010000000000000001080000000000020400000000000000100001100800000080040000000220000000008000000000004002640000020010002002002008000000040000008000000100200004000110000000008002402000100020881480001004010010000000000000081040480000000000024000008000a1040000004400200000200001040000060004040000110080000100000090010000000000000000000800000000000402000000000000400000040000000400200100028000000020000000000240000000000000000000140000000000000000800000080008000010000080020000000000000020000000000300080000800000214000004200000010000004000002000000000000000009000000000040009002401020000000008000100000003000100000000000000000004000000000000200000000000000120011040000000000000000000000000000040000000000000000200010000200000000050000010000008c0002000010000000001000010000000000000040000000000008000000000010000000010000200208000001000000041000c000040000000000002030000000000000000880000100000010000004000000000000420400000000004000010011000008000800000000000000000c200000020000002000000000004000000000000000c00000004000000000410000001000040000008200000200000000000000000000100000040000000000000100500000408000000000000100000000800100004000000000020040000000000000000008000000000001000800000080000030000011000000000000040000000000008000000000400800000008001000000400800200000200000000000000000000000000000000008000080000100000050000202000040000008200000000000082000002020000040004000000000000000000000000010000400000010000082000284000000000000040000000000004000000000200002000000800880000000000100000100100000080000000010000000000010000000000000000000000020000000000000080000000002000044008401000000400020008000000004000000000000000800000001000c000000010000000080000000000004000000a0000000000000000400000400000000000000000000000008004200008000000000000000800000000000080400200000000000008000000000001000000180000001000200400000000008004000000008000200000820000000000000080000000000000000000000000000080100110000010108000400000440000080000208000008010000001402081010000000000204a0000000004000000002000100000200004000000042000000008c0000040800000000000000000020000400000200000000000010800000000800104002100000800800000840000001000000100002000000020000020000000000000000000008000800002400000091001080000010000010000000040000040000000010018020000200002000400000000028800080060000000100000000008800000000100000200000000400000008000080000000400100000000000000000008000080000020800040000000000400800000000000001000200000009000000081000000000004000000000000000000000000000000000000000000000000000000000800000000000000000000000000000020000000000000000000010000008000002000000000600002000400000000004000010000008000000400000000000000000800000000008000001800000000000000000000200000000000841800000000000110020000100001001000000010400001240000000000400020000020000000001840000000000000000000020000000000800000400400008000000000000000050020000001080000000000000800010200000002000000000000800000200102000080008080000000020191400000000000020020100000048100000102009900400000000000080200000000000000808001000400100000000804020000000000000200000804000000000904200020010000014000040000002000000000020040000000000000000400000008020003000080040000008000008000001002000000000000000000020000001008000008000000002001009000000000000000000040000000040000000000000800001200000000400000001004000448000000002000000082080000000000100000010000400400040000100080200800000000000000000000000000000000008000000008000000000002800040000000004800000000800000000004200000000000010000000000002000000000000010000000200000000000000001000800000001000000000000000000000000000000008000001140000188040000020200002200000080000000000000000000000810000000000000000080000020000500400000000400000002009000008000000000000024020000080004000000002000400280000000000000000000804010002000200040000008000020100201180004020000800d0400100010008000000000000000000000000000000000006000000060000000000000110100020000020000800000804000000001000000000002004000000000020800000000000008000002400000000800000000100000000001000008000000000001a000080800000008000040002400004400000000000800000000000008000100000000001002200080000008000000000000022000000020000000000000000000000000040000000000000101000800100020000840000040004000000002100210000000000000000000000040000400000800200000000000000208004000040080006040200008000800020004400000000000001200008000000a08000000100200204000000000000000000000000000000004000000004000012000800010402100000002000010400020000000000000000400040000080000100800000000000000000000000000000200000001000004080140008000500004102020000000064000000010000000020000000000000100000002000040003000000010020010000500000000001000000000000002000000000004010000000000000200000200000020220000000080000000000000200000000000000000000000100800000040000400103000000080400001800000040200000000000000080004000100004000000000000400000006010000010000001200800000000000000010000000000000000000010000000000100402000440000000000011000000000000200000000000000004201000000000000008021000220000000100000000000000000000000000000000000000040008000000000520000000000004000000000000000000800004000080040000000200000050000100000084040000000010000001040000000204000000000000000000000080000002c00000008010000040000000000000040040000010800000000000401002000004000004021020012000800080012000000018000040000002001080000008002004040000000000806000420000000000402820008001000000000000080000000000000008000000000000000200000400010840800088041002100100000000400000000008000000000000800000000000000800800040000020000000000000010000022000000000004000000080000002000000000000002008400800000000400000002000000001000000000000000208000109000000000800004400000400000820000000000000040000000000000200800000000010200000000000000801000000000104000800000108000000000011000000000000000100000000000080400000000000000000000000002020000000100000010800000000040000004000004000040000000080000002000040001000001100400000000080800009001000000000404600000000800a100000000040000000000000000000000010400002800008000880009000000800001006000000000080800000000200000000002208802000000000180000000000500000100808000800008000080801000021000000000010010000000020000000000000008000000002000000000200000000040004400000100082008000000000020000004000000200000000084000002800000000010008000000040001000008000002400000000000004002000022010100000022080000000800000000000000000010000000002000000001000000000804000000020000000000000000008000008001000000000000104400008000c0080000800100000400004610000000000010000000002010000000000030000081000180000000000000000001800800000000008004000000000020040000040004080120000100040022081024000000000100000000000020000000100000000000080000000000000200000000020844000000000000000000000000000000010000001000000000000010002000004000000008000000000001000000000200000000000000000001000400040000000002200200080200000000040000100000000000000000000000000000000008000400008000040000000000000000000000000800000210000010400000000004000000400000010000000000002180000000000000000080000040000000000400100000180120000000000000000000000008000020000000400004000000000000100420000000000000000000004000400000000010000000000086000000800000000000000000000000000802000000000200000000042008200000000118000110040021400000000102000000000000020004000000080000008020800000000020008000000044000000000000000000201000000000000004000000100000800000000000000000008000800000000000000000002004002000010400000000000909000000000000000000000003000100400000000000000050001200000000000000000000000000002000000012010000004000000180800000000000000100000400080000002000000002002000000006080000000004000000000200000000000400000000000008201011000000004000008010088000028000000000000000000200000000000000042000000000000000000000000000000080000000000020880000000600000000000040100080002000000000020020001000100000000000002080000000080000000000000004000000000000028000410000000000000000000000008000000000002000000000000008000000020201000000000000200000001000000000000000000000000040000000100000000008000000040000000010000000008000000040002080800010000000000000000000000040020012000000020000000000002600000080000000000000000000004000000000040000000000000010000000000000400000000000000000000000000100000002100020000000000000020401000000000000000000000080000000201100000004100004200000040000940000000020001000000400000000000000000000000000000000000000000000000802000040000002100000010000000000000000020000000100000008000000000000000080000400000000000010020220000000000000004000000000000010800002000002000004000040818001000008010040102000000008800000040000040100000010080000000000000000000000000080008000000000000008000000000000008004000000000000000000104080800000000000000000000000000000000000040000000000000000000000010000020000000048000000000001420080000100800080000000000000000020500004200000100000000000000010001000000001800000020200000000000000000000002000008000000000000006000000020000048020900000000100200004001000000020000000800000000000000000000020021000000000000a02000000080000000200000200001000000000010000004004000040000008080008800000000001000000000000000100000400000003000000004130000000a001200000002000000003000010000000000008000000800000020001010000006000004002000000200800000000000000000000000000000000000000018000001000000000060004000000000000c0000000000300000000002000000000000002800160000080000200000000180000000000000008200000000400000000000000000000000010000102080000000000000000001008000008000010000004004000400000000002010000000008220201000000000001000000240000240200000000000020c000400000011000000000000400000000000020801000000000010020000200000020200000900080600000100000000800000004000100000000040000000090000000000800001000000200200000003020080000000028008028409501080000201020010000000004000000000002000000000000000020080000002000000200020000000440000200000000000000000040000000000000000000000000000000000000200000002000000001410008000000000000100040002044002000000400200000040004000000000000000000000000000000000020000000200000400000000c00000000000100000200000000000000000000000000000080000000000000004100000000000200000000200000000000002000080000000000900000000000000000040040000001004000010002000000000000000000004000008001000000000000000000110000000000000000000000000000000000000000000000022000000000008028000000000000000002020000080000008010000000000000000000100000000000000480002000001000000200200010000900000000000000000000100000000004080000840050000080002000004000040402000000000000000080000004001020000000000000080000000000010000000200000000000000000080000000008008001000000000004082002001000018000000000000000000010000002000000000000140000000000000030000000000000000000000000000000800000000000000c0000000000000024000000000003000000040001001000000000012002010000010000000008000000000000000008020000000000000000000002520800000001004000000100010004000000000000000000004000000000800000800000000000000000000000000002000000020000000000000000000200000000000000000000000800004804800000020000000400000000000088000040800020000000900002400001000000008000010003001002000000000400000450000480800010000001a00000000800240800000000000002000000000000480000008000008000000000000280000008010000000001800000100000000000000c400000104030000000000008041000000000000000000200000004000000410080000102000000202010800100040001002000000000000c48000000000000000001000000000000004000000010000000040000000020000000000000000000000040000002400000000000801040000000000000400000000002084000000000009000100000000004000020800000800000000000000200400000000080000080000001104008220000000000140500000000800010000000000000000000001800400000000000002000100000000000c100410000000400000000000200000000000000000000a0011000000800600000000000042000000000000404220200000060000081000002000008000000002000000000000000000000000100000000100100040000000000000000000000000000800000100020000080000000000000000000000000000400000000000000000000000000000200000000000000000000000000000000000000000000004080000000000000000080008010400000000000001001400000000000008000000800000000100004010000000000000000000800000400000200002080001400000000000010000000001000000880000002000000000088000000000000000000002000000000000020042000000000010100100000040020000702200000000000000000000000002000000010000000000000000082202000000000000800100000000100000000000003080000000400000040000040000000004020400000000000000000000000200000210008820100000808000000010100008000000040010000000008000424004000000000000010080000002002000008000000000000000000000000000000000000000002000000000000208000002000000000000000000000000000000200100000000010000000000000000000000000000820001000000000000000800000000800000000000000000000010080000002000000000000000010000000000000000100000000000000000000000000000010001020080000090004000400000020000000100400000000000001120100008000000001000002000008000100002000000000000201000000000000200000000000000000000021000001000801000080000000000000000000000020040000001000010000402000108000000000008000000400002200002400000000000040000000048000000000200000000000010000400000000010800000000000000000000000400000000001000000004000000002000800200000000000000000001000480100000000008000000000000000400000000000000000000000800000000000000400000010100000000000400000001800000000008000000000000000000804000000000080000000000000000080000000000000040080000000080020000000000000000008000000008000000100001000001000000000000200020000000000010000000000000600000000000000000900000880000004002000004000000020c00000000000010000000000000000000000000001000000000000004000000200000820000040000000010000000000024008000800002000100000000202000000004000000003000000000100000000240000002440000000000000000000000000000000002000080000000000000600020000000040000080000000000010000000400000000880000000000000084000000000000002000000000008202000000000004008100000000000000000000000000000000400000010800000040041008000220020000000000010111004000008000020000000000000000002021400000000000100000000000000000000000000080010000000000000000201000000000000400800802000020000010000000002001808000000400108000000000000000000008000000400001020000000000001000000000000008000000000000000000000000000100002010000001800001008000002000000001200400000000000400000000000001201900000080000000000000480020002000010000200000000004002900000004000100400000000000280000000000020000000010000000000000300800000020000000000000000040000040000000010001046000000001000000000002000000000000000000000002240000000000000000000000100000200000002008022020800100000000000001401000200000000000000000000004020000000000000000010040004000000000400000000000000040002000000008000008000000000005000800000000001800000020000200400000000000000000000008000000000000000080040040000000000000000000000000000000800000000000008020000000068002800000000080000000500210000000000000000004000000800000050000000000002010200080808000080080600000008020040010010040000002000000000000000000080000000010800000000000000000000000201000001900000004080000000000c000011000000008200000000000000010000000000004000800010000000000000000000000084000800000000000006000000000000000010000040000000000000040000a0000164001000000020000000000000200000000000000000008420000000200000000080002090040000000010400800001000000820210000000020200040000000000048900000014000000000020000200a000000800001000000000000200000100000000000008800000000000002000000004004000010000000002000000000000000000048800000000000000000000000820000001000000000000010000000000000000000000200400020001011002201010000100000000000000000000001080000000008000000002000400002000000000000000000000020400040000000000002100001000020020000004080000000000800000000000000200000000405000000000000000000000000000020000000000000000000000004002c0000000010408800000000010100000200010000002080010000080100000020000000000000002000000800000801000000040000000000000100000020000020000000000000000000000000080000000000014000000000020000000000000000020040010000000000000000001000004020000000020000001000100000000008000020900008026004400002004800020000048000000000001001000c01000000000000000000080000000000000000000020000000820000002080010000000000400002000002000000000010000000020400000000000000004000000020000400000000000000000200000000200000000000000800000a1280010000000000000000000000400000010000000000000000000000010000014080004404000010000010000100800000000000080000000040000000000000000000000020100000000000010000000400000080020004000000100000000000408880000000000048620000000000060000000200004400000000000000000000000010002080200010000000000088000000000000000000001000800000000000000000000001000000100000000000000000100080000000000000008000000000000000000000000000080010000002000a000800000000002010000000100000000042000000000080000000020000200000000400040000210000002002002080000900000000000000000000000000000000000000000640800002000000040004000000000020000000000000000000000000200000000000000800000014000120000000000040000000000a0080000000000800000010000020200000008104044820800000000100402000000000001000000000010000000000000020000000080000000000000000000000044000001000000000000000000000000100101004000400000000000000100040000002800000004000c012000000000000000000000000000000020000000000001020000000000000000000000000000000008000100000000000000000800000000200002c0004000000a6801008000000000800000000100000200000020000000280440000800001001000008000440000000000080002000000000200100000000001000010080000000000080001000000000800000000000000000030040000000040080000402000100100000000020000000000000000010000040000002008000000000002080101000110080202802000000040080000000000100000000400000800000000000000000001400000000000204000000000400802000800000800040000010000200000041004400000000000000020000080000000000000000000000000000000000040040002000020000100100001000000000004800000000000020000000000000000000000000000200000000000000008000000000000000180080100000020020000000000000001000400000000800061000000000400000000000000000088200000040800000400000102000000008000400000000401000008000000800000000400080000800000800000000000000000000800100100000002000000000200408000020000000000008000000040440000002000000000400000000000040100180184024010010023000000000000000020000120000000000000000007100200a0000008008001000000000000000004000000050000004000108004010000020400000041020080000008000080000000001800200000000000000000000004000204000020001000400130000008c00041000000002000001002000400004208000004000000000000000010008100000000000000000040000000202000002000400000000008000010000001000004000800000000000240100110000100000000000000000000000000000000000044000000000000000000810000000000000000000000000000024002028100000000042080000000000030000000001000000800800040100000080020000001002000200000004200000220000800400000000000001000010000080200000000200a00100000040000000600000000000080000000000040400000400800000000000048001090000020000000004008000000000000000000000000000000020000000001000880000248014010000000002010000002000002000000a0000000204040800000100480300000000000020000000000000000000000000000000010000000000000080000000000000000000000010000000000004041008000010000000020000000000004000010008000000000000000001000008048000102004000028000000800004040010880000000028400000004000000000000000000000000008000008000000000028000000000000000000000100000000800000000000000000200000010020800004008040000000000008000000082008200000002000800000200089000000000081000000010080000000000000400000002000000000404000800000000800000000080062000000010002000000020020000000c000000c000000008400000000000800000040810008000080000400000012000010060000100000000008012020000000000040000000402000000000000004002004000010004081020000000112004000000202080800400020800000000000100020054800000000001000000000100000000000000000010000000000000000000000000300000200004000000000400000000100000040000004100000040000000000000000000400200020000000000000808400000000000000000000008000000000000000010004000000880c4000126000000900000000000020000000000000008000000001024002000100000000000000080000000200001000800000000000048002080008000000018800020000001000000020800000008020002004000000100400000008000000000000020000000000004000000000000000044086084200008010001000000004080000001000180000400800000400000208220008000000000220000040022000000000200000001000042000000000000000000008000001200010040000008000040000034000028000000000000000004000000000001030080000002012080200000000110200008000000000000000000000800000000001002800000000004600000000000810000000000000080000001040000000000001800020000400010000041000090000004000000000000000104002000010804000000a0060200000800800002000000002000000000450401000002000000000000000004000001000400000004000000000000400000200000000000004000000000000020000000000000010800000200200000020040800004000000100800008000820000080000200300000001041022008000000808000008104000000000000000002000000800000040020100000001000000000082200000004110208020000000041000008000080010000800000200000002000240000000400000000000600000000000000008000000000000010000001000003080080000000040000001000000500000000000000200000090004000000001200000000000080000104000000000000000140000008000000c4000006000008000004400020100000010000000220012000040000000000000100800000000000004000200000002000000000001000000000000000000000000000000000800410000001000000100000004000000000000880100000008000000000000002000000000000000a00000010000400080008000000800000200100002000010040000000000000000000200000000000000000004400000000000000020000000000000080000000000050002008000000200000100000000800280000000100001000000400040000000200028080000020010000000000401004000040000000300000000000000800002000000100000000000000000000000000000000003020000000000000000400000010000000000800200088400000020080004000000000000000000000000000000000400000410000001000000000000200000208000000000000080000804800000200000000000040000000000000001800020010000008000000000000100000080000420000020000000080000008000000100010020000000000000000000000000000000004000000040020000000000000000000100410000080081000000000404000000000204002000000000001000000400200000000280000010000000000000000000000000008000001000000102000000001000c20000000000080040020000401000000000000000200000000000000000000000000000000000000000000000002400000000000000000000000800080000000c4000000000000000000000000000000088000000000000000000000000100000000441000000340000000000200000000000000000000000000048004000000004800000240000800004000000008200001000000040004001004000000010000008000002007020004000004000000100000080008000010000000000000000000000800000000040012000010100000c00000004000080000800000000000400000000000000000100000000000000000100100040000001800000000000000000000000000800040000200088000000000080000480080000001800000000040000000000100000404000000000040012300000000002000000000000000000000000002000010000000000000100410000000002000008000000000010000000080000000000020000000000000000000000000008000000008002000000000044000000000000000000000000000000200000000800000000000000800020000000004000000000000080090004000000000004000200080000010000008000000000000000000008200000000000000000000000000080204010100000000000000000000000000000000000020002000004000000000000080000000000000008000000000000000000002100000000000000000000000001000200002000000100000000002000001009000000000000000000000800000000040002004100000000400080010000000010000000080000000000000000000000010000000000000008004000002040060040400200000000000000000000000000001800000000000000000040030008008000000000000000000000020000000000000000000081021000000400000080040000000010004000000000000000001000000000800000080000002000000000000402000000000000000001000000240200000002000000000000000000000000400000010006000000010000080100000000000020000000000800400000008000200000000000000000000000000000010000080404000000000000000000100000000000800000000080040000004004000200000000000002000200140000000000000000000000800100010000002100000040000000008400000000000000108000000000000000400000800000030000c0004000048000000402009000080080000020000400000204000000000000000000000000400000000008000080080000000000000008204002001000800000000800020000000800040002000000000100000000000024000000080004000000000000000000002004000000000020000000000000000012000000001000000000010010000200003000000000000100100001000004000044000002000000800e00000000086000000000400800000000800000004100001000040204200004200000080a00800000000900000400000000000003000000000004208000000000000000000000000000000000000000000000000000100040800000020000000000080000c00000000000000000000008000004000802000000000000000000000025000000000020000200402000000000000000000000000000800000000500000100000000000000000000000000001000800000000400008008000001000000010400a001000000000000400010010000000000000000210c0001000000040000000000000000000000802000000020000000000000080000004000400000000001000000000000000000000020000000000200000000000000000000000000000040000000000001010040080000000400000400002000004000000000800000000000001000020000800800002482000000000010010480800402000008000400000000000002000100000000404010200020000000000000010020000000000000000000000000000040000000000000000000000000000000000000000000408000000000004000000000000000000040080000000208000440004001020000000000800000040000002003000840100000000800040000000000000002008100000000000000000040020000000000000280000008000410100000000002002040000000010000000000000000000020000000000000004001040000800000000020008008000300000000010000000000000000000020000108000000002000080000400000000000000000080004000000000000000000000000000c40000002060000000000280400400000080001000002000018000000410000000000018000000041000000000040000008000000004000040020000010080008048002000000020000000000404000000000004000000000000000004020080408000010000000020002800000000002000000000000000002000000000010000020000000000040000200100000000000000000004002000080000000180008000000020020000000000000800010000400000400040004008000004000000810000010020002040602000018008004000000004000000010000400020030080800201000000020010004000000008000c80000000000400000000000020000000000000008000800008000000030a0021004008000000000000000000000000000000000000000000400800000000000002840080002200200000041000010400008000000000400080000000009400000200040200002000000000000000000008040800000000000000300000040400040801000000000100004000002800000810040000000000000000000000000010000000000008000000004000000000000000800801100010000000000000000000000020080002000000000000000002000020000000002000000040000000000000000000200000000000200800000000000000000000008000000200000000808040010000000000020000004001008080104004020200000000000000008000000002000000080080060000c10000000048000000000000000000000000800010000000000010000400000000040001040000048000200000004000008000000800041020001000000004130000000000000200000000000010008002000000100000000010000000000000100000000002008000000004080400000200010110000020003080000000000000000001000800000000200100000000000000000000000030080000480002000000000000000000020000000101000000000600010001000000000000000000000400400000000000008000002000000002000004000000210000101200004011180000000200000001400000020000004000000000000800000000000010000820800004042200018080000000800840000004100002000100020000000c00001004000208000b000000000000001000004000020a0000000000000208000000000040080000000400000200000010000040000000200000000000000000000000000004010020001200000000000000000000000000000008000000300000000400000000000000008000000000000100000000040000010000000220010040000000001000010400000000000000000020800004000000280000000000010000000000000000000000200000001000006000410020010008000000000001000000140020000c100000000000060000000000000008000001000000400000208002040000400800000000000309400a0000000010400000000000000040040008000000100000000400080000000000000200001840000040000200000000000000002000000000000080800300028000000080000000000118000a000000000020110000000400801800100000000006000000400000c00000000804002082000000000000a100c00004000400022000000010000400000002008008000000000000000120000000004100000000020000000000000000000000000001000000000000100000100000000012000084000000000000200000000000000000000000000000000001000000808000000000000200000008084401002001140000000000000400000000000004002002040200000000008000000000010000000030001000000000008000000000000000000044000000000000010000000020042040000000004800000000040020000100000000010002009080804000000000000000100100000000000410000020020400040000000800000002000000100000000000000004000000000000000000010008000000000000000000000000000000002000000201000008800100000001000004040210000200000006000000000000000000100000000000000000000000000000004000000140000000008000000000100000400000200000000000000000000000000401000000500040000000000000020000020040000000004900200000000000020000000208002100000000008200000200000000000500000000200400400000400000081000000040008000000000000080000001000000090000000000004000800000020040402200002080200400000010004240000800000100104400200000020000000004000100000840000020500000000000091000004000000000000000000000000000c200000000004030802000004802100040004000000000000000001010000000000000010000020000000040000002000008030002008000000000001080020000000010000403400000001000001000001000000200000804100810000000800001000000008000010000802000000000100000008400000400000000000080000000000100000000200000000040008000800000000000000000080000000004000000004041000000000000002000000000000000001000408000000000000008000041080000000000008040000003801000800040000000000000000010000000000000000000040800000004000004008000010000000100000000004000010060001000000000000000800000000800000000020000000000000000000000000020080000000000020000000000000000000000000000000000000000000000000080000010040800000010000040002000000004000000000020001000004000000004010400000400000000400041120000400200000000000000210100000000000000280048020800001800000000110180400000010400000000004080000000004050000401000010040000000402008000000008400000000000000002000000000000000000000000000000080000000800000002000000000002020900000000001000002000800000008000801000004800004420000000400000008001002200200880200008000100000000000002018020401000008040000000001008000000000000080000000000001280000000000040000410000000002000000500400000000000000000000000400000400020000400000000000000000000000000000200200000000080000400000001200000400000008810040220000100000002000004000000000200000000000000020008800010000200000000000000040000000000000000400000020000000000200000020000001040000000000000000000000000000000000000000000020200000000000000200400000010040000000000000004000010400000100000000000000400008000000080000040000808000010002080000080000001004000080004000000000000010000020410002004000000000040000024010000000000000000000000000000208000000000010824080000000104000100008000020000040004000100008100000000003020100000000088020000042011000020000008000080480000100000010000000800008040001200000010010000020000000040000000000008000000040804000808000000014000020000002010000200400000008020000000000004000000100002000000000000008000000000001004040000042000010010000000002000000000000000000000000000100004000000000000000000000008000008000000000000000000000000401000000022000000000000000000001000000000000000000000800000000000000000100000002000000410000000000080008000000000000000000000000000000010800000000008000001800000000080020000400000020001000000000000000000000040000000008000000008000000400000000800000200000000002000000000000000200800001000000180020000000800008020000000000000000000000000002000000000080000000020000200000080110240010400000000000020006000000010000000008000000001002020200000900000000000000001000000000000000000000000000040000000045000000190004000000000004004000000000000000002800800000000000000000008800000000000000000800000000000000080500000000000001000000000000200000100000000020000000000000000000000000000000000080100000440000004000000000000204400000000010100000000000004000000040000002001002000001200010040040004014100200000000000000000040010000000000000000000000000000000080000000000800000000000000000000000020000000008800000000000000000000000220000000000000000000002200000000088081000080000000000000004000000000000001044200400208000001d010000000000004000000000000000000000060088004000012000000080400000000008000000000000000000000004100000000001000000100080004000000000804800000000024000000010080000000200008000000200001100000040080100000010800c010000000420002000000080000000000100300000000000020000000000080080000010000000120000000001080900000000002200480000000840080000000000000500000000100208010000000000000001000000000018400000040000000000002000000000000004000000000000000000010000000000000000000001000080000000004000004000002c400000000002002000000000100000000000020000000000808000008800002400000000000000000000004000000000001000100080000000000001200000000010040808001002a0010000000080800800000400300800000001040080020200000000000100000000080080000000200400001000002400000008000620000000012000200000040808000000200100000000000030000000012090001000080040004000400008000040002000000000000000020201000000000010004000000041280800000000800000001000000004100000000000000410000002000080080000000000000000000000000601000001000000000000004004000000000002000100000000000010000002010008001800000200000002000000000008000000000000000000000384000000400000040040001001000020000200000000000000880000100000108000000400000000000880000001000002000000000c004000000408010002000001002000000000001020000000000000000000010000420000080000000002004000000820201000000000000000000000000000004002800000200200804100080480000000000000410000004000000000000000000000000000000000200000000021000800000004008100008004000000000000000000000000000000000000010000000200000000024101000001000040020000000000000000000000400000000000000c000041000000000100000810002000000000000000000200008002008000002040242002000000000000004020000000000002000808000000000000000000001000000004000004000000000000800000190000000400000000000000004000000000040000100000000000200000100000080000080000008000000004002a000010040000000000000400000000000010000000000200000000000000000000000080000000000000000c0000a0001000000000308c0000000004000000000000001040002000000000000004000000000100200000000000200200802800000000000008800011000004000000000008000000000000100000000000001c0000064000008000008700000002000024000000080020008000000000000000000400000000000000000000c00800400000000000000000000000041000000000000000080000000000000000000004000000000000c01000080000200000000040000000000000100000400008030000000800080000000000000000081000080000000020100000002000002000000000000120000000010000000000000100000000010100000000000800000400000001000004000000000000000001000000100001000000000000002000008000002010000000000000048000000000000200401400000000000000010000002000120000010000000040000000000002000000010000400000004000000000004000000040020000c0300008008000000000001400000200808800000010800000008802120000c00001201080002000800010000000000000000000000000002009000001004000200000008000800000000000001000610000050000010000800004410000000400000000000100280004000001800002000100000000000080040000200010000000a00040100080400000900000120000030000000000000400000200000400000080000201000000202002a0000004002010001002000000000008000000020000000040000100000008008000400000000000080000004104000002010000000020008000000040000000000000100000000002001001200000018048044000081000000000088110000000000000000000000000000110000000000000000002000000000000080000000000004402008080010000000000010000009000000000000044000000001000801000000000000004000000000001800000000000080018000000000000000000000000000040410050002000000000800400000004004000000010000008020100000100000000000000000002000001001000000000000000000042081000000000000000020000000200000200600000000000404000004000000000000000000001000000100000000004400401000a0010008000000080000001000010040000000800200000080000000040001000800000100000040200020000010000000400000000000400000800004000000000400820000001000000080000000000010002001000800010000004800000000000010000000008002000001080000000000000100400000000000004008008000000000041000000000200004000000000001001020080400000000000000000000000000000000000000400100000080000001000000000801200100000000440080000000000000004000000000000000000000000000000000001000000002000000000200000000000002000000004010000010200020000100080000010000000800000040210000010200020008000000000000000000200000000000000000000000000000000000001000000000000000020000000404000000000020000200000081000000100080000000000001802000000004000001200000000000020004000002400000000000000400820042002001008008000008a00010080481000000240000220000008400000002100000000000000000000040880000100000101000800200020001000000000000400000000000000a00000020000000200000000008025010000000000000000000000000000008000000020000004250000000010008000000000000000000000000080000000000000002000000000000000002000000000400000400022000000010020000000c400000002000000000000000104000000000000000800000000b000000000001800000000200010000004000081000000000400000000000020000000040000040100000000000000400800000100280002000000000800400080000100008c0000000000008001000800020800001000000000c030400000000000000000000008008000000000100010080000008008000000000004000000000080000000000000010000000000000000000000000000000000000000800000000000000208000000000400030000000080004000100000000000000000000002000000020000000008000000000000000000800008004000000088000000081000000040004000000000000400000100000000000000000000000040000004008000000000000000000000000000004000020002000000100000000000000000002000000800000000000000000000000080000000000000800800000000010000080000001000000010000200000000000000000000140000000810400000800001000108008400000800080020002000101004000000020000400000080000000000000001020000000000004040000000000000000000000010010000200000000220000008000000000000000808018000000200000000000100000000000000400000000020480010200000000000000002000000000000000000000000000000000000000200000000000000000000000000000000000848000002000040000400002000000004008000000400100000000800000000000480000000000000000002080000000002080000080000000000008002441000000004000100000000200020000000000000000900000000002000000000000400000000000000044000000200000000004000001004020000000000800000000000001004000400010000000110000800040020500008000010000100000000000200240000040000004001002000802000002000000000000040000c00000200000000000200000000100000000000000020000000020002002000000080000108800090000000000000000000028408000000004000000002100000000000040000400200000002900000008000000000400000000080000000201040200000000001040001000800000000000200000000040080800000000040100800002100180008000000000000000000008600000080041120800000000000000000000000000002840000000000000000000000081000000400000200000000000040000002000080006000000100000000800900000000000001000000000400100100022000000000000000000000000200000000000080100020000410000008200000000400000401000010000000000000040000010000201100000048000a3000000800010100000000000800040000008000000000004000800000100000040800000020000008410000000008000000040002040000000000008004000000801000001000000400000000000000400000200000000000082400000200000009000010000401000000000000000000000000008800000000000000001000000000080208000000000000000000000000000400010030000000002000000000401800000000000800000102000000000020000000010000080000010001000000000c00802000201804000040000100040000000040004000000000100000800000020020002004000000800008041000000001100000000401000010002000000000000480000000000002084012400000014000000008400000001000000010000000400000000000580808260000000000000800004000000010000800200200000000000000c00000004001101000000000000200000000000000000008020c0000080000000000080200044000000000000000000001000004008000000040000c0080240050010020000802000001080080000000000000002010100400000000000000900000000000000000040000001000001100108000010220000020000000010004000000100000000000000080000000000000000000002000000080000000000000000800000000400000000000000200000000000000000000000802000001000000010001000201200000000000000400000000000000000120000000100000900000000000000040000000c000000040200000000000100000004004000000004000000000000008000000004100004000000000c000000010400800080200000000004000401000000000000000000004000000001000010000000001802020000000000000000020100800000000000000100000000000000000000000000000008000000001810080000400010008000000000000004000000000000000100000000080000000000000011000000000000020001000404000000080000000040000201001000100040000002060000000000000000000000000000000000000080000000000000000000000000100000404010008010000000000000000000000000000018000000000000000008000002202080000080024014000001000100000000000000000000400424004008200000800820000000000800000000000002800000000200600000000000800c0000004010010100c0000000002001000000000800000000000000004000000000000000000000000a0808000008000800001840000000000000000004000010000000800000000000000200000000008000100000000000000008000000000000000000000010100000000000000600000000000080000000010010000000000200000000000000000000080000000000000008020001000400000000000000000001000000200000040000000000000000001000000000000000000000400008000000000040000800000000000400000000000008000c00001002000000000000000000006080020000000000000008000000000000000000000d000000000000001400008008000001000000200000a000002000022000006044000000020000000000000100001000000800040000000040000002009000000000000000000400010000800000000000002000400000100400020000000000000000000001000000100080002000000068000000000000000008082000000800000008100000000001000000000000200000000400000801000000000000004000400000000804040200080000000000200000000811005800000000000100000050401050000800000000000000000300080401400010008000080001000000000200020000000000004000000000000a00000000000080000000000100000000000000000000400000000000000000000000000000000000100000004104000400040000000002000000004000000400000000000000008200000800000100100000000000000000100a0000200304100100000800000000000000000200001000004000000020000000000080000000000000200000000020040400000086000000000000008000000000001000000020002000000000000000002600140000000008000000000001800c000000000000000000c00000000000000040040400000040000001000000040000040008000600000000000001800040000400300000000000028002000040002000000800000000000200400000001800000000000004200002101002010000040000002000000020002000000000000000008000020000020000008000100400000000000000040020000000400020000000000000000000080000000000008010000000000000600800000000001000000000002000000000000204200000050004010001000000402000080000000000000000000000002000000020000844000020380010000000012000000000010000000089040000800080004000400004002820000000000040000008008020020092100004800000000000000020000200001100000005004000401800000000000000000208000000000005000000040000000002000200200000008001c04000041000100000000020080040002080000000000000000400002001000000000000000008000000000000000000000018048000002400000000000040000000084000000004403010000000000002000080000400200000000000000002000020204008000080000102000000400000000400800000000000000000000001000000404000000020000000000000000000000000000002000000000000000200000000000010800040000000100028800001000400000000000800000000000001000000000000000020000000004020000000000000800000200000000100000400000244000040000000310080000000000040000120000041000000c0000000000008020000000002000000000000240000002000000000040008020000000100084000000020004000000000000000000000000000000000020000000080000000004000001880000c0002000000002000000000030000000000080848000010400000000000000408000000000000220010001009000040080000000000100000000000020010000000c01000000000004800110040000012004002104002400000034000000002001000020000001000002000004000000500000000800000000200000000000010400000000800040000200000008000200000000304100000000000000400000000000081000800040000000000008000000000000000442000000000000200000000000004000000000400002200000000080000042048010000000004000002000000000100000800042001000000004000400800000000000080000000400000000000001000000000000000000000000000000004000c00000000000008060180000000000000000020000000000002200200110404000000000208000000000000000021000000000040800000000000000000000100000001000000004000000000100004020000000480050180000000100010800000000000000000000080800000008020200000220400061000400000000000800200000000800800200004010000000000010040004000002009020002008000002000020000000000000020000000004000000000000140080000004000000000000801000000000000000080010400000000004000000002000500002000008000000000001008000a040000000000000000400200004a000000000020020000008080004008000000000100100020000000000000000000000000080000040008200000000102000000004020000000008100200000000000011004000000000000000000000080000000000000100004000000000000200200200000000000000000000001040800008000410010800040060840080000000040800080800000000000100002000008000000020020000020000080080800000110010000801001001000000000000404010000000000800000000000002000000000000800000000000002001000000000400000000000000102000000000000008000000008000040800000000000200000000000000000000000000800000050c01000000000000004004000000000800020000100000000002000400000000000100810000004000000000000008000080400000800000200000000011040c0000004000000100000000000020028000420201000280000000000050000000212400100800100000030000400000000008100000000000000400000000000180000000000200022001000000000000000080000000000000000000000000000000400400400000000080000020010000080002000000000000000000080000200102000000002800000000000100000100040000000180040000000000000100000100000020010002000000000000000000002400000000000000080800004000011010000000000040000020000000000100401000000000800020020000000010000000000000c01000000008020000000000000000000000000000000000000010000020000200008000000000000000000000002000080000000000000000000000200100004000000000004000000000000000009000000000040000100000000000000000000000000000100000008000008040001080004000000a0000000400100000000000002000000000000408000408000001000000400200200000000000200010004000004000000000000000000000400400000000000000000000000010000000001000000000000000000000000002000000003004000100400800002000000000000000000040080000000020000000000100000000010002000000000000000000020004000000000002000000088000000000080228000041000040000000002000000100000008000000000001800401400000000040080000000000000000000000002001080000000000100000000000000001000000000100010002000000000100000002000000000000000000000000082000000000000400000200440000000008000000010000100000000401000000000000004000000200000c000084008012000001001000008000000000000000000000000000000004400002000000120400000000000004022000040481000000000400000800000000400300000008800000000000042000010000010004010000000000080001800010000c00000000000001000000000000200100040000000000000000001104000000000001400040000000008088000000000000002000000000000008000c00010000020000010004000000400000010000080001042040002000004000000080000002202008000000000000000000000802000080200002000000020002608000000210101000800080400010000008000000000000000000000000042000100082300001030200008000211040800020000010121006000000004400001000000000000004000004200012c000008000010000000006000010000400208100000000001800000011000000000000040000080000088000000004002000000000c00000000000003000000000010200022000001800000000200000008002000000000000000200000a000000010000400000004100080000010002080000000001110000080428000040010000000000000400000000020000000000000800000108040002080000000080400000000000000020008004000010600000004000000098000010000108008002001040820480000000000000040100080000000000010000001008004010000440000400000001100000404000200400000000000080000002008c00400000008020000110001064400000800024000000c0000008001000200000000200000a000002000400200080000020000000000040000000000000101000000000020004000000000000830000000000000040000000000008010001021400200008022000000020140008000000010811000000000000000000000000000000121000004000004002000000001c0000040002000200000001000008828000800010001000100401000a000004000000012000820000000000020000000000400002400000000000002000000220004000800014c001000000000000000002400000000000008000010000001004810000000200020000002000000000000000000000000080000000040000000c000400002000000000004800400000000000000001080000000080000000000000003000000000200200000400030000200080000000040000240000000110000040000020000000000000000c0008000008000080000001000000000502100040600020008000000000001800000100000010000000000000000000400000800000000000000040000000008000000000000000000180000000000020000008004200008000000002000804000000000000000000022000000400004000000020000010003002000002200040200000000000000000000000000000000000008000000000000000804002200000000000012000000000000000008000000000000000040000000100202000000000000000106800000000001000000000000000000000000041000000000500024000000000000820008004000800000000000000000000000000200000000000001800800000000100004400200100000000000800000000000000080000802400000000002001100000000401200000000005000802080000010001000000000001000100000004480000000020000000000012000000000020000000014000100000000000000000080000000200000000020000000008000402000000040000000000000004000000000000002000000000400000000000001004000008004040000000400040000080220000000200000080080800800000000000100084000000004004000000000000800800000000000401030000800040000000000802600000000000208000000008003000600000000000004100000000010000000042002000000400000000000000000020000000010008000000000100000000000102000001000040000200010000400000000840000000004018000000000000002008000000000020000000000000400002000100000000100020000000000000000000000000010000100001001000000000000004008008000040800000000140022002000000000002000000000000001000000000000000000000002000000400000000000000000000000000000001408082400000000880000000000088000000000000200002020000002000044004000000000002000080000000000000000000100000009000800200000000000028000000000008000000000000000000800004000408000000010001000000002000200000000004000000000002000000000000000000800000020000010010000100024410000000020000100000020000000011001000000100080020000000000000040000000000000002010000000000000200000001000020000000000000008000000000041000000000228104000020001000900000001200081000008002000000000018000000000206000000000000000000000000000004000000000000010004000000002044802208000000000220000000000000000008000000001001100000001000300000040800000000000000000000010400000000000080020000000000000000000000000100008008000000100000000000001010000040000000140000000021008000000000000004000000000000080000104000000000010000100800000090000002000000011010400000800100000000000000000000008000000000000000000008000000000000020000004082004000800000000000000000000804200000000024800020000100000040100020020000000801000000000002002000000000000003000000000000400000404002000000008000008000000100000000100000108200000004000000000000200000000020200008000000000000000000400000000000000804000000000040010002000000800040001040800088000040a104000000000000004102000088000210005000a0000000002001000400040002010001000200040008200000800080000001900001200000002080244008014000000800000000000000000a00000240810000008000000000810800000000000020020000000000000000200000000020002000080030000000000000000001000080000040000000000002110043000008000400004011000020000800000000001400600000000008001000001000020224000000004000800000000404000000004000000000000000100000000000000000004000000000000000020000800800800000080000000000000000000c0040000020040000010000100000000208000000400000000008000000010000800010020008000000000000020000000801004400004004000400200010080020000002010000000020000000000000000000000000000008000000001000000008000000000000200100000000000020008000000000000000008000000060000000002200000000001400000000002000000002000001000800000000300000000000000000000000000000000000000020000000008000000040000000000000000200000000000000000080000000000000200000020020080020004000000080000010000000008000000000000208000001040800004000800000000100088800000000000020040000000004000000400820000000003000000000000200000400000004010000008001000000000000004000010001000000000000000000001000000000000000010300082000002000010000000000000000100000800000000000022180000001000d000000800040000006000008000100000000000000000000000000080000400000000020000000000200000000000000000400100110020000000002000080010000000000800000020040008000000000001000001000000200000000080000000000006000000000000c40000000040000000000000000000000041000000200200000010040400000040440000000040000000000002080040000010000400002000084240000000000040080040010000100200024100a020000081888000080000100000000000020000180081021000000700000020000044084000000000042001440000400000000000800001081000002000100000000400008000000000000000000000010300000000000000000000010020000004000000000000010060000000122000010000000c0000000600008000001040000000000001000000000000024000000000000800000000000000000000000000004800000800000004800001000000002020000000000000010004000802000000000000000000040400000002000000000080000000040000400000000000000100000000080000100000000000000000000000040000021200000000004008000000000000400200000000000000000000001008008800000000004000000800000000000000000080000000001000000000404800000100001000001000000200000000001000400000800008080080006000002000000400000000000280210090104000000000008000000000004000040000200000000002003000080000000044800000000000002004000010000000000000001001300000100004404100000002c008000002000000000000002000000200000008080002000001000000000000000200000000000000080000100401204010000c0000080000008400000220000000000100000208000000000010004000000000000000000000000000000000000000000001004000000020100000000002000000000400000000000000000000000000004000000400100000001000018000000400008000000000000000000000000040800020000200000000010000002000082000000000000000060000008000000000200080000290000000000000000000400020000000000200120000001000000000100000000000000400000000000000000402004001000000000000000404000000008000080000000080020200000401080000000001000009000000010000000200000400240000006020000100000000000020000000000018000000048000022000000000004000000000040000000080000000000002100824000a000402000900020000000120000000010010000000000000000002040000105004000000000000000020000000000040400000000000000102008002000000000004008000140001041002000004000000000000080100000000000008800000000000000000800800004000000000000000000000000102400000000080401800000400000000510001001000000000200000000090000000010001000040000000000000000010000009000000000004008000000000000020100000800c04002000200040000000004000000020008001040000000008000100000100400100000000008000400000000000080000d000020000001800000000000080810000000008004000000000000000000000000200444000000000001000000000080200080100208000000000800020000000000000000000000000000000110000000008200000200000000101000002008000004800000000000000048000000000000024204400800080800000001000000000000000000800000000000200250100000000000042400020000008080000800000400000002000000010000000000002000008002000000000000080000800008000020021001000200000000000010002000000001001000000000600200000000000000000010000000010100000000000000000008000000108000000010000400000000000080000000000000000000000000000040000000100000000000010000000000008100c00000000410080000000010000000100000000000000000b800002000100000028000000000000000400000000000000000000000c08000000000803000000000000600000480040000002000000010000008300002000020000040200090000000000000008000000001040000008080000010008000a000000000800400008000000000010008250004012000821c0000400000410004010000000000004000200000002000010000100080880000000000200000000000240010000000000000000800000002000000008000000010000002000000400000080400000000020000000000000000000002601080000008040000000200000000000004000020000000000000000200102000000000c000000020001000001000000008000000000000040000000000000000000000000000000000000000000025040000000000000000004020000000008080000000002000200000000000040000000000100000000000002801000800040000080100080000000000400000000000080000000000080000001020090000000000088000000000000000000100000000000000011000000008080000000020020000000800005000001000080000000008010009002008020000000000004a000002200104100000100000000000080108200000000208000800005050001000080014200044004202800000c10040200001040000002000000000000080000000000020080008020000002000000000000040000000008000000000000200002040000000002440100000100000020000040080200050000000c0000000000000000000800000000000000100000040000002000800000000008000000000801880000000100004000000000000022000000000000020012000000000000201000020000000000000100080006000220000080000000200000000008400000000000004001008000000000020080001000010002200000010000100000001020010000000001014000002002000080040000000000000100000010040000001100000c0000000008000000000000000000004000000000002082400010200020000010000000280002000000010000000004000211008000000000004000000000200800000400800000000000000000080010000000020000000100000000000000000000100000000000800040006020000040100008000400020000001000000000020828000008140000020000000000c05000401000100040000000000000000000100000000110000000000402000040004000008000000200000100000000008000001004000000080000000000000000000004000000200000040002020000040004000080000000000420000000008000000000800e0001000000005480000000140000000000024000022000001002000000400000000000800000002002006000000000000400000000000000000001000010000000000000000206000000008000008026000000441000002000100000001000000000000000002000400000000000200000000000000000000000000040000400002000000200000000000000810008000000100000000000000000200000000000000800000008040100000800000000080100000000000000210004c0000000000000003000000000000000000002000000000088008100000240000000000004000000000000c20008000080000000004000000008008010000000000802400000000000000010008004020101000000002000000200000000000000000080000000000000400000000c01000000000002000000001100400000000400040840000000400004200008001000000c00000000000120000000000000040000000000200000000008000020000004000000001000000000080000000004000000000000800000000400006000004400800008000000000401008020000000080000000000000000000000000080800000000000000000020040000408000000000000001000000000000100000000040000000808000002408020000040001000000000000008011840000000000000001000000000024002000088000400000008200020010000400000000000800040000000042008100000000400004000100000004010200800000082000000000200030000000000000000002000001000004010000000010000000000000000000000000002000000000000001000808040000000200022000000005004008000000500400400000000000000000000000000000042000080024000080000000080000000000002000010000004000040000800000000000041008000040000900000000100020000002000010000400000008800001008000400048a00000000000000012800000000400010000000000000000044000000000004000000000008000000002000000004000000800008001000001000001000000004000000000000006040020000000440000010000001200000100080202000040200000010000000002000000000000000000020000001000000100004000200100800000008000000002000000040000000040000040000000004000000000080000400a00000000000000000000000000000000000000000000000000000300000040002000800200000050500400000100010000000000000000000000000040000000080000008000002002080000000000008000500000000000030020001040000080004001120010000000024080000000000800000010000400800000000000003000000018000604000000010400020000010000000420000000000000000000008000000000100020000000000004000004000000a0000000000000000000800000000010440000000800000000040000000004000000000000000002000000000000000000800000000000200000000000020000400080001000000800000004080000000200800000000800000000000000000000000080000000000000200a00000000000000080004000000000000000008000000100000010000000000000044000008002000000004000109000000000401000000021000000101000c00400000000001040000000080300180000200000000001000000000000008000000100800000000040100020000100140440500000420000040000080000000000010004000000040002000000000080000000000208000002000200801000002000000040220000010004000000000280004860000040000000020000000000000001000000000100040000000000420000001000880080000000000010080000000082000000000001400000010000000080000000000002001000000000000040010000180000010018100000860000020100000000004408000c020004000000000080000280000000000000200000000000040040000000001000100000000000020200000000000000008000000000000020000020000000800400000000a020002000004004000000000000000020000000000000000000000000000000000000000000080000800000004000000000000000000000000000004000200000000800420000000002000000000040000000000000000004000000080200000000000000000008000000000000000000000001100000008041000104000000100000204000020000000014030004000002000000004004100000000000082000000000000018000010004000000002240100000800008800200000000000001000000020012000000000000000000000000000000000000018000000002400000000020000020000000000000000000001000000000000001003000008000000004000800000000800000000000800000000800012008014000000404000001100001000600000001100002000000000000000000400084060000000000000000000000104204020000000020000000002080100000000200000000000010000000000000400a00000800000000000008000000000000000001000000004000000020010000122008000000002010004000000040000000000800000000000102000000000020000000020000000000088000000000000020000000000000000000000000000100000410200000000000000000210112008000000440000004000008000000000004000000000000000400000000000080082080000000089000000000001002008000010000800000000010000010010200000002000000800000000000000020004800000900000000000000000040001080000000200000800100000041000040010000190000004000000000010000002000008000180000000000022200400020040140092000000040000000000000000100010000008211000004000000044001000000008800204000004080000800000003000000000000000000400000000200000010000000000000888080000200000000048000000000000000000800008000d000000002600000050000040000880000000000100000000400000000840200000204802000000008800400000200100000000000000000000002000080200100008080008000000000000000800040000000000000080008000120000000000040000000000000000001000020010000002004000010800001000000000000100000002008000000000008000002010080024002000000004002000000000002000000100000000000041000000000000204000004000002c200040000002000000200010000001000000804200080104000000000000000000000000000000000020000000000020008000002000000000800008000000000001020000000000000000400000000040000000080000000000001800000000000000101000000080000000040000004000020000022000000100000000000000008000000008000000080000000000000000080000000000000000000000200008000000000000000080000000000000000000000002004080080000010000000000000000000000000000000008020800000180000000040002110000000000000000000000200800000000000000440000000000000000000002000800000000000000000000000000000000000408000000020000000000000000040002000000000000081004000002000010000440000400008010000200000000080010800000100100200000000800000000005004000000010000010000800c000020000000010000000000002000000080100000081001800004000200000008100040000000000000004000100000200000800800000000200002000000040420480200100010040048000000000000402000000000000024000000000200000002000020000000400200090000004000010000002000100000000008080001000081000000000001002020040080100400200000000020200010040000000000a00000000040000000000400000000040000000000002000200000004008000000000000000000000000200000000000008000000000000000104204080004000010000040000082004000000000000800040000800000000000000000000000000000000000108000040020010000000000000000000000200040001000000010008000002080200000000000220000040000000000080000000002000800000101000000000000004000000400000800000000200000000001000000000004000000080000000100000000000020001000004000000000000000040000000000010040000104000008000000000082000000008000009000000000001004000020002000000000400008008008801005100000000200078000000010002002000000208005002000000002804040001000100000000004000400000000100400000800000080040002020000000080400080008020000010000004000000040000000a20410000000000000004000000000008000001000400000010002000000002000000100000000001000000040000080000200000c000010000000000000040000000000008000000000000c20068000000006800001080000000080000000000000000000002000100000800000000004002008000000020040000010000000000110000000000400000080000000000100200800000000000800000000000400000000000000000000800000000001000000000000000010041000000000000000001000001040000020000004000280002000000001000000000000100004000004004008040010000000000060000020000000000000400000000022002000000000000208000000100001000000010000000002040000000000080000000000000004000000000000000000010000000000008000800200000010000000102000000200000000000000000000622100000000000000000200000800000000400a00000000002008000001000000000040000004100000020000000020040000000000000008000000000000000000080000001000000000084004400220000080000002000100000020000000000000004000080040000000000000000290000200000000000100000040000000008040030000002010100080000000220010001008002000000000200000000100008004008000000000100020000000004004000000000030000000800002000400000000040000004040000000008000800800010000000580002040010101000008000000200000800440001000000004000210040400000000000100000000000020009900000000400000000000000200080000010020014008010400000001100000000020000000010200000000000000002000000000000000040000001000000040000008000010280010020001012001004000004000200000000800020000088002000080002040400014008000000001000000002200008000000000000040000009010000000000006000800000000800000000400020000000000000000000000000000000000000000000000004800000000000100000000000000400000000004002000000040000002000010010000b08100000028001084000000000000000000000020000000080020004000000000000000400000000000000040000088000400000001000001000000000000004100000000000000000000000020000400000002010000000000000010010000000050050000000000000820000000000080000000000000040000000000000000210000000000040002000000020400800000020200000000880000800000000000000000200000300000000002000020000400000000408004800000000040000000000002000004000000000000021000000000000000400010020801200000000200002000404000000008000000000041000100a0040000000040000000000002000380000002080000800000000008110000000000020040000002806008000050000000004002200000010080000000000020000000040000000000000000000000000000020040000000020400000000000000200082000000000000006000204000000000000000004000000000001000040000008000101400000000004040000000200400000400000000000110000400000000000001000800008000000000410000401000000000000000000000000140000000100000080400002000000000000000040000000800000000080000000000000641000000000040180000200000020010000001000000000000000000200100000000008800400000000100202200010000000000000104000040000000000000004080100000060000000000000000800010000000000000000000000000000000000000000000000000000001000000004002000100000080002000020000000000004002000000000000000000000010080000004000000000008000002000000000020000000200000800000010000002000000000010008000000020001000000000200100004200000000002000000000000202000000000000000020000800200000000000000000000100400082000000200000101000018008400000000040001004004008030200000000001200000000000000000002004000000000000800400000000000000008100000000000000c0000000000088000000000000200020000000010001100000004001040000000000002100000000000020000000200000010000000000004000c00400000400000000001000000000000100000080000040480080000000280000004020001801080020000100008002000000004020010000800400000000000080002008800000000000000080000080000000000000800000040000200000000000000002800000000000101008000200000002104000000000000000000000000014000000000000000004020040000100018000000000000000000010000000000000000000000410000001004000042000100002028008200000000000088000400000200000000000000008400000000000000000000000000000004000800000000000000000080010000000200000000000000004000000800000000000000044000000000000000000000010040004000000000014000000000000000001000000000000000024000100000020080001000000000000000000000000100000100008020100000000000010000000040010400000000000000001000000000000000000002400000000000004000800000000000008000800000001000002000100000020c00000004001000001000000000000000000000020000000000000000001000000008000000800000000000006004000000000400000001000000000008000000000000000000a00002008000040100208000000020001002000010000000000000000400008000000001000100200000200000402000000000080100c0000000000404100000000001080008000003200000000000120000000000000000004000001800000000000000000000000020000004400000000008800000000800800200010000004000000000104000000001000808080010000000000000000000400000000000000200020000040000000000000008080000000400020000000800400000200080000000040024000000000000000000000000000044001000090000000004000000020100000800002080000008000010000000000080000000002000000020000018005000000081808408000000000040210000000000000000000000000000000080200000080000000008000000000800001000000000000010000020010001000000000000804008200000000010000410008006008004000000000020100800000004a00002801040000000c00000002000001800000008000000000001000000001000300010008200008000000000800000000040400000200004000004000000000020001200000000000008080000000000000004000101000000000000002000000200000040c0044000000008000430002400000002001000042000000000008000000010088800000000010000000008000040000000003008000001000180000000020800200000000100000000000020200080800200000008086900000004000640000000080040000090000020000000000500000002000000000400018000000000001000008002000000000022080000080014000200000008010040010404420000000000004000000048000280000000800000040100000000200200080000001001800010000001910000000020000000000000200000000000000000008800008080000002000020010000400004000041002000001008010000000000000000100000000000010000000000000000000000000000000000000000001000000000000000000000000000402000420000040000000200000800000000000000004000000000000000000000000000000000110020400000000c000000000000800000818004002000000000001000000400000000004200004000000018000000000006000000000400000000400000000000000000000000800000000000102000000000110058000000000001000000000400000400000400000000000403000000008008380000000020008000001804000000000000000000001800000000000104000000100002c40000200030040000800000001000000000000200002001000000000400000000100001000000000000000000400000000000000000000000000800400804000000000000400200000000000201000004000000000000000000008000000000000020000000000040100000000000000000000001810200000000800004004000000000800000000200000000000010100800108001008040000000000200208000020000008000000100000000030080100204000000200008000000140000000400000000000000000000000000000000000000001000000140008000120000090000000100040000000000000000000010000000000011002008000000000000000000000000000040000000004000201010000001081000000400004000000000004800040000010000200000000000200000000020000000000000000020202400040002090000000000000000800000000a0000004401000000000100002100000002410008000000080001000000000000200804000000000800000000000300000000000000000100000402000000400000004000000000008004000000100000000100100000100000000002000000000000020000020000000000000000000080000000004000010400000000000020000010000000001080060001000000008000080000000000000000000080000000000000000000000000000000402000000000800000400200000001000000004000008000000040000000000000000000000010001000000000000100000020000000000001000000200100002000000000000002020010000000000000004000000028800000000002000000000000800000080000000040000000000000010040400010000040000001000008000000400000040000028000440000001200000000008000802000180088108000010008000000000000002000042000000008000000000180000080000000000000000000008000008000000000000000100000000000000000000000004000000000000080000000000000000020000000000200040400000000000000000000000000810000010000000000004000000200000000002000000000000001084100001000000000000000000000400000001110000024800100000000010000800000001000800000000000000000040001008000040000000000000000000000000010000000000004200000000012000000000000000000000000000000100800004008000100000400000000400000400220880120000020400100000000000800080000000104000000000000000000000000000400200000000000000000000000000000000000011200001000000010000000000000000000000004000000000000000200000000000200020004000080040020020000020000080000c000001800002000000004400000000000800000002000000000000000000002280000000400000000000000000000000000000020000000040004000000000100000000000500000000001000002000000000840020000200000000180080003000014202000000200000000000000400000400000021000010000a00200000900641000008000400000c8800008000000000040020000040000800000000500000000000020000800000008000000000002000002000400000000010001010080002000200000080400000000000008200000000000000010000102008000000000040000000001000000010000000040000000009000000000068020000000004044000800040000000002000800000000410000000005000000040200010000200040002000000000000a000000000200000090000000000000010000000000000000000000100000600002001000006002088000000000000000000080000008020000000000000000000000020002000000000000002000200000000000000000000002000000400004400000000800000000100000000000004008000000000000000080000000000000000000000000000000400000008000080200000000008000002000000008810000040000000008000000000032000000100000201000000000040001000000400000a0002000000010004000000000000000080084400000000000000000000000000000000800001000001000800008000000000080000080006000008400000000000a00000020000000004080002000880c000000000008000000000010001084100000100004000010000000806200008000000018010000000003000000000080000000000000200000100000040000000000000000000000000008000000000000080000000000000000000200002000000000040500000000000400012000001000000000000000080000800020000900000080000000080000200004840000000000000008008000000100000000040000000000000100000000000020000000000000000020000010004000000000000000000000000000200000000000000000200800100080c00000088040000000000001801100000000000004120000c00000000000001000000000020e0000000004004100000000001400800000010404000010000040800000000000000080002000080000000001000000000008000000000300000000000802000000002000011800000000002000004000000008000110002000000002000000000400000400000002000000000000000000080080000040000200000000001040200000000100000c0000000000010010000000100000040000100000600800002800000000004800020002020000008000080000000800000000008000000000008800008000000010000000000140040040000000108000010000021040220000000000000018000000000000020100000200004000000000800000000204002000000000000400080010000000000002000000000000408000000000000000000000080080001000000000000200000000000000000000000000000020000000000100040000000008000080000000000000000020000000000000000000002000000040000008000000800200000000908000020400000040200100020010000000000000000000020000080000200000000004000000000000000000020000000000000010000000080000040000000000008000000000000000000000000010200100000000000000080040040000001040004c010040010000010800000204000001000000000010000001100000000000000200000100008000000000000000000004040000100000000000000000000000020001000048a0000000000004000200000000000002000100000008010004080000100089100080000000000080040002000001000000100000800000200100000502000000008000010200800000000000400000000000000000000020000000000004000000000000013000000000002024000020048000000000040000000000010000001000080000000000800004000000000000000180000000000000000000001000000008800020000000000000080008000400800800000000800400000000000400820000000001000000000000208020000000000000000010000000000004000000000001000000000000000008020000000040000002004000000000000201000400001020080000100008200000000020020004000008200000000000000000000100080000004010008000000010000000000102000000000000400000000002082000008000000000000000012080400004000400200000000000005000044080000000200001000000002000240800000000000020000000810000000040002000000000020400004020000002000000080000000001018100004000004020000000000080000400000000018000000000000800000004000208000080042000000080001000000000400004000020400004000000009000000000000200000000800000000000002001002001001400000000000010000008000000000000000000008220040400000000800000110000002000800000a444002000000004000000000000400000a0200000000000100000000000002000000200000020000004000000010008008000000081010000000000200080000000040000000000002000102000000200000400000000000080000004000400000000000000000000000000000008000000000000000404400000000000040018000000402200004000000000100000000040000001000000000000010000110100000000000000008008000800000000000012000000000000000000800000000008000100000020000000102000000800004010000c02000020000000110000080002004880003200000804000040002000000000100008000000400000000000000000000400400000400000001000000000000200000280044000000000800000009100100004000000020000000000000800100000000000210201820000000008004048000000001000000000400000000010001000980000002240000402000002000088009002200000001000000000002000000000000040000000000000000000004000400002080000000000010044000000080000000000200000080000400000000000000000000000000000000000000008000000000040000300080000900100800040020008900400002000000000002040002000000010000000000011000000002040020010001000800000000000500010000000000000000000020000000040002000000100000000200200000000001000000000400000800000000000002000000050000000000000000c80002000000100004000000000000000000000020080000000000080800800000010000200000000000008000000000000000000100800000400800000200100080200000000000000000002020000000020000200000040000000000000001000000000001000000010000040100000040000000000c08000000000000000000000000000081000020000400008080080000000401010104000040000102001000800084000000020000000001100040800000802000020000020000000080040000008810040100000000000120005002000000008810000400000102020000000002020000200000000080044000020008008028140000001002400004020004040000800000002000000400000000010400401000000248000000020008800000000100100000001c0004000000020000800040000080000008000010000000100001800000000100000008000002000000100000000000000000000000000400000000400001005002000080201010020000000082000000004000042000000000000100010000000000801000000000000004100000000200008000000002000800000001000080000000000000000000000000400000000000400000000000000000000008002000001000000000000008200000020001000020000010000108000020080000000002000044002000200400080001100000000000010000000004080000800000000000000100000001000000400000000082080000000000600020000000040040000000000010800000000000004000180200004000080008020100040010000002000080000000000000000840000000988000104000000000020410001000000002000010000004400000000000001000000000000200004004000800000000200000000004140000100080000000000100000000008c0000000000000000a081000000000000000030004000000a00000000000000000000004004100000100804010020010000106000200040000010000008000100000010000000000000000000000200000000400000000000000004000000000000000000600000000000000000000000008002000200a000000000000002000000000000008000000100001000000400000000000000000000000001000000020000010000000004000000200000000000000800000000800100040000000000000004000000000000000000408000000000010400006000000000800004000000062010000000140000002000000004000000080000000400000000001001000000000000200001003000000000004000000000000800000008010400000010048000000000000000000008000000000000000400088000000000002200000000000001000880204000001000010000000000000000004000000000000010008800000000000006000008000000440800020000000800204000000000000000000000001000000000044004400040000020001000000000000200000000000000000000200000010008200010000000000400000000000000040000008000002000000000000000800000080100000004002024000000000002000008000000000000000000200000100020200000000000400100000000021000000000000000000000000000900000000000204000000002000000000000000000000001000800000000000800000000000000000000000000000000000400000000100000000400402080000101001000000000000220000080000000000000000000000110002004000000000200000000000001000004000000000000000000000000300000010810400400004000000000400000400000000000001000800000000800000000000000000000020002000000200010000000010400018000000002080000000000420005000000080000000080020000004000480000008000000000400000000000000000004020040000200200000300048020004020800000400000100200000002000000000000008000000010001000080000000010000000a0000040010008000000000000100000200800004000044003020010000000000002000000000000004000000080000080000000000000000000000000004000000300004200000001004000000000000002220020000800000000010000002000002000000000000000004000000020080000000000000000000000000080000000000000200022010800001000408004000000001000000000000000000824000000100000000000000000000040000000000000000200820000048000000000000000000000000000000000000015000000000c00000008200081000000000000200000000000000000000000000001200000000000000000020004100200000000000000000600000000000008000000004080000000000400000000000000000000000000000100000040000000000000000040000000000000080000000020000000000000004000000000040010000000010410080000000004010000042100000041100000008008000080000000000000000000002000000004004000018100000000000000040000004000000100000000080020002000100000000010000008028000000008000000080002000002200800400000000000000000000001000020000120090000448000000000001000000000001000000010000800000000000402000220000000600001880006000200110000000000102000010000000000800000800000001000000008000400020000000000000000000040000000000000000200000020400000000010000000000000840000000040048088000014000001000000000800000010000800400008000001000002000200002000000000000048008000001001000000000000000c000104400000020020000000004008200000000000000000800200100800000000000000000000200000000001000000000004004504000001000001000080000000200000002000000000002002800000004800000000000480000000800000000000000020000012200c0000040900008100000200000030000000000000000000000000100002000000010000000000000080000200110000000400000000040000000000000000200000000002001000000000840020000040000000200000000000000000002000000000000000000002000000001000000008000000000020000000010004000000000000000000002000000000001000000480010000000400001000000000010010000000000020000000000000400000000400000200100000000200010001000004100040000000000000000000200008000000000400000000002008000000000c000000000000000000000000000000000004410000000040000000000008110020000000020000000008080080002000000004000009001000400001000100000000000000000040008000000008100008020c1002000000000200008000000040000000400200000000000000000002c00000000000001400000000000000000000000800000000000080004000000a000000000000000000000000040900000000000000200000000000001000000000010104000000400000c00000000008004000240000000000000000000000400000000000000000000000000000000004000000000800002000030000012000000000000000000000000000000000300000000000000000002000000400000000000000000100000280000000020000000000000000000000000420400008000000000000000800000002000000000000000000000100800000000000000200010000000000000000000000000000000000000000000000000031000000400000000008000000000104c020002500010000000000000020000000000000000000101000000000000040000004800400000000000000000100000000000040801002000000802000004400008400002000081000000001000040080000000100000400001000000001000080000000200008000040000100000000800000200000800000080000002000000000005400200000000010040000080002004000000000002002000000000000000208004000001000000804000010000000400000000000002000002000400000000000100000500000000020001200000004000200800000001000108000020300100008000080000000010040004000000000010000004080000010040000000000040000000200008000000000000000400400000000008000000000022000000001004081040000020080020200000000000000001000000200400004000000000000000040000200000000000000110000020001000000000000000000000000020000000000040080200000000010008800000000000000000001010000020000040000000400001008000000000000000000040b0100000004000002000004000100000080000000000008200800000002044000600a0000400000000408000000000000020000000010004400000000020000000000000080040000000012000010000000000000008000400000080000000000000000020000000080000000000000000000200000000000000002200000002000000010000004000000000280000000000000000000000000000010000000004a01000000000400000000000000010000000008000000000000000020000000000000000000000000000004200400000000000000000004000000000020000200808000000000000020001000400000000000000800010000080000000000000024000000100002000000008000000001008000400080208000400000002080000000004008000000000051000004000000000008000000000000204001000400000008000000000000000000100020000002000000080000010000000001004000102000000014002400000002004000002000000020000020000000000000000000001000000000000000000201800000000000004020000000000800000000004000400000020000000000000808000000000002000000000000000000014000004800000000100080000000000000000000008000004001000802000000100000008200008000001000000000000000000000010000000040000000001000000000002400300000100000000021000400000000000100400000004040020000102000100000000000000000000020000000000000000800040000000000000000020004000140040200010000000100000040000040000008026000000020000000000000010010000000080100000800800201000002082144000000008020000000001002000001000000000000000000000000000008000000000a00000010000000000000000000000000400000000000000000080020100000000000000400000000200080000000000000000104028000000000000280020000000050000000200000000000001000000000000000000000040001004000008000800800000220100000000004200000000000000020000000000000080000020000100000200000000400002000000080000000000000000000000010008000000000040040100000208000000000000000808000002100000000000004020000000000000000000000000040000000008400400000000000400000000200000020000000c00000000000080000000000040000000000008401100001000400000000000000000041000000020000100000000018820000001000000004000000000600000000000000000000000000000000000000000000000000010000000000000010000002000100000020000000000000200000000000200000000000c00000000800000000000081000000200000000000008080000000000200000000000000800000800000100000000000000000000000000000000000000000000000000000000000010000040040001030c0000040000000000080004000108000000040000000000100000200000000440000000080000000001008000020000000400400100000000020000080000000000800000000000000000000004000000000000000000000000200100000040000002000000810000000000010000000002000010000000010000000000024480000420000401000011000100000000202000200000000800000000101001800400000000200000000000000021000000000000004000000000080800000000000008000000000000000000080002000000000002004008000010000600000000000000200100000001002000000000300040000000000020000000040802000000000400001000100008000000000200800000800400002000000201000000200000040000000800000200000101000200000002000200000800008020000000000000000000080000000004200000000000000900080180020000020200000001000004800000000008000000000000000000000008000000000000100000000400000400000001000000000000200000042000800000000000800000000000011000000004004000000400000002000000000000400150000000000000000000000080000000400000000000200002000008000000000000000004000000041000000200000100008000821030000200100004000010000000800000000000200004800000000200000000000000020001000000100000800000100080000000000000000002000000010020000000040000000000000080801000000000200000000000040000a00000004000220001000001000000080090001000000000002000000000000000080000401000000000000000000000420000000000200000000000100000000000004000000000004c000000020000000000000000000000000000000000000000000048020020000000020080000000000090000004000008000000000000004002000000000400001000008000000000001000000110200000040000000000000000000000002000040000040000000000008000200180000000000010400000008100080000000000000001000004000000000001010000001002002000000000000000000800000000100048000020000000000000000000c10000000000020100000000000100000000000000000000000000000000000000000100000000000000000000000000000010008102000004000000000000000000000000000000000000000800000840002000000000000000000000400000000000021000000000000000000000000200000000000040080040010040000001000000002000000000000000000020000800000000000002000000000000000000008000000000000000800040002000000000000000000000000000000000000000100000000000000000000000000000000000000006000800000200040080004000000408200040040008040000000000020001000020000100000000000000000040000000000000000200000040000400004080200008010000000000000000000000600020000040080010280000000000000000084010000000000000001000010400080000000000104000800802002001004001000000000000000908080000410000030200000008005000100200000004002180004000880000002000000000000000004080040000002010000000080000000040000200000000100040018000020400000000008000000000000020000000000004001000001000080040200800000010010800000800008100000000000000800004000000002040000100008400001040000000200008000000008000000000040000000000000000000000000000000000010000022000000040000000000800000000000000000000000000200040008000000000100008000000000000000004008002c0140084000010280000000080000000008001008000000000080000000000010000000000001400020000000000000000000000000020000001000000040080110000000000000000000100000008004000600000900000000000000000100000040000000000100000000000020100000080004000440000000000080000000000001000004400000010000000008000060040020000008000200000000000000800000000000100008204000040400000016000000000002000000000000000000240000000060000000000000080100800800001000020400000000002400000000000000206400000000000000000080040000000000000020000000840080000000010400000800800000000000000000010401200081000000040000000002001101000000000020004000010020000000000200800000040000000100000000000c0000000000000100000000400000000000002000000000000000000044000220000000100000000000020000400031000040000004004000000020010a000000000000400000000000080000000000000000000000000000008200810000020000040008000608004000080000000000001002000000000000000001010000000000010040000220000000000000800000000000006000000000000400000808000000000000020000020002004004000004000000008800000000000080000020004000000800000000104000001000100000000000100000000001000002000040000000208000000000841000080000002000020400001400000000000008820000000e00000000008900000000000000000100000001000000001000002000100020000004000401000000000080000000000c000001000080120000000100006000001000400040200001084000200800000000000400000000000200001008000004008000000000000200000000010000400000000000802400004008000000400010000000000002002000000000000000000000000000000000002008000000000010000000000080000012200000180000000001000000402000000000409000000000000000008000000000000031000000022004000004000000000000041080000000400014000000404000800000000000000000000000020000008208000000002000000004000400000000000081002000000100041080000820040000020000000100000000000000000004010000200004000000000200000008001000000000008000000000000000004000002000000000000008000000041001001000000000000010020000000000020000001000002000000800040000000010000020000004008000c00000000c00000004000000010010000001020000000000000040000000100000000100040000200000000000000000010010000000000000000000008000800600000000000001000008000000000000400000020010000000a000000200000c0001000000400000000000000000000100000000800000008000000009800800000016200002000880000000400400000000000004000000008000010001c000000028001000a0000010000000000000000000000400080000000100000000000000040000000040000100000008400020408000000080000000400a000400000000000000000000040800000000002000000000000000000800000000000000000000000020400000000100081000201001010200000000000000000200000000000000000000000000800800000000000100008000000810000000000000000000040100000000000200001000008000000000000000000000004080000000080000000100000200000000000042008000000000004020000000000000400000812400002000000c009000000000000000000010180000001020000008000000000001000800000080000000000100000000200000010000000a000000400400100800080000200000010800000000000000000000100000000100000080200000000100200000000041440000220000080420000010000002040000000440000000000000000000000000020008002080000040400000000000000800000000200201000400000010008000080000000200400002000800800008008000100000040008000000410040020080800000100088000100020000000000000904000200000000800000000000000080400000000010000000010000040000000000000000000000080000000200000000006010000002000000800000000000000400000040000000000008100009000080020000004000000200000800000000000000000001000000000000009000000000100000000200022000800800000000000800000000000002000000400000400000000000100000000000000000000000080000000000000000000000000000020000100000000003002080000000000800400000004080400000000000000000000400000100000000000008000800000000024000000000000000000000300000000000000c0000000042010004000000100000000002020000200100000080000010000040a0001800000020000000004084100001001000100400020000000082040000100000000100300000000020020000800000001040002000000000000400040000000000000000000010002000000002040000800000008000000000000080000000600100000000000204100000200000000000000000000000000200002001080000804010040100000000000000000200000000000000001000000000000400000020000001000000080000200000010001020000010000000000000000800080000400000000000000000000000000000000000000000000001080000000000000000000000002000000000000004800000012000000008000000000000000000020000210000000000000000000504010010000000080000000000006000000040000000000000008000000002000040000000000000000600000400000082000000404000000200010000080100000000000000001000040441100008000041000000000000000000004000001000000000800000000000000000021000006000000080100000000010000003000000020000020000044000001000000400224000000000000000200000400080000020000004004000004000002010000000040000004004000000040000000200000100000000000020040000000020000000008000080000000020010000050004000000000000000000064000000080000000000008018002001000002002200000000008010000000000000200001000820004020000000000010000000004002000000000000000200000800000000000002200500000000400000000000000000000000000000000000004800118000000000004000008000020080800005000000000802200400000000020000000000000008000000000000080000040000400000000000001000000100000200001800000000001000000400200000000820000000080020000000000002400000000004040000080000000000000020000000000000400008000000000000000020100000000100080008000012010000020200200000800040800800000000100000810000000000000000001000000000000000000080000002000000000000008080400000000000000000000000000000000200000000000020001400004200400000000000021000000040000000000004001000000001000100000008000000000000400000020000001000002080040000200218020000000041000000000000000400000000000800000000000000000008002000000000000000000001000100100000000001400000000400000000400010000000001000100100080004080000000200100000200040000200000880002000000140000000100800020422000000100040020000040000010000000000480000080000040000000000000000001000000000000000004040000000000c00001000000800400000000404000120800000000000000180000040000000000001000000000100000008200000000000000000040010000000000000200000000000000000000020000000000000000008000000000400020000000000004000a00000040802020000000080000000000000000000000000000900000000000080000000008000400000001000000000080008000400000200000800010000000000000000000802000000000000000000000004000400000000080000004000000000400000000400001100000000004000000010000000000000001000000100000040000000000000400000000401000080000004800000024000000000000020004000200000000000001000000002000000000000000000080100000000010000000001000000000040000080000080001808000000000000000000100002000008000000000010000000000000010000000000000000040001000000000001000800009000000000000020000000400006001000000800080000040002000014020000400000000800600000000008000800000000020000040000000010000000000000000210000000001000800000010000100040001008000000040000000000000000030000000000000000000000000000000000000001000000000000000042004000000000010000000100000000200000010000210000000000000000000080000002000000000000080000000000040000000000000000800000800048000000000080000000008000000100000000000000002000000000000000000002000000002004000200040300010000000104082000000000008000000000204010000010008000000040c008002000000000000000200000000140000004200000002000000044000000000000410008010020002020000000000000000000000080040000002010000000002000000000000008800000008000001000002000000000400000000000000000020000001000000000000000000300000020000000000000000000200024080000801100002000082000000400000400000000000000000040000000000000001080001000400000040800400000000001c000000000000040400006000100010000000000000000110000000000002000000002000000000008000000000000100000200100000000000800000002000001000040000004000000000000000001000800000000000000100804000800000000000002000000208002400000000005000200000800000020008000000000000000002000000000000400000000000000000000004800000000100008000000000000000020000040400000000000002040080000002000000001000000000800000000000014000000000000000000000000000000000200000804001800000000001602400008200004200000000002000001000000040000000000000000040002000000000080000000200000000000000000000000000002000020000000000001080200000008051000002000000804000000008000000000000001000000000200000000100100a020002110000800000000200000000000000008081001040000000144000000000010810081080000002001000000040002000000000001000000000000000010008200020000000001012000008000000008400000000006000004020000011000000400200000000000020000010101002000088002000200000000002000200000000000100800002000000100008000000000000002000200200000008000820060000000080400000000001000480000000000000000100008000000000000000000400400008004004200000400000000801080080000140000200081010000060804000000000000010220800201002401000008000021040000000000400100000020001020101000000200000400030810002088000080404200800000000000000002000000004002000001080000000000000000000000000008000000010000c00000000000000a000800080004020800800000404000100000000002080000000000008008010000001004000000000100088000018000000000400020002000012000000000000280280000000000000000000000001000000009180020000000004000040000000820000000400200000001000020000000004000002000000008000000000080000001100010020800400c0000000200008000008040000000000000400000000080041800010000000000800000000000000000000800000000000080008000200000c0000000000000000000001000010000000100000010400a08000000000042c000400000000020000000000000823000000000000040000000202100100000000804020000000600240010000080000000040000000000089800001080000002000000328000020000040c008000000001801000000000801000000000080080000000001000000000000008000000020008000000000800042010000000000000800000800000002220000000000501100000000400000020000000020400000004000000000000000000088000000000003200000000080840000000002000000001000008000000800001002090000104000000000000020000004002000000002200000040020024000000000004000001000000000000010000000000002000000002200000000001100000000004012008000000000000000000000000000000040000000020000000000001000000200080004000020000000800000000002100001000000000000000005040000000000008000040000000000000000000000000000840002000200020100000000000040040000000000a200000000000004000044000000010000000080042000000000000800001100020000000000000000400000400000040200000000000100004008004020002000000800000004000000000010000400000000041002000000000000408000000000001000008280100020011000000080000000001000004400828000000000000000040000000002000100014100000020900000001040002028010000000401000000001800200000042000000180008006000000200400000100040000000000402120000021001000000200042200000400000008000000000401800401000000080000204000000020000800000800082000000000e10000000008000800000001000100022010000500000000000000000000000800400000440000002000080080000002200200000800000800000000000100002000000000000800000100000500000000000000020000000000000000041000011004000000000040082000000000800200000000008040000000000000000000200000080000100000000400000000000004000000000000010000000000002000000080000001000011200000002040042000000000000000000000000000000000000040008600400010000000000008000000000000000000000002000040005000710000900000000a0100000000010040000000000200000000000400024000004080800c00000008000001020040000000000000080004000000000002000000004000000000008000020000000080200080000000800010000a00040000000000000000020010000030000000400000400800000000000002484088001100c00000008000100000000020000000000004400000008001200000000001000000000000000000040000000200020200000000800800814000008000100800000100080000000800010820100000808800000000000000400082000200080000000200000c001202000002000000008024040000000000000000000000000000000000880041080010102000200000000400000000000000000200001000000000000000100000000000000000000000000048000001200002000000100000040000000000000000000000404000000008400400000000400000000000000000010000000000028000012000000000400000000000000010000080400100000000000400080100000000000200000000000100000000000000000000000000b80000008000000800020880000100000080000000000000540000000000000200000000000000000008100000000401200000000090000000000000208000000000048400000200010000140200100000000000000000000110000000000000000010000000020000040000000010000022000000080100204020000800402011000010080040020000040204010000048000000540080000000008000000000000000000004000000000000620000002088060090000408200910009000040020000080000000000000000004008000000000000000002080040000100000000010000000800000000010020000000000000000000000000800001000000004000408000400000001014000000000300000800000080000004000000800040800002000000000008000010001040800000000000200000000000008000001000020000010004000000001000800000000000000008000000a000000000100000000040020000000000000008040000000080000003000100200004002010000800000000000100000000000800002000040000000002201000080800200000004080300000000000000002000020000020100000080000000010010000000000000000000000100000020000000000000002000000000000000000004000000000000001000000000000000000001000400000000004001200000000c00000048000000000000000000000040000000000000100000000000000000000000000000000080040000010008000300000800000200000200008000c000000000000050010000000000800004000002000000000000000100000000000000800009100000000000020208000000004000201000000002000000000040000000000000000000000000000000000000100000182000000400000008000000000000000000100010000000000004000000000001000000400000100440000000000000800000000000080000000808000c000010800000020000001000006000011000000000000010000000000020000000000000000202000200082000100000008000000000001080000040000000000000000080100000000001000400020020000088000000000000004000000000000000002000000000000000000020004000000800000010000000200002210900020020000100000000000000800002400000000000101000000001020200000014004000200008800020000000000000200000040000001000002000008010000200000020020000200004010000000000002022101040100000000004202008040000800000200080040020000040000080401000800000002000000000000400040000810001004000090000000100040000000000404008000000000000002a000000000000400000004002001800001000008241000001000000004000101010010a1000010040000240040020000040118000000000420000200000000040000008000000100000030000122000004040008000000108080000000000401000000000080100000000008800000021800000000004000000000000c00000000000000000000400800000000080200000000200000000000000000000000000010008000000108200000000400002000200000202200000002000002000022000000000000040a000010000000000020000000002010000000000100040000004002408000000002080800020012080000041000000000000004000200041020000002000004000008000000800000800000000000800000000000020000000200024000000000000000000000008000000000000020080000000800104000000000000000100010000080004000800000000a000208044000000000010010000000000002000000001000400000204000900000004000001400000000000080040600041181008000000000000000000000000500200000080c0001000000010000000000004000002000000000000000000000202000020000000002000050040000400000000000000000000008000100000200000000400080008000090000000040104841040000000040000000001000004004000000001000000002000044000840000000020042000000000080410000200010001000100000008022000000000000000000000000000000000000000000000000000000000000000000000000000000008000000001000100000200000020020000000800000004050000000000000000000000800000000000002000000080000000000400000000040004000800000000000080200000000002000000000000010002100000000000220000000000020000000000100440040000c000000000040000000088000000000000000880000000000000000822000000202000008000400000001000000020010000000010022000002000000400000400800000000000200010000000000c000000000800800000108000000000800000040000000000000000002100000040020408000000000001000000000000a00000902c000000080800000000100032000000040400440000800081a0010800000000004000000000000050480400000032000000000000040000000001200100000000000020000000000000400000a0000000080000400000000008000000000a00000820000004002002000100000000800040000000001085000100000000000800402000000004a0000800000000000100000000010008001000000000020100020000004088000000000018004500000000000000000000040000000006000000000101100200000000008000000000001100000000100010008000800040080800020000000000000010000008000081080080000000000000024000000000000080922000800010000000200000000000000004000002000802000800008000000000001000000000000000001000000100000000000000000204000000000000000004000000008000000000000200080000080000000030001004020000000000000020000000000001000000000000010000000000000040800088000000000000000000004000400000000010000020000000000000001000200480001000100000000000000000000800000000000040000080000000800000008100000000000000000000180418000010000000040000000000800100000000000020000002000000004000400000000010500010000002000080000008000000001000090000086204010000a0008080000000008020001010040024000000004000000000802a1014000010000200000000000080000120000000000000000000004200020000200004000000000010000000000400000000000000000003000002000400001000004000200040000044000000000008000000080000001000100800000000800000000020000001000020000000000000000004008100400000400000001200000002000a20010080800002200080000000402400000000000080000000018001000400000000000100000022010804000080000000000000000048000000000008000400000000000000040000000000000000000440100000002000200000000004000000000000000000000000000000000000000008000080800000000000000000000000000010000008020000000800410000100000180000080000050002000002002000200300000010042000218000000000000020002000001000400100000024080000200008800208000020000440020000000004004000000000000000000200a00000000000100000040104000000600000000001000010840000000000000000000004c000001001000000000000020000000000200020000018010800000004000100000100011100000080006000000001000000000002000100001000000000000000040040001000800000004800400000000002000000000200400000000000000000000010090000000200000200000000800000800004104000000000000000000100400000000108000001008800000000000200010000008000400000010000000000010000000004400000202000001000000000000400000000000000000000000000040000000000400000910000008001012100000000000400000000000000000000000001000002000000000001484000000000010000000000000000000001004000000000000000060000000000000008000000000000000100290000000000000820200080000000000000100000080000002000000000010000040000000000000000000000000000000000000001000200000000044100000000000a1000000000000000000000002000000000000000000010400200080002000000000000000000400000000000018000012000002000100000000600000400800000000080000000000800000000000000000000000800000000000000000000000000804000000000100002000010401000000004000000200000000100210000024000400000000000000040000000000000000000000040000840000010000000000021040000000000008000000000010000000000404000000800801000000000000200008000a00000000200000000080000100400100080000000001010000000001000001100000000000000020892000000000000700001000000040200000200000000000000400810008800000004000020020000400006180022000000000400000304800080002000900002080000100400000008100000000010006048006400000000000000000000080000000002000000003000800000000400600000000000000800010000000100000200000000000010000000000000020000000002008000000200000100100000200000000c000000000200802001000000000000000000000000800400000004000000010c0004400002000004000000000000008008010000004480a0000080000001000000080000000800000000000200100000000000010020040000100000000100000000040021004000010000000000000000008000000100000100400040001000000000810400020100800200000000000000020000000201000000100000000020000000080200000002800200004004000040102100000000000400012440000080000040000000000008000002300800001000000000001400000000400000020000800000004000000010000010000080006402000004000000010008008000000000000000000000000000040000800000002100000000000020400000402000000000000208000000400400000000000001100000000c002000000800000008000000020000000000900000000000000000002000000005001008002000000041020000000000000000000000000000020000001800000018000002000810000000400800040200040000008202000000000000004000080200000010000000000012000000004002000000400040000800800000010000001004000000000400000008000200000000000000000008000020000000010800000000030002000080000001000000010000000804000000400000080000000a62000000000000004000000040000000000080802000000100000000000000000000010800001200000004100000000000000010000000400000202000000000000800000000006000000000000088000000000000000004008000000000000100000000000000000000000000000000000000102000000000000000000100000000020000000000000000000200480800020000000000000000000080080000000420800000000000000800000000000000600040000000200000000020000000200020800000900004000000800010080002000080000400040400000001040000000000000010000000000000000000040080000020008800800000080000000000010000000000000000020000040000010004000100000004010020000000002100000200000080000002420008080004000000000000000000000000080000000081400000000000000000a000000000000000000100000200000001000002200080000000008000800000001000000004080000000000848200000000800040000000000082000000a00001000200005000000000000000000000000000000000000000002440001048000001c000002144002020000400000004000000000000100000000c40000000948000000010080000004000000000000004008100400200400000000000001080000000880200100040a200001000000800080000401002000005000000400001080000400004000000008002010000000000002800000400000000081140000000800000100000000000020101000048001000000000000000020400000000000000400000000000008200000000000000000000110008001000000000000010000400400000900000000002000410400000000081000000000080001000040002000000000000010000010000100020000000100000000000400000000100020100000000000000000000200000400000000000001200000220000000800000000000102000000000000000000000004000200000000000004000000000000000004001200000820004009000009000080000002000000000020010200000000000000480000000040043000000000000200020200000011000000080108200000040a100000000011400000000003000010000000030010000800400000001000000000402280000000000400820000000008010000000000020802003000004000000000020000400200800008000000000000000000000104200000016008100000100000000000102000004c0000000080000000000000000200080000180000800000080000100010000000000000000088400002002010000820000000021200000000008000000002000020000000000004000020100000000010000000004004440000000202208000200004000002000000100000000000010200000200000000100408800000002000100000000008000000020001000000000010000003000200000001080000000010088000000000000400000000000000000108800400000000001080020000000100000000000810000001000000000000000000014080800008040040003003080088002400000000000000800001004042000000000000008000101000001000088204000000000000800101104200008000000000800002000000000000400002000000080010000000000400000000401020200000000000000000008000000000201000200000008000020210000000000401901000000002100100000000000000000000000000000000000002000000c00010000000882080000000000400000000000000002002000000000200000040000120800004000020100100000000000004000000000000000002000000000004000000804000000000040002000020000000100000000000081000002000000020000008000004000401220000000000000008002008100000000000000000000002006000000010004009000800040001040040008000000004200000000004000000000000000800000000000012000000000000400000000000000000000000000010000000002000000000000000010000000141100000040002000000000000000000014080000000000000000000000100000001001000000000100004000260000000800000000000800040102000000800a4800000000000000000000004000000000000820000000000000000080000800000402000004000000000000000800008000000000000900000004000001020004000000000000404000000000000000440000080000000000000204000000000240000200000400000010000000000800000000000080000000000000000000000000000080000100000000000040000000000000000000000002000000000000004300080000000000003202000002400040000000020000008000008000000028002000000000000400100000410000000000000000220010000000044000000000000002008000000000000000000000100000000620008008000040800000000440002000800000000000000400400000000008300000200000800000000000800000010060c00004408000000010044080010000002010300008000006040000001001000000008000010022001000000000080000004008012800000000800018000000002001000000000401004000000100000000200000000000009000000040000020800100000004000000080000000500001600000004000445000000000000c0000000008002000000800000000481000000000000200000000000040002000000000100000000000000040000000000030100000000000020800000100004000000010000000600004000000000000000040000240000000000000002000040000020000002008000000000008000001020001601400000000400220810000000000080000180000030000000000020000200000006001040800000000100100000000000000001004000400000002040000000004000000000008400000000040002000000000008000000000000080002200220000000100000000000000000000000004001000480020054000090040002080020000000000000080200810008000004080000022000000080000188000000000811000030180000000000000800000800000000000000000000003000000000000000000008000000080000042010800000210000000200010000000004000000004020000000000010400000001142000000000000000001801800000080800002000000000000404000000008000400200200000000080100000008001000001800008200000000000000800040100040000000000400000000000080400000000000001000000008000200100000000000000004000004001000010000000000000000004200002c000020100400000000020000000408000008000040401000004000000000600000000000001000010000000200000000000200100000000000800000080006100490000000000000040000000090004008000000000002000001004000000000000000020002000040000010000000000004000000000000020000000000000000001000220800000006000000000100800000001000000300100080000200000004000008000000010000808000000000040000000000000002000000000000000000020000021080008000004000000000001000000000000000010004200000101000000004000000000000010100000002002000000000001100020000000000000000000000000080000000100400400000000080000000000000020000000000000000200000009000600000000100000000000000000020000000000004200800080000000000040002800000000200c0000000010080000000008000004000b00000100010000008000042200010000004050000000002000100000400000020001001000000000000200400000400000000100000000000010000100000000000008000004000000002002000200020002020000000008000008000000010860000000000040000000004000000000000004000000000600500000000100000000020000c00002000081000401008010000000001080000000000000000000000000000402000002010000000000000008000000002000000000100000000010000000001020000000001024004102010000800000080000000000000800020008002004000400000400100000000000030000000000080400100800002800000000000000000080000000000000211040000000040000000008008000000008000001000000000400000000020004000000809800510000008002010a400
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1284505599 4 lowWeights highWeights (1283981312+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1284505599 5 lowWeights highWeights (1283981312+i))

section Proof


private def parentMask : ℕ := 0x20008214000014008000000000000000000041810000000000000000000000000000000000002020000040020010000020000200180000000000000000000000000000010000000000000040000200000008000000000000402200042000200800000008008000002001000000021000010000100000000000001000000001004000000000000801000000000002008000000000400041000000400000000000041000110000000000100000108000000000000000000000000002200000000000000000000000440010000000000000100100000040800004040000000000000000800009040080000100000800080000000400000000000000012000000000000202000000010000001000000000000000002000000000000001000000000000000008000000000000021000000081404001000000004000000000040a0000000c000000000000000000000000000000028000004006003001004000000800000000000000008000000000000000000400004000000000000000000000002000000000000000000008000000200000000002000800000040000140000000010000000000000000200800000000000000000000000000002000000000000000000000400000000000000800000000000200080005000000000000004000000000000800000000000000000000000000008000000000040800004000080100000000100000000000008080000000000000000000000001000000000100000000000000000000000000000000004120000000400200000004000000000000000002000240010000000000100001000000000000020000000500000000000400040030000000001100000000080000000020000000000000000000000000000400000400400000000000002000010000000000000060080000000088000000000000000000000000300000000000000000010000000000240800000400000100000000200020000000002000000000200000000000080000000240008000020000000000040000000000000002000000000000000000000000401000000004000000020000000000000000008008000000000000000000001004000000000001000002000002000500404000000800040800040200000000000000000008000080000000000000000004000200000008000800100000004000000000040000000000400100000000200020000024001084000000000000000401001040800000000a00000000000004800000000000000000000000020010000000000000000004000000000400000000400009000000000040200001000000000080080000000000800000000002000000000400000000080000000004000000a0010000000000002000000800000000000000400000000000000000000008000008000000800000000000000800000000000800000000000000000000300008000001000000000000000000000020400000000000800000000000000000000000080000200001000000000000008000000000040020000000001000000008000000022100000200000000030000000000000210024000000000000080000000000000000002000000002100000000120000000000000400000000040080000000000000000000000000800010000000000000010000000000000000000084000000000000000000000044000000800000000000000080000000000000000000000000000050000008008020000000000c00080100010000000024001000000000000000000000000000000000004000000004000000020080000000000000000000000000000000001000000000002000000008000008040000002001080000010000020001000200000000000000000000000000000002028000000004000200000040000000200000000000002002000000000000100000000000000010000000800001000c00000004000004000060000001000000000000400000600000000000000000002400000000000000000008000000000010000000000100000000000000c000000000000000000000080000000000000000000000002000080000002000100000000000004000004000000001000000000000000000000000080004004820000000000000100000004008030000000400000001000000100000420000002000001004003000000a0000000000000000080000204000000000000400000020100120000000200000400000000100080000000000000000000000800000000000200200000000000000000040200000000040021000000000000040000010000000000000000004008000400000000000200000000000020000000000000080900000000018020000000000000000000400000004200000000000010200000000000004000000000000000000000001000000002000004000800000000000000000000000000080000000000000000000101000000000000000000200000000001000000000000000000000000080000000000800600000010000040000000000000040040000000000000008000000000000100001001000000000000000000001000000000000000000010000000004000000008000801000000000000000108000000000002c00000000000000400000000000000000000010000000400000000000400002000000000000000044000002000020000000020000000000100000400001000000040000000100001000004800000804000000000020c000000000000000004000008000000001020000000000000080400000000010800000000000000000000010000800000000000202000000000000402040000000000800000000040024000000000000010000000000000000000000040001000008020400000000000030000000400000000000000000000000000000000000200000000000000001800000000000000000000000000000200000000000000000000000000200000000200001000000000000000008400000021000000000100000000000000000804400000200000000000000600000000000000000400000000010000000000000800400000800000000000400008000000000001400200000000000001010004002000480000000008000000000000000400000020000000004800000000000040010800000100100000008000020000800100000008000000000000000000002080000200000000100100000000080000000000000200000000080040000000000000000084000008000000210000000000040000000000000010000000000000200080000000020000040000000000002000000000000004000004000000000000000000000100000010000000000020000000004000000000000000800000000080000040000001002000004000000900020000000000000000000000004000000000000000000020000000000000200000000000008060000421000000080880000000030000000000000040000004000008000000000002090000000810000400000000280000000100002000400000020008000008000001000001000000000000000800000000000104001000001000000044000000000408000000010000000000080200020000010000000000000010004000000000200004000000000000100000000000000400000410000280008000000000000040000012000001100000000000000000000000020000000000800000400000000000100000000000000000024000440000000000000000000020000000040001000100400000080102000000000000008200000000001000500000000000000000008040000000000000100000000000020000000000000800000000008000000000000000000000060000000202000000000000000000000000000000000000000000000000400000000000000000000000008000000000400000000000000000800200080020820002800000000000300000000000000000000000000000000000000000008000000000000020000000000020000004020000020000100000010000000000000080000000000000000010040020000000002000000000000220002000000002010000000c0000000000000400000000000000000000000000000000000050000004800000000000001000000000004000000000000000000000800028000000000020040000000000800000000010000000000000000400000000000001008084120000200000000000000002000000000800004000000000000800408004081200000000080002000000002000008000020000001080000000000004000001000020020008000000000010000000000000800000080000002400000000000401800000000000000000000288100000000010000000000000000000000042000100000003100000000000002000000044a0002000020000000000000100000002080010200100000200002001002040000000000000000000000200000000000000000000000000000000000020000006000000000000000000800000440004000000001000000000000000000000004408000000000000040000000900000000000000000000000000400410040000000100000002000000060001000000004000204100200000000000000000000000200c0000000000200000000000800000000000000400040000000000800000000000000000100000000008000000001000001000000000000000000000020000000081000000000000200000000000040000000000404000000002000100000800004000880002000000000000490000400000100000000000000080000000002000000000000000000040041020000000100000000004820c0000400000400000100000c400000004000000002001800c00000000200000000110000800200804000100000000010008040000003000000000008000000000000048002000000008000000040000000000000000040002800008000000000100000000010002000100000000000000010480002000004000004000400010000c00000002000800000000800000400000400000000002c08000004000102200000000800000000000010000000002408000021000000000000004028014008000c000000000000000000040000000000080000000000100000810800000000000000000000020020040000000000080000000000012200000000400000000000002100000000000000004400000000000000000000000000000000000000000000000400100000000000000000000000000001800000001080000000000000000000000040000000000000000000000000080080000000200000800000000000000000000008010000004000000000000220500000200001102200000400000010000000000000008000000000000000090000040100000000080000800000000000000000000000002000080000000000000000000000040000000100000000000000400001000100000000004000080080000800010000000000080000000100000002480000000000000000002000a200200000090040440402000080001000000000000a00001000090000000000000040020000000008000080000110014010040000000200000001004002000000000010000000051002080010000008000200000000480040000000000000008000000000001000000000000004010000100200000000001000800000000002100000410048000000000008000000000000020000000400004004000900400000000000000000000000000000020000000004000000088000000020000004008000000000000081000002000000000000204000002000000000000000000008001000100000000000010000800400000000000000020800000040000000000002000000120000200000000000142000001000000000000000000000020000040000000000000000000040000000000020000000004200000010000000000000040000000000108000080010002a0010800400000080000000000000000000001002000000010000000040000000000000300000000000020000000000000000000000000000000000000000000000000000008000000c0000020010000101100010000001020000000000000000010000000002000120008000000200040020840000000004000004000000000000401000010010000004000040040000800408010000000100000010000000000000000000002040000000010400000046000001000000200001000400000000000100000000100000000020000000000000000020000001010000000000000008000000000200000200000004000000004000000000000000100020080040000000001000000100002000000000020008000040000001000000020008000000010080000080002010000002200000000000002000400000000020010004000000000000000800200000000000000000000000002000000040120000000000002000800000000000000004000004800000c048000002400000000000001000000200000000002000000600000000000000080000000000800002010000000000020000008000000000040004000020000000000000000000000006002000000090020100000000000200000000000008000000200008000002000004000000000000001000880000000000000000010010000000021400000000004004000000000000800000000000000000000010000000000000000000000080002000000004000000020000000008000000000000000000000400200080000200000001000020000000000004008200000000000000000000000000000001000020000000001050000400000041000000008000006000000000000000000000000000800000000400002300000000000401002000000000000000200000002000004020000000000000000010000002000300000000000000000480000000010200009400000040000000000008200000000000000000008000081000000002000000000021001004000000000020008000000000000000c000210840004020000000000014000000000001000000000000040002000000000000208000000000001000004000008010000000000020080000000000080000000003010000000004000000040000000900000200200000000000128100002402000000000201000000000000000000004000000100000000800000000000020001000000000000000100040020001000000000040000080040000000000000000400000000000000000000000000000400000440000001000000000000000000080000100000000000400880000000000000000002000000000004800000000440000400000000000080000000000000080000000080040000000000000800400020000000000002000000000000020000100000000000001000000000000004000010000040000000000000000000300200000000000000000048000000100000000000000000000400000000100000012000008c00020050040880000000000200020000000100040000000000000000000010800000000000840002000000008000000008000010000010000000240000000000000000000400000000000002108000000040000004040010000000600018000000000000000004001000000020000004000000000400800000100000000000400008000000000000000000000000000000001000000000000000010020000000000008040100000000000000000000000000002000001000800001000000000000000000000040000008000200400001040000000000014810000110800802800000102040400000400400000000120000000000000008100201000004008410000000404000000000000000001000000000400000004000000000800000020000000200000000000000000000000000004000000000000080000000000000000020040000000200000800080400000000000002020000000004010000080000008000000000400000800000001000000008800200000000000224000000000000000200002000000000000400040000000008000000205000000400020000000000000000200002800010000000000000000000000000000000000004010000000000000080080000000000008002000000000108000000090000000000000200000000000000000001110000000400000000000000010020000000010000000000400400000000000000000020000004000008000000000000020401004801000000100000000000002020002000000a1240002804000000080100402000000000100000020000000010001000000000108000000400000000000000022020019001000800000000002000000a00000080001000000000004000000000000000000000000240000010800000000800800800000000000000002000000000000040120000000000000080000208402010000800001000004000008a00000080000200010000200400880000040084000802000000000000000000000100000000000000600000020000000800400000000120001004000100800600088000000000000000000000020000600000000210000080000001100000200000000000002000000000800400000000000000260800000000001180000400001021000000000088000000400010000150000000000000440000000000088000000000010800400000000000010000000000000000800000000000000000000000000000000004000000000000000002000000400000000000000000000480000000000000000001400880000020090400000000010010000002000000080000020000000200000000000000c0000000000010800000000000002000006000000400000000840000010400080000440040080040000400000000000000000000010100030000000000020000000000000000600000600110000800000010000508020000000000120000000000004004020200008000000000000000200000000000000c0000000000000000000010000000800000100000000000000000000040000040000000100000000000020000000000000000000008000000020000020400c000000040000000000000008000000000000000020080000000b00000b088000200540000000000800000000000020000000000000000000200000000000002001800000008000000001000000008000000000000000002000000000000000001000000000000020000000001000000000000000000000000000800000000000001000000008000002000000000000000000410020000010200080000000010000000001002000804000000000000001000000000000000000000000000000004000000000002000001000000008000000008000110000000000000000002000000800000000000000004000000000000000000140000000000000000000000000040000000000000100100280000000004000020000000400200000000000000020040042000000008000000000000000080000000000008204000000000480000080000000000040000000000800001000000010000000000010000000000000000000000000000000000000c8008000000000200000800400040100002200000000000404040000020200002008000100000101000008000220000001800400000000000000008030000000004000020000004000000000000000000004200008000000000048000000000000000000000000000000000004200018004000000000000010000802000010000802100000020802802000810000000000000010000000000000000000000000010000001000000000000004000400000202808000000000008080000040020000000010000011001400000001000000408020000480004000000000200000000200000000000c000001000000000008000010000000000000a08000001001000000000004000000000000c0400000400000001000000000000280800000000200000000000000000000204000000000000080000002000000000000000000000200800000040000000002000008000200004400040000000000100000000000008000000000000009000000000000000000080000000002040000000800000000200800408008400050000000000000004010000000000000000100000500000000400000400000480040080000010000080020000084000440080000000010000010108000002602000000000000020080040000000000000100000000000020001001000000000000004000010402004800000000000000000002000000000004000000000000400100000000000010080000000002000000003008000150c000000000000000000000000000000000000100800000200000000400020000000000000200000000000000000080000020008500000000000280c000010000800a0000000000040000002000200000400000000000000400180e0000000000000000000004000000002000000000204408000000000000004000000000000000002028000000000008000000000101000002080084200000000000000080000001000000000010000000000000000000000000000000000080000000000002200040000004000040000001000000000000000000800000000000001000000000000004000000000040800000000000000000000000000004000000010040000001000000000000000000000000000000080000000000000000000080400002100024030000000000842000000000000000010000812000000000020000000000000000020000060010000004000020000000002000000000820000000184000004400000000000000000000000200001020000000000000002000000404000000001000800040000800000000002000000000010200000000000000040002000000020000000000000080000040000810010000008000010000000000801000000000000000000100000100000000000104000020000100010000000000002000000000080400001000080208000000000040000441044000800000000010000004002000000002000200000000008000000000000200000200000080000800000000400000008000000000000800c00000000000000001000040000000000200000000080020020004000000100000000100000004000080000000000220100010800000000000000000000000800000000800000000001000000000000000000000000002000000000400001000000803108000000800208004400000400200000000c0000000000400200000400080000001080881008000024000000020100080000000008011000000000000000000000000000000020080000000010000000080100000001000000000000800200000000010000000000000060000880040008000000000000000020004000001000000000001080010000000000000050001104008008000008020000000000000040000000100000000020000000000000000000000040000000000000010000010400000000080000008000020001000040000002080000000000000000000080001000000000000000010000180000800800040000000000000000000000800000000081002000000000000400100800000000008284000000040040000000000000080000020008800000080040804000000000000000000000000000000a00001000000000104000000000002000040102000000000000000000000000000000000400004000008020000000000000000000000000000100000000100000000000000400050010010020820060000000000008800000004080024100000000000000000000200004000000000000011004000800000002000000000000000000000001000000000880000000040001400000000000001000001800240200004002000000000000000000000000000048000004000000000000100010000000000000001080000000000020400000000000000100001100800000080040000000220000000008000000000004002640000020010002002002008000000040000008000000100200004000110000000008002402000100020881480001004010010000000000000081040480000000000024000008000a1040000004400200000200001040000060004040000110080000100000090010000000000000000000800000000000402000000000000400000040000000400200100028000000020000000000240000000000000000000140000000000000000800000080008000010000080020000000000000020000000000300080000800000214000004200000010000004000002000000000000000009000000000040009002401020000000008000100000003000100000000000000000004000000000000200000000000000120011040000000000000000000000000000040000000000000000200010000200000000050000010000008c0002000010000000001000010000000000000040000000000008000000000010000000010000200208000001000000041000c000040000000000002030000000000000000880000100000010000004000000000000420400000000004000010011000008000800000000000000000c200000020000002000000000004000000000000000c00000004000000000410000001000040000008200000200000000000000000000100000040000000000000100500000408000000000000100000000800100004000000000020040000000000000000008000000000001000800000080000030000011000000000000040000000000008000000000400800000008001000000400800200000200000000000000000000000000000000008000080000100000050000202000040000008200000000000082000002020000040004000000000000000000000000010000400000010000082000284000000000000040000000000004000000000200002000000800880000000000100000100100000080000000010000000000010000000000000000000000020000000000000080000000002000044008401000000400020008000000004000000000000000800000001000c000000010000000080000000000004000000a0000000000000000400000400000000000000000000000008004200008000000000000000800000000000080400200000000000008000000000001000000180000001000200400000000008004000000008000200000820000000000000080000000000000000000000000000080100110000010108000400000440000080000208000008010000001402081010000000000204a0000000004000000002000100000200004000000042000000008c0000040800000000000000000020000400000200000000000010800000000800104002100000800800000840000001000000100002000000020000020000000000000000000008000800002400000091001080000010000010000000040000040000000010018020000200002000400000000028800080060000000100000000008800000000100000200000000400000008000080000000400100000000000000000008000080000020800040000000000400800000000000001000200000009000000081000000000004000000000000000000000000000000000000000000000000000000000800000000000000000000000000000020000000000000000000010000008000002000000000600002000400000000004000010000008000000400000000000000000800000000008000001800000000000000000000200000000000841800000000000110020000100001001000000010400001240000000000400020000020000000001840000000000000000000020000000000800000400400008000000000000000050020000001080000000000000800010200000002000000000000800000200102000080008080000000020191400000000000020020100000048100000102009900400000000000080200000000000000808001000400100000000804020000000000000200000804000000000904200020010000014000040000002000000000020040000000000000000400000008020003000080040000008000008000001002000000000000000000020000001008000008000000002001009000000000000000000040000000040000000000000800001200000000400000001004000448000000002000000082080000000000100000010000400400040000100080200800000000000000000000000000000000008000000008000000000002800040000000004800000000800000000004200000000000010000000000002000000000000010000000200000000000000001000800000001000000000000000000000000000000008000001140000188040000020200002200000080000000000000000000000810000000000000000080000020000500400000000400000002009000008000000000000024020000080004000000002000400280000000000000000000804010002000200040000008000020100201180004020000800d0400100010008000000000000000000000000000000000006000000060000000000000110100020000020000800000804000000001000000000002004000000000020800000000000008000002400000000800000000100000000001000008000000000001a000080800000008000040002400004400000000000800000000000008000100000000001002200080000008000000000000022000000020000000000000000000000000040000000000000101000800100020000840000040004000000002100210000000000000000000000040000400000800200000000000000208004000040080006040200008000800020004400000000000001200008000000a08000000100200204000000000000000000000000000000004000000004000012000800010402100000002000010400020000000000000000400040000080000100800000000000000000000000000000200000001000004080140008000500004102020000000064000000010000000020000000000000100000002000040003000000010020010000500000000001000000000000002000000000004010000000000000200000200000020220000000080000000000000200000000000000000000000100800000040000400103000000080400001800000040200000000000000080004000100004000000000000400000006010000010000001200800000000000000010000000000000000000010000000000100402000440000000000011000000000000200000000000000004201000000000000008021000220000000100000000000000000000000000000000000000040008000000000520000000000004000000000000000000800004000080040000000200000050000100000084040000000010000001040000000204000000000000000000000080000002c00000008010000040000000000000040040000010800000000000401002000004000004021020012000800080012000000018000040000002001080000008002004040000000000806000420000000000402820008001000000000000080000000000000008000000000000000200000400010840800088041002100100000000400000000008000000000000800000000000000800800040000020000000000000010000022000000000004000000080000002000000000000002008400800000000400000002000000001000000000000000208000109000000000800004400000400000820000000000000040000000000000200800000000010200000000000000801000000000104000800000108000000000011000000000000000100000000000080400000000000000000000000002020000000100000010800000000040000004000004000040000000080000002000040001000001100400000000080800009001000000000404600000000800a100000000040000000000000000000000010400002800008000880009000000800001006000000000080800000000200000000002208802000000000180000000000500000100808000800008000080801000021000000000010010000000020000000000000008000000002000000000200000000040004400000100082008000000000020000004000000200000000084000002800000000010008000000040001000008000002400000000000004002000022010100000022080000000800000000000000000010000000002000000001000000000804000000020000000000000000008000008001000000000000104400008000c0080000800100000400004610000000000010000000002010000000000030000081000180000000000000000001800800000000008004000000000020040000040004080120000100040022081024000000000100000000000020000000100000000000080000000000000200000000020844000000000000000000000000000000010000001000000000000010002000004000000008000000000001000000000200000000000000000001000400040000000002200200080200000000040000100000000000000000000000000000000008000400008000040000000000000000000000000800000210000010400000000004000000400000010000000000002180000000000000000080000040000000000400100000180120000000000000000000000008000020000000400004000000000000100420000000000000000000004000400000000010000000000086000000800000000000000000000000000802000000000200000000042008200000000118000110040021400000000102000000000000020004000000080000008020800000000020008000000044000000000000000000201000000000000004000000100000800000000000000000008000800000000000000000002004002000010400000000000909000000000000000000000003000100400000000000000050001200000000000000000000000000002000000012010000004000000180800000000000000100000400080000002000000002002000000006080000000004000000000200000000000400000000000008201011000000004000008010088000028000000000000000000200000000000000042000000000000000000000000000000080000000000020880000000600000000000040100080002000000000020020001000100000000000002080000000080000000000000004000000000000028000410000000000000000000000008000000000002000000000000008000000020201000000000000200000001000000000000000000000000040000000100000000008000000040000000010000000008000000040002080800010000000000000000000000040020012000000020000000000002600000080000000000000000000004000000000040000000000000010000000000000400000000000000000000000000100000002100020000000000000020401000000000000000000000080000000201100000004100004200000040000940000000020001000000400000000000000000000000000000000000000000000000802000040000002100000010000000000000000020000000100000008000000000000000080000400000000000010020220000000000000004000000000000010800002000002000004000040818001000008010040102000000008800000040000040100000010080000000000000000000000000080008000000000000008000000000000008004000000000000000000104080800000000000000000000000000000000000040000000000000000000000010000020000000048000000000001420080000100800080000000000000000020500004200000100000000000000010001000000001800000020200000000000000000000002000008000000000000006000000020000048020900000000100200004001000000020000000800000000000000000000020021000000000000a02000000080000000200000200001000000000010000004004000040000008080008800000000001000000000000000100000400000003000000004130000000a001200000002000000003000010000000000008000000800000020001010000006000004002000000200800000000000000000000000000000000000000018000001000000000060004000000000000c0000000000300000000002000000000000002800160000080000200000000180000000000000008200000000400000000000000000000000010000102080000000000000000001008000008000010000004004000400000000002010000000008220201000000000001000000240000240200000000000020c000400000011000000000000400000000000020801000000000010020000200000020200000900080600000100000000800000004000100000000040000000090000000000800001000000200200000003020080000000028008028409501080000201020010000000004000000000002000000000000000020080000002000000200020000000440000200000000000000000040000000000000000000000000000000000000200000002000000001410008000000000000100040002044002000000400200000040004000000000000000000000000000000000020000000200000400000000c00000000000100000200000000000000000000000000000080000000000000004100000000000200000000200000000000002000080000000000900000000000000000040040000001004000010002000000000000000000004000008001000000000000000000110000000000000000000000000000000000000000000000022000000000008028000000000000000002020000080000008010000000000000000000100000000000000480002000001000000200200010000900000000000000000000100000000004080000840050000080002000004000040402000000000000000080000004001020000000000000080000000000010000000200000000000000000080000000008008001000000000004082002001000018000000000000000000010000002000000000000140000000000000030000000000000000000000000000000800000000000000c0000000000000024000000000003000000040001001000000000012002010000010000000008000000000000000008020000000000000000000002520800000001004000000100010004000000000000000000004000000000800000800000000000000000000000000002000000020000000000000000000200000000000000000000000800004804800000020000000400000000000088000040800020000000900002400001000000008000010003001002000000000400000450000480800010000001a00000000800240800000000000002000000000000480000008000008000000000000280000008010000000001800000100000000000000c400000104030000000000008041000000000000000000200000004000000410080000102000000202010800100040001002000000000000c48000000000000000001000000000000004000000010000000040000000020000000000000000000000040000002400000000000801040000000000000400000000002084000000000009000100000000004000020800000800000000000000200400000000080000080000001104008220000000000140500000000800010000000000000000000001800400000000000002000100000000000c100410000000400000000000200000000000000000000a0011000000800600000000000042000000000000404220200000060000081000002000008000000002000000000000000000000000100000000100100040000000000000000000000000000800000100020000080000000000000000000000000000400000000000000000000000000000200000000000000000000000000000000000000000000004080000000000000000080008010400000000000001001400000000000008000000800000000100004010000000000000000000800000400000200002080001400000000000010000000001000000880000002000000000088000000000000000000002000000000000020042000000000010100100000040020000702200000000000000000000000002000000010000000000000000082202000000000000800100000000100000000000003080000000400000040000040000000004020400000000000000000000000200000210008820100000808000000010100008000000040010000000008000424004000000000000010080000002002000008000000000000000000000000000000000000000002000000000000208000002000000000000000000000000000000200100000000010000000000000000000000000000820001000000000000000800000000800000000000000000000010080000002000000000000000010000000000000000100000000000000000000000000000010001020080000090004000400000020000000100400000000000001120100008000000001000002000008000100002000000000000201000000000000200000000000000000000021000001000801000080000000000000000000000020040000001000010000402000108000000000008000000400002200002400000000000040000000048000000000200000000000010000400000000010800000000000000000000000400000000001000000004000000002000800200000000000000000001000480100000000008000000000000000400000000000000000000000800000000000000400000010100000000000400000001800000000008000000000000000000804000000000080000000000000000080000000000000040080000000080020000000000000000008000000008000000100001000001000000000000200020000000000010000000000000600000000000000000900000880000004002000004000000020c00000000000010000000000000000000000000001000000000000004000000200000820000040000000010000000000024008000800002000100000000202000000004000000003000000000100000000240000002440000000000000000000000000000000002000080000000000000600020000000040000080000000000010000000400000000880000000000000084000000000000002000000000008202000000000004008100000000000000000000000000000000400000010800000040041008000220020000000000010111004000008000020000000000000000002021400000000000100000000000000000000000000080010000000000000000201000000000000400800802000020000010000000002001808000000400108000000000000000000008000000400001020000000000001000000000000008000000000000000000000000000100002010000001800001008000002000000001200400000000000400000000000001201900000080000000000000480020002000010000200000000004002900000004000100400000000000280000000000020000000010000000000000300800000020000000000000000040000040000000010001046000000001000000000002000000000000000000000002240000000000000000000000100000200000002008022020800100000000000001401000200000000000000000000004020000000000000000010040004000000000400000000000000040002000000008000008000000000005000800000000001800000020000200400000000000000000000008000000000000000080040040000000000000000000000000000000800000000000008020000000068002800000000080000000500210000000000000000004000000800000050000000000002010200080808000080080600000008020040010010040000002000000000000000000080000000010800000000000000000000000201000001900000004080000000000c000011000000008200000000000000010000000000004000800010000000000000000000000084000800000000000006000000000000000010000040000000000000040000a0000164001000000020000000000000200000000000000000008420000000200000000080002090040000000010400800001000000820210000000020200040000000000048900000014000000000020000200a000000800001000000000000200000100000000000008800000000000002000000004004000010000000002000000000000000000048800000000000000000000000820000001000000000000010000000000000000000000200400020001011002201010000100000000000000000000001080000000008000000002000400002000000000000000000000020400040000000000002100001000020020000004080000000000800000000000000200000000405000000000000000000000000000020000000000000000000000004002c0000000010408800000000010100000200010000002080010000080100000020000000000000002000000800000801000000040000000000000100000020000020000000000000000000000000080000000000014000000000020000000000000000020040010000000000000000001000004020000000020000001000100000000008000020900008026004400002004800020000048000000000001001000c01000000000000000000080000000000000000000020000000820000002080010000000000400002000002000000000010000000020400000000000000004000000020000400000000000000000200000000200000000000000800000a1280010000000000000000000000400000010000000000000000000000010000014080004404000010000010000100800000000000080000000040000000000000000000000020100000000000010000000400000080020004000000100000000000408880000000000048620000000000060000000200004400000000000000000000000010002080200010000000000088000000000000000000001000800000000000000000000001000000100000000000000000100080000000000000008000000000000000000000000000080010000002000a000800000000002010000000100000000042000000000080000000020000200000000400040000210000002002002080000900000000000000000000000000000000000000000640800002000000040004000000000020000000000000000000000000200000000000000800000014000120000000000040000000000a0080000000000800000010000020200000008104044820800000000100402000000000001000000000010000000000000020000000080000000000000000000000044000001000000000000000000000000100101004000400000000000000100040000002800000004000c012000000000000000000000000000000020000000000001020000000000000000000000000000000008000100000000000000000800000000200002c0004000000a6801008000000000800000000100000200000020000000280440000800001001000008000440000000000080002000000000200100000000001000010080000000000080001000000000800000000000000000030040000000040080000402000100100000000020000000000000000010000040000002008000000000002080101000110080202802000000040080000000000100000000400000800000000000000000001400000000000204000000000400802000800000800040000010000200000041004400000000000000020000080000000000000000000000000000000000040040002000020000100100001000000000004800000000000020000000000000000000000000000200000000000000008000000000000000180080100000020020000000000000001000400000000800061000000000400000000000000000088200000040800000400000102000000008000400000000401000008000000800000000400080000800000800000000000000000000800100100000002000000000200408000020000000000008000000040440000002000000000400000000000040100180184024010010023000000000000000020000120000000000000000007100200a0000008008001000000000000000004000000050000004000108004010000020400000041020080000008000080000000001800200000000000000000000004000204000020001000400130000008c00041000000002000001002000400004208000004000000000000000010008100000000000000000040000000202000002000400000000008000010000001000004000800000000000240100110000100000000000000000000000000000000000044000000000000000000810000000000000000000000000000024002028100000000042080000000000030000000001000000800800040100000080020000001002000200000004200000220000800400000000000001000010000080200000000200a00100000040000000600000000000080000000000040400000400800000000000048001090000020000000004008000000000000000000000000000000020000000001000880000248014010000000002010000002000002000000a0000000204040800000100480300000000000020000000000000000000000000000000010000000000000080000000000000000000000010000000000004041008000010000000020000000000004000010008000000000000000001000008048000102004000028000000800004040010880000000028400000004000000000000000000000000008000008000000000028000000000000000000000100000000800000000000000000200000010020800004008040000000000008000000082008200000002000800000200089000000000081000000010080000000000000400000002000000000404000800000000800000000080062000000010002000000020020000000c000000c000000008400000000000800000040810008000080000400000012000010060000100000000008012020000000000040000000402000000000000004002004000010004081020000000112004000000202080800400020800000000000100020054800000000001000000000100000000000000000010000000000000000000000000300000200004000000000400000000100000040000004100000040000000000000000000400200020000000000000808400000000000000000000008000000000000000010004000000880c4000126000000900000000000020000000000000008000000001024002000100000000000000080000000200001000800000000000048002080008000000018800020000001000000020800000008020002004000000100400000008000000000000020000000000004000000000000000044086084200008010001000000004080000001000180000400800000400000208220008000000000220000040022000000000200000001000042000000000000000000008000001200010040000008000040000034000028000000000000000004000000000001030080000002012080200000000110200008000000000000000000000800000000001002800000000004600000000000810000000000000080000001040000000000001800020000400010000041000090000004000000000000000104002000010804000000a0060200000800800002000000002000000000450401000002000000000000000004000001000400000004000000000000400000200000000000004000000000000020000000000000010800000200200000020040800004000000100800008000820000080000200300000001041022008000000808000008104000000000000000002000000800000040020100000001000000000082200000004110208020000000041000008000080010000800000200000002000240000000400000000000600000000000000008000000000000010000001000003080080000000040000001000000500000000000000200000090004000000001200000000000080000104000000000000000140000008000000c4000006000008000004400020100000010000000220012000040000000000000100800000000000004000200000002000000000001000000000000000000000000000000000800410000001000000100000004000000000000880100000008000000000000002000000000000000a00000010000400080008000000800000200100002000010040000000000000000000200000000000000000004400000000000000020000000000000080000000000050002008000000200000100000000800280000000100001000000400040000000200028080000020010000000000401004000040000000300000000000000800002000000100000000000000000000000000000000003020000000000000000400000010000000000800200088400000020080004000000000000000000000000000000000400000410000001000000000000200000208000000000000080000804800000200000000000040000000000000001800020010000008000000000000100000080000420000020000000080000008000000100010020000000000000000000000000000000004000000040020000000000000000000100410000080081000000000404000000000204002000000000001000000400200000000280000010000000000000000000000000008000001000000102000000001000c20000000000080040020000401000000000000000200000000000000000000000000000000000000000000000002400000000000000000000000800080000000c4000000000000000000000000000000088000000000000000000000000100000000441000000340000000000200000000000000000000000000048004000000004800000240000800004000000008200001000000040004001004000000010000008000002007020004000004000000100000080008000010000000000000000000000800000000040012000010100000c00000004000080000800000000000400000000000000000100000000000000000100100040000001800000000000000000000000000800040000200088000000000080000480080000001800000000040000000000100000404000000000040012300000000002000000000000000000000000002000010000000000000100410000000002000008000000000010000000080000000000020000000000000000000000000008000000008002000000000044000000000000000000000000000000200000000800000000000000800020000000004000000000000080090004000000000004000200080000010000008000000000000000000008200000000000000000000000000080204010100000000000000000000000000000000000020002000004000000000000080000000000000008000000000000000000002100000000000000000000000001000200002000000100000000002000001009000000000000000000000800000000040002004100000000400080010000000010000000080000000000000000000000010000000000000008004000002040060040400200000000000000000000000000001800000000000000000040030008008000000000000000000000020000000000000000000081021000000400000080040000000010004000000000000000001000000000800000080000002000000000000402000000000000000001000000240200000002000000000000000000000000400000010006000000010000080100000000000020000000000800400000008000200000000000000000000000000000010000080404000000000000000000100000000000800000000080040000004004000200000000000002000200140000000000000000000000800100010000002100000040000000008400000000000000108000000000000000400000800000030000c0004000048000000402009000080080000020000400000204000000000000000000000000400000000008000080080000000000000008204002001000800000000800020000000800040002000000000100000000000024000000080004000000000000000000002004000000000020000000000000000012000000001000000000010010000200003000000000000100100001000004000044000002000000800e00000000086000000000400800000000800000004100001000040204200004200000080a00800000000900000400000000000003000000000004208000000000000000000000000000000000000000000000000000100040800000020000000000080000c00000000000000000000008000004000802000000000000000000000025000000000020000200402000000000000000000000000000800000000500000100000000000000000000000000001000800000000400008008000001000000010400a001000000000000400010010000000000000000210c0001000000040000000000000000000000802000000020000000000000080000004000400000000001000000000000000000000020000000000200000000000000000000000000000040000000000001010040080000000400000400002000004000000000800000000000001000020000800800002482000000000010010480800402000008000400000000000002000100000000404010200020000000000000010020000000000000000000000000000040000000000000000000000000000000000000000000408000000000004000000000000000000040080000000208000440004001020000000000800000040000002003000840100000000800040000000000000002008100000000000000000040020000000000000280000008000410100000000002002040000000010000000000000000000020000000000000004001040000800000000020008008000300000000010000000000000000000020000108000000002000080000400000000000000000080004000000000000000000000000000c40000002060000000000280400400000080001000002000018000000410000000000018000000041000000000040000008000000004000040020000010080008048002000000020000000000404000000000004000000000000000004020080408000010000000020002800000000002000000000000000002000000000010000020000000000040000200100000000000000000004002000080000000180008000000020020000000000000800010000400000400040004008000004000000810000010020002040602000018008004000000004000000010000400020030080800201000000020010004000000008000c80000000000400000000000020000000000000008000800008000000030a0021004008000000000000000000000000000000000000000000400800000000000002840080002200200000041000010400008000000000400080000000009400000200040200002000000000000000000008040800000000000000300000040400040801000000000100004000002800000810040000000000000000000000000010000000000008000000004000000000000000800801100010000000000000000000000020080002000000000000000002000020000000002000000040000000000000000000200000000000200800000000000000000000008000000200000000808040010000000000020000004001008080104004020200000000000000008000000002000000080080060000c10000000048000000000000000000000000800010000000000010000400000000040001040000048000200000004000008000000800041020001000000004130000000000000200000000000010008002000000100000000010000000000000100000000002008000000004080400000200010110000020003080000000000000000001000800000000200100000000000000000000000030080000480002000000000000000000020000000101000000000600010001000000000000000000000400400000000000008000002000000002000004000000210000101200004011180000000200000001400000020000004000000000000800000000000010000820800004042200018080000000800840000004100002000100020000000c00001004000208000b000000000000001000004000020a0000000000000208000000000040080000000400000200000010000040000000200000000000000000000000000004010020001200000000000000000000000000000008000000300000000400000000000000008000000000000100000000040000010000000220010040000000001000010400000000000000000020800004000000280000000000010000000000000000000000200000001000006000410020010008000000000001000000140020000c100000000000060000000000000008000001000000400000208002040000400800000000000309400a0000000010400000000000000040040008000000100000000400080000000000000200001840000040000200000000000000002000000000000080800300028000000080000000000118000a000000000020110000000400801800100000000006000000400000c00000000804002082000000000000a100c00004000400022000000010000400000002008008000000000000000120000000004100000000020000000000000000000000000001000000000000100000100000000012000084000000000000200000000000000000000000000000000001000000808000000000000200000008084401002001140000000000000400000000000004002002040200000000008000000000010000000030001000000000008000000000000000000044000000000000010000000020042040000000004800000000040020000100000000010002009080804000000000000000100100000000000410000020020400040000000800000002000000100000000000000004000000000000000000010008000000000000000000000000000000002000000201000008800100000001000004040210000200000006000000000000000000100000000000000000000000000000004000000140000000008000000000100000400000200000000000000000000000000401000000500040000000000000020000020040000000004900200000000000020000000208002100000000008200000200000000000500000000200400400000400000081000000040008000000000000080000001000000090000000000004000800000020040402200002080200400000010004240000800000100104400200000020000000004000100000840000020500000000000091000004000000000000000000000000000c200000000004030802000004802100040004000000000000000001010000000000000010000020000000040000002000008030002008000000000001080020000000010000403400000001000001000001000000200000804100810000000800001000000008000010000802000000000100000008400000400000000000080000000000100000000200000000040008000800000000000000000080000000004000000004041000000000000002000000000000000001000408000000000000008000041080000000000008040000003801000800040000000000000000010000000000000000000040800000004000004008000010000000100000000004000010060001000000000000000800000000800000000020000000000000000000000000020080000000000020000000000000000000000000000000000000000000000000080000010040800000010000040002000000004000000000020001000004000000004010400000400000000400041120000400200000000000000210100000000000000280048020800001800000000110180400000010400000000004080000000004050000401000010040000000402008000000008400000000000000002000000000000000000000000000000080000000800000002000000000002020900000000001000002000800000008000801000004800004420000000400000008001002200200880200008000100000000000002018020401000008040000000001008000000000000080000000000001280000000000040000410000000002000000500400000000000000000000000400000400020000400000000000000000000000000000200200000000080000400000001200000400000008810040220000100000002000004000000000200000000000000020008800010000200000000000000040000000000000000400000020000000000200000020000001040000000000000000000000000000000000000000000020200000000000000200400000010040000000000000004000010400000100000000000000400008000000080000040000808000010002080000080000001004000080004000000000000010000020410002004000000000040000024010000000000000000000000000000208000000000010824080000000104000100008000020000040004000100008100000000003020100000000088020000042011000020000008000080480000100000010000000800008040001200000010010000020000000040000000000008000000040804000808000000014000020000002010000200400000008020000000000004000000100002000000000000008000000000001004040000042000010010000000002000000000000000000000000000100004000000000000000000000008000008000000000000000000000000401000000022000000000000000000001000000000000000000000800000000000000000100000002000000410000000000080008000000000000000000000000000000010800000000008000001800000000080020000400000020001000000000000000000000040000000008000000008000000400000000800000200000000002000000000000000200800001000000180020000000800008020000000000000000000000000002000000000080000000020000200000080110240010400000000000020006000000010000000008000000001002020200000900000000000000001000000000000000000000000000040000000045000000190004000000000004004000000000000000002800800000000000000000008800000000000000000800000000000000080500000000000001000000000000200000100000000020000000000000000000000000000000000080100000440000004000000000000204400000000010100000000000004000000040000002001002000001200010040040004014100200000000000000000040010000000000000000000000000000000080000000000800000000000000000000000020000000008800000000000000000000000220000000000000000000002200000000088081000080000000000000004000000000000001044200400208000001d010000000000004000000000000000000000060088004000012000000080400000000008000000000000000000000004100000000001000000100080004000000000804800000000024000000010080000000200008000000200001100000040080100000010800c010000000420002000000080000000000100300000000000020000000000080080000010000000120000000001080900000000002200480000000840080000000000000500000000100208010000000000000001000000000018400000040000000000002000000000000004000000000000000000010000000000000000000001000080000000004000004000002c400000000002002000000000100000000000020000000000808000008800002400000000000000000000004000000000001000100080000000000001200000000010040808001002a0010000000080800800000400300800000001040080020200000000000100000000080080000000200400001000002400000008000620000000012000200000040808000000200100000000000030000000012090001000080040004000400008000040002000000000000000020201000000000010004000000041280800000000800000001000000004100000000000000410000002000080080000000000000000000000000601000001000000000000004004000000000002000100000000000010000002010008001800000200000002000000000008000000000000000000000384000000400000040040001001000020000200000000000000880000100000108000000400000000000880000001000002000000000c004000000408010002000001002000000000001020000000000000000000010000420000080000000002004000000820201000000000000000000000000000004002800000200200804100080480000000000000410000004000000000000000000000000000000000200000000021000800000004008100008004000000000000000000000000000000000000010000000200000000024101000001000040020000000000000000000000400000000000000c000041000000000100000810002000000000000000000200008002008000002040242002000000000000004020000000000002000808000000000000000000001000000004000004000000000000800000190000000400000000000000004000000000040000100000000000200000100000080000080000008000000004002a000010040000000000000400000000000010000000000200000000000000000000000080000000000000000c0000a0001000000000308c0000000004000000000000001040002000000000000004000000000100200000000000200200802800000000000008800011000004000000000008000000000000100000000000001c0000064000008000008700000002000024000000080020008000000000000000000400000000000000000000c00800400000000000000000000000041000000000000000080000000000000000000004000000000000c01000080000200000000040000000000000100000400008030000000800080000000000000000081000080000000020100000002000002000000000000120000000010000000000000100000000010100000000000800000400000001000004000000000000000001000000100001000000000000002000008000002010000000000000048000000000000200401400000000000000010000002000120000010000000040000000000002000000010000400000004000000000004000000040020000c0300008008000000000001400000200808800000010800000008802120000c00001201080002000800010000000000000000000000000002009000001004000200000008000800000000000001000610000050000010000800004410000000400000000000100280004000001800002000100000000000080040000200010000000a00040100080400000900000120000030000000000000400000200000400000080000201000000202002a0000004002010001002000000000008000000020000000040000100000008008000400000000000080000004104000002010000000020008000000040000000000000100000000002001001200000018048044000081000000000088110000000000000000000000000000110000000000000000002000000000000080000000000004402008080010000000000010000009000000000000044000000001000801000000000000004000000000001800000000000080018000000000000000000000000000040410050002000000000800400000004004000000010000008020100000100000000000000000002000001001000000000000000000042081000000000000000020000000200000200600000000000404000004000000000000000000001000000100000000004400401000a0010008000000080000001000010040000000800200000080000000040001000800000100000040200020000010000000400000000000400000800004000000000400820000001000000080000000000010002001000800010000004800000000000010000000008002000001080000000000000100400000000000004008008000000000041000000000200004000000000001001020080400000000000000000000000000000000000000400100000080000001000000000801200100000000440080000000000000004000000000000000000000000000000000001000000002000000000200000000000002000000004010000010200020000100080000010000000800000040210000010200020008000000000000000000200000000000000000000000000000000000001000000000000000020000000404000000000020000200000081000000100080000000000001802000000004000001200000000000020004000002400000000000000400820042002001008008000008a00010080481000000240000220000008400000002100000000000000000000040880000100000101000800200020001000000000000400000000000000a00000020000000200000000008025010000000000000000000000000000008000000020000004250000000010008000000000000000000000000080000000000000002000000000000000002000000000400000400022000000010020000000c400000002000000000000000104000000000000000800000000b000000000001800000000200010000004000081000000000400000000000020000000040000040100000000000000400800000100280002000000000800400080000100008c0000000000008001000800020800001000000000c030400000000000000000000008008000000000100010080000008008000000000004000000000080000000000000010000000000000000000000000000000000000000800000000000000208000000000400030000000080004000100000000000000000000002000000020000000008000000000000000000800008004000000088000000081000000040004000000000000400000100000000000000000000000040000004008000000000000000000000000000004000020002000000100000000000000000002000000800000000000000000000000080000000000000800800000000010000080000001000000010000200000000000000000000140000000810400000800001000108008400000800080020002000101004000000020000400000080000000000000001020000000000004040000000000000000000000010010000200000000220000008000000000000000808018000000200000000000100000000000000400000000020480010200000000000000002000000000000000000000000000000000000000200000000000000000000000000000000000848000002000040000400002000000004008000000400100000000800000000000480000000000000000002080000000002080000080000000000008002441000000004000100000000200020000000000000000900000000002000000000000400000000000000044000000200000000004000001004020000000000800000000000001004000400010000000110000800040020500008000010000100000000000200240000040000004001002000802000002000000000000040000c00000200000000000200000000100000000000000020000000020002002000000080000108800090000000000000000000028408000000004000000002100000000000040000400200000002900000008000000000400000000080000000201040200000000001040001000800000000000200000000040080800000000040100800002100180008000000000000000000008600000080041120800000000000000000000000000002840000000000000000000000081000000400000200000000000040000002000080006000000100000000800900000000000001000000000400100100022000000000000000000000000200000000000080100020000410000008200000000400000401000010000000000000040000010000201100000048000a3000000800010100000000000800040000008000000000004000800000100000040800000020000008410000000008000000040002040000000000008004000000801000001000000400000000000000400000200000000000082400000200000009000010000401000000000000000000000000008800000000000000001000000000080208000000000000000000000000000400010030000000002000000000401800000000000800000102000000000020000000010000080000010001000000000c00802000201804000040000100040000000040004000000000100000800000020020002004000000800008041000000001100000000401000010002000000000000480000000000002084012400000014000000008400000001000000010000000400000000000580808260000000000000800004000000010000800200200000000000000c00000004001101000000000000200000000000000000008020c0000080000000000080200044000000000000000000001000004008000000040000c0080240050010020000802000001080080000000000000002010100400000000000000900000000000000000040000001000001100108000010220000020000000010004000000100000000000000080000000000000000000002000000080000000000000000800000000400000000000000200000000000000000000000802000001000000010001000201200000000000000400000000000000000120000000100000900000000000000040000000c000000040200000000000100000004004000000004000000000000008000000004100004000000000c000000010400800080200000000004000401000000000000000000004000000001000010000000001802020000000000000000020100800000000000000100000000000000000000000000000008000000001810080000400010008000000000000004000000000000000100000000080000000000000011000000000000020001000404000000080000000040000201001000100040000002060000000000000000000000000000000000000080000000000000000000000000100000404010008010000000000000000000000000000018000000000000000008000002202080000080024014000001000100000000000000000000400424004008200000800820000000000800000000000002800000000200600000000000800c0000004010010100c0000000002001000000000800000000000000004000000000000000000000000a0808000008000800001840000000000000000004000010000000800000000000000200000000008000100000000000000008000000000000000000000010100000000000000600000000000080000000010010000000000200000000000000000000080000000000000008020001000400000000000000000001000000200000040000000000000000001000000000000000000000400008000000000040000800000000000400000000000008000c00001002000000000000000000006080020000000000000008000000000000000000000d000000000000001400008008000001000000200000a000002000022000006044000000020000000000000100001000000800040000000040000002009000000000000000000400010000800000000000002000400000100400020000000000000000000001000000100080002000000068000000000000000008082000000800000008100000000001000000000000200000000400000801000000000000004000400000000804040200080000000000200000000811005800000000000100000050401050000800000000000000000300080401400010008000080001000000000200020000000000004000000000000a00000000000080000000000100000000000000000000400000000000000000000000000000000000100000004104000400040000000002000000004000000400000000000000008200000800000100100000000000000000100a0000200304100100000800000000000000000200001000004000000020000000000080000000000000200000000020040400000086000000000000008000000000001000000020002000000000000000002600140000000008000000000001800c000000000000000000c00000000000000040040400000040000001000000040000040008000600000000000001800040000400300000000000028002000040002000000800000000000200400000001800000000000004200002101002010000040000002000000020002000000000000000008000020000020000008000100400000000000000040020000000400020000000000000000000080000000000008010000000000000600800000000001000000000002000000000000204200000050004010001000000402000080000000000000000000000002000000020000844000020380010000000012000000000010000000089040000800080004000400004002820000000000040000008008020020092100004800000000000000020000200001100000005004000401800000000000000000208000000000005000000040000000002000200200000008001c04000041000100000000020080040002080000000000000000400002001000000000000000008000000000000000000000018048000002400000000000040000000084000000004403010000000000002000080000400200000000000000002000020204008000080000102000000400000000400800000000000000000000001000000404000000020000000000000000000000000000002000000000000000200000000000010800040000000100028800001000400000000000800000000000001000000000000000020000000004020000000000000800000200000000100000400000244000040000000310080000000000040000120000041000000c0000000000008020000000002000000000000240000002000000000040008020000000100084000000020004000000000000000000000000000000000020000000080000000004000001880000c0002000000002000000000030000000000080848000010400000000000000408000000000000220010001009000040080000000000100000000000020010000000c01000000000004800110040000012004002104002400000034000000002001000020000001000002000004000000500000000800000000200000000000010400000000800040000200000008000200000000304100000000000000400000000000081000800040000000000008000000000000000442000000000000200000000000004000000000400002200000000080000042048010000000004000002000000000100000800042001000000004000400800000000000080000000400000000000001000000000000000000000000000000004000c00000000000008060180000000000000000020000000000002200200110404000000000208000000000000000021000000000040800000000000000000000100000001000000004000000000100004020000000480050180000000100010800000000000000000000080800000008020200000220400061000400000000000800200000000800800200004010000000000010040004000002009020002008000002000020000000000000020000000004000000000000140080000004000000000000801000000000000000080010400000000004000000002000500002000008000000000001008000a040000000000000000400200004a000000000020020000008080004008000000000100100020000000000000000000000000080000040008200000000102000000004020000000008100200000000000011004000000000000000000000080000000000000100004000000000000200200200000000000000000000001040800008000410010800040060840080000000040800080800000000000100002000008000000020020000020000080080800000110010000801001001000000000000404010000000000800000000000002000000000000800000000000002001000000000400000000000000102000000000000008000000008000040800000000000200000000000000000000000000800000050c01000000000000004004000000000800020000100000000002000400000000000100810000004000000000000008000080400000800000200000000011040c0000004000000100000000000020028000420201000280000000000050000000212400100800100000030000400000000008100000000000000400000000000180000000000200022001000000000000000080000000000000000000000000000000400400400000000080000020010000080002000000000000000000080000200102000000002800000000000100000100040000000180040000000000000100000100000020010002000000000000000000002400000000000000080800004000011010000000000040000020000000000100401000000000800020020000000010000000000000c01000000008020000000000000000000000000000000000000010000020000200008000000000000000000000002000080000000000000000000000200100004000000000004000000000000000009000000000040000100000000000000000000000000000100000008000008040001080004000000a0000000400100000000000002000000000000408000408000001000000400200200000000000200010004000004000000000000000000000400400000000000000000000000010000000001000000000000000000000000002000000003004000100400800002000000000000000000040080000000020000000000100000000010002000000000000000000020004000000000002000000088000000000080228000041000040000000002000000100000008000000000001800401400000000040080000000000000000000000002001080000000000100000000000000001000000000100010002000000000100000002000000000000000000000000082000000000000400000200440000000008000000010000100000000401000000000000004000000200000c000084008012000001001000008000000000000000000000000000000004400002000000120400000000000004022000040481000000000400000800000000400300000008800000000000042000010000010004010000000000080001800010000c00000000000001000000000000200100040000000000000000001104000000000001400040000000008088000000000000002000000000000008000c00010000020000010004000000400000010000080001042040002000004000000080000002202008000000000000000000000802000080200002000000020002608000000210101000800080400010000008000000000000000000000000042000100082300001030200008000211040800020000010121006000000004400001000000000000004000004200012c000008000010000000006000010000400208100000000001800000011000000000000040000080000088000000004002000000000c00000000000003000000000010200022000001800000000200000008002000000000000000200000a000000010000400000004100080000010002080000000001110000080428000040010000000000000400000000020000000000000800000108040002080000000080400000000000000020008004000010600000004000000098000010000108008002001040820480000000000000040100080000000000010000001008004010000440000400000001100000404000200400000000000080000002008c00400000008020000110001064400000800024000000c0000008001000200000000200000a000002000400200080000020000000000040000000000000101000000000020004000000000000830000000000000040000000000008010001021400200008022000000020140008000000010811000000000000000000000000000000121000004000004002000000001c0000040002000200000001000008828000800010001000100401000a000004000000012000820000000000020000000000400002400000000000002000000220004000800014c001000000000000000002400000000000008000010000001004810000000200020000002000000000000000000000000080000000040000000c000400002000000000004800400000000000000001080000000080000000000000003000000000200200000400030000200080000000040000240000000110000040000020000000000000000c0008000008000080000001000000000502100040600020008000000000001800000100000010000000000000000000400000800000000000000040000000008000000000000000000180000000000020000008004200008000000002000804000000000000000000022000000400004000000020000010003002000002200040200000000000000000000000000000000000008000000000000000804002200000000000012000000000000000008000000000000000040000000100202000000000000000106800000000001000000000000000000000000041000000000500024000000000000820008004000800000000000000000000000000200000000000001800800000000100004400200100000000000800000000000000080000802400000000002001100000000401200000000005000802080000010001000000000001000100000004480000000020000000000012000000000020000000014000100000000000000000080000000200000000020000000008000402000000040000000000000004000000000000002000000000400000000000001004000008004040000000400040000080220000000200000080080800800000000000100084000000004004000000000000800800000000000401030000800040000000000802600000000000208000000008003000600000000000004100000000010000000042002000000400000000000000000020000000010008000000000100000000000102000001000040000200010000400000000840000000004018000000000000002008000000000020000000000000400002000100000000100020000000000000000000000000010000100001001000000000000004008008000040800000000140022002000000000002000000000000001000000000000000000000002000000400000000000000000000000000000001408082400000000880000000000088000000000000200002020000002000044004000000000002000080000000000000000000100000009000800200000000000028000000000008000000000000000000800004000408000000010001000000002000200000000004000000000002000000000000000000800000020000010010000100024410000000020000100000020000000011001000000100080020000000000000040000000000000002010000000000000200000001000020000000000000008000000000041000000000228104000020001000900000001200081000008002000000000018000000000206000000000000000000000000000004000000000000010004000000002044802208000000000220000000000000000008000000001001100000001000300000040800000000000000000000010400000000000080020000000000000000000000000100008008000000100000000000001010000040000000140000000021008000000000000004000000000000080000104000000000010000100800000090000002000000011010400000800100000000000000000000008000000000000000000008000000000000020000004082004000800000000000000000000804200000000024800020000100000040100020020000000801000000000002002000000000000003000000000000400000404002000000008000008000000100000000100000108200000004000000000000200000000020200008000000000000000000400000000000000804000000000040010002000000800040001040800088000040a104000000000000004102000088000210005000a0000000002001000400040002010001000200040008200000800080000001900001200000002080244008014000000800000000000000000a00000240810000008000000000810800000000000020020000000000000000200000000020002000080030000000000000000001000080000040000000000002110043000008000400004011000020000800000000001400600000000008001000001000020224000000004000800000000404000000004000000000000000100000000000000000004000000000000000020000800800800000080000000000000000000c0040000020040000010000100000000208000000400000000008000000010000800010020008000000000000020000000801004400004004000400200010080020000002010000000020000000000000000000000000000008000000001000000008000000000000200100000000000020008000000000000000008000000060000000002200000000001400000000002000000002000001000800000000300000000000000000000000000000000000000020000000008000000040000000000000000200000000000000000080000000000000200000020020080020004000000080000010000000008000000000000208000001040800004000800000000100088800000000000020040000000004000000400820000000003000000000000200000400000004010000008001000000000000004000010001000000000000000000001000000000000000010300082000002000010000000000000000100000800000000000022180000001000d000000800040000006000008000100000000000000000000000000080000400000000020000000000200000000000000000400100110020000000002000080010000000000800000020040008000000000001000001000000200000000080000000000006000000000000c40000000040000000000000000000000041000000200200000010040400000040440000000040000000000002080040000010000400002000084240000000000040080040010000100200024100a020000081888000080000100000000000020000180081021000000700000020000044084000000000042001440000400000000000800001081000002000100000000400008000000000000000000000010300000000000000000000010020000004000000000000010060000000122000010000000c0000000600008000001040000000000001000000000000024000000000000800000000000000000000000000004800000800000004800001000000002020000000000000010004000802000000000000000000040400000002000000000080000000040000400000000000000100000000080000100000000000000000000000040000021200000000004008000000000000400200000000000000000000001008008800000000004000000800000000000000000080000000001000000000404800000100001000001000000200000000001000400000800008080080006000002000000400000000000280210090104000000000008000000000004000040000200000000002003000080000000044800000000000002004000010000000000000001001300000100004404100000002c008000002000000000000002000000200000008080002000001000000000000000200000000000000080000100401204010000c0000080000008400000220000000000100000208000000000010004000000000000000000000000000000000000000000001004000000020100000000002000000000400000000000000000000000000004000000400100000001000018000000400008000000000000000000000000040800020000200000000010000002000082000000000000000060000008000000000200080000290000000000000000000400020000000000200120000001000000000100000000000000400000000000000000402004001000000000000000404000000008000080000000080020200000401080000000001000009000000010000000200000400240000006020000100000000000020000000000018000000048000022000000000004000000000040000000080000000000002100824000a000402000900020000000120000000010010000000000000000002040000105004000000000000000020000000000040400000000000000102008002000000000004008000140001041002000004000000000000080100000000000008800000000000000000800800004000000000000000000000000102400000000080401800000400000000510001001000000000200000000090000000010001000040000000000000000010000009000000000004008000000000000020100000800c04002000200040000000004000000020008001040000000008000100000100400100000000008000400000000000080000d000020000001800000000000080810000000008004000000000000000000000000200444000000000001000000000080200080100208000000000800020000000000000000000000000000000110000000008200000200000000101000002008000004800000000000000048000000000000024204400800080800000001000000000000000000800000000000200250100000000000042400020000008080000800000400000002000000010000000000002000008002000000000000080000800008000020021001000200000000000010002000000001001000000000600200000000000000000010000000010100000000000000000008000000108000000010000400000000000080000000000000000000000000000040000000100000000000010000000000008100c00000000410080000000010000000100000000000000000b800002000100000028000000000000000400000000000000000000000c08000000000803000000000000600000480040000002000000010000008300002000020000040200090000000000000008000000001040000008080000010008000a000000000800400008000000000010008250004012000821c0000400000410004010000000000004000200000002000010000100080880000000000200000000000240010000000000000000800000002000000008000000010000002000000400000080400000000020000000000000000000002601080000008040000000200000000000004000020000000000000000200102000000000c000000020001000001000000008000000000000040000000000000000000000000000000000000000000025040000000000000000004020000000008080000000002000200000000000040000000000100000000000002801000800040000080100080000000000400000000000080000000000080000001020090000000000088000000000000000000100000000000000011000000008080000000020020000000800005000001000080000000008010009002008020000000000004a000002200104100000100000000000080108200000000208000800005050001000080014200044004202800000c10040200001040000002000000000000080000000000020080008020000002000000000000040000000008000000000000200002040000000002440100000100000020000040080200050000000c0000000000000000000800000000000000100000040000002000800000000008000000000801880000000100004000000000000022000000000000020012000000000000201000020000000000000100080006000220000080000000200000000008400000000000004001008000000000020080001000010002200000010000100000001020010000000001014000002002000080040000000000000100000010040000001100000c0000000008000000000000000000004000000000002082400010200020000010000000280002000000010000000004000211008000000000004000000000200800000400800000000000000000080010000000020000000100000000000000000000100000000000800040006020000040100008000400020000001000000000020828000008140000020000000000c05000401000100040000000000000000000100000000110000000000402000040004000008000000200000100000000008000001004000000080000000000000000000004000000200000040002020000040004000080000000000420000000008000000000800e0001000000005480000000140000000000024000022000001002000000400000000000800000002002006000000000000400000000000000000001000010000000000000000206000000008000008026000000441000002000100000001000000000000000002000400000000000200000000000000000000000000040000400002000000200000000000000810008000000100000000000000000200000000000000800000008040100000800000000080100000000000000210004c0000000000000003000000000000000000002000000000088008100000240000000000004000000000000c20008000080000000004000000008008010000000000802400000000000000010008004020101000000002000000200000000000000000080000000000000400000000c01000000000002000000001100400000000400040840000000400004200008001000000c00000000000120000000000000040000000000200000000008000020000004000000001000000000080000000004000000000000800000000400006000004400800008000000000401008020000000080000000000000000000000000080800000000000000000020040000408000000000000001000000000000100000000040000000808000002408020000040001000000000000008011840000000000000001000000000024002000088000400000008200020010000400000000000800040000000042008100000000400004000100000004010200800000082000000000200030000000000000000002000001000004010000000010000000000000000000000000002000000000000001000808040000000200022000000005004008000000500400400000000000000000000000000000042000080024000080000000080000000000002000010000004000040000800000000000041008000040000900000000100020000002000010000400000008800001008000400048a00000000000000012800000000400010000000000000000044000000000004000000000008000000002000000004000000800008001000001000001000000004000000000000006040020000000440000010000001200000100080202000040200000010000000002000000000000000000020000001000000100004000200100800000008000000002000000040000000040000040000000004000000000080000400a00000000000000000000000000000000000000000000000000000300000040002000800200000050500400000100010000000000000000000000000040000000080000008000002002080000000000008000500000000000030020001040000080004001120010000000024080000000000800000010000400800000000000003000000018000604000000010400020000010000000420000000000000000000008000000000100020000000000004000004000000a0000000000000000000800000000010440000000800000000040000000004000000000000000002000000000000000000800000000000200000000000020000400080001000000800000004080000000200800000000800000000000000000000000080000000000000200a00000000000000080004000000000000000008000000100000010000000000000044000008002000000004000109000000000401000000021000000101000c00400000000001040000000080300180000200000000001000000000000008000000100800000000040100020000100140440500000420000040000080000000000010004000000040002000000000080000000000208000002000200801000002000000040220000010004000000000280004860000040000000020000000000000001000000000100040000000000420000001000880080000000000010080000000082000000000001400000010000000080000000000002001000000000000040010000180000010018100000860000020100000000004408000c020004000000000080000280000000000000200000000000040040000000001000100000000000020200000000000000008000000000000020000020000000800400000000a020002000004004000000000000000020000000000000000000000000000000000000000000080000800000004000000000000000000000000000004000200000000800420000000002000000000040000000000000000004000000080200000000000000000008000000000000000000000001100000008041000104000000100000204000020000000014030004000002000000004004100000000000082000000000000018000010004000000002240100000800008800200000000000001000000020012000000000000000000000000000000000000018000000002400000000020000020000000000000000000001000000000000001003000008000000004000800000000800000000000800000000800012008014000000404000001100001000600000001100002000000000000000000400084060000000000000000000000104204020000000020000000002080100000000200000000000010000000000000400a00000800000000000008000000000000000001000000004000000020010000122008000000002010004000000040000000000800000000000102000000000020000000020000000000088000000000000020000000000000000000000000000100000410200000000000000000210112008000000440000004000008000000000004000000000000000400000000000080082080000000089000000000001002008000010000800000000010000010010200000002000000800000000000000020004800000900000000000000000040001080000000200000800100000041000040010000190000004000000000010000002000008000180000000000022200400020040140092000000040000000000000000100010000008211000004000000044001000000008800204000004080000800000003000000000000000000400000000200000010000000000000888080000200000000048000000000000000000800008000d000000002600000050000040000880000000000100000000400000000840200000204802000000008800400000200100000000000000000000002000080200100008080008000000000000000800040000000000000080008000120000000000040000000000000000001000020010000002004000010800001000000000000100000002008000000000008000002010080024002000000004002000000000002000000100000000000041000000000000204000004000002c200040000002000000200010000001000000804200080104000000000000000000000000000000000020000000000020008000002000000000800008000000000001020000000000000000400000000040000000080000000000001800000000000000101000000080000000040000004000020000022000000100000000000000008000000008000000080000000000000000080000000000000000000000200008000000000000000080000000000000000000000002004080080000010000000000000000000000000000000008020800000180000000040002110000000000000000000000200800000000000000440000000000000000000002000800000000000000000000000000000000000408000000020000000000000000040002000000000000081004000002000010000440000400008010000200000000080010800000100100200000000800000000005004000000010000010000800c000020000000010000000000002000000080100000081001800004000200000008100040000000000000004000100000200000800800000000200002000000040420480200100010040048000000000000402000000000000024000000000200000002000020000000400200090000004000010000002000100000000008080001000081000000000001002020040080100400200000000020200010040000000000a00000000040000000000400000000040000000000002000200000004008000000000000000000000000200000000000008000000000000000104204080004000010000040000082004000000000000800040000800000000000000000000000000000000000108000040020010000000000000000000000200040001000000010008000002080200000000000220000040000000000080000000002000800000101000000000000004000000400000800000000200000000001000000000004000000080000000100000000000020001000004000000000000000040000000000010040000104000008000000000082000000008000009000000000001004000020002000000000400008008008801005100000000200078000000010002002000000208005002000000002804040001000100000000004000400000000100400000800000080040002020000000080400080008020000010000004000000040000000a20410000000000000004000000000008000001000400000010002000000002000000100000000001000000040000080000200000c000010000000000000040000000000008000000000000c20068000000006800001080000000080000000000000000000002000100000800000000004002008000000020040000010000000000110000000000400000080000000000100200800000000000800000000000400000000000000000000800000000001000000000000000010041000000000000000001000001040000020000004000280002000000001000000000000100004000004004008040010000000000060000020000000000000400000000022002000000000000208000000100001000000010000000002040000000000080000000000000004000000000000000000010000000000008000800200000010000000102000000200000000000000000000622100000000000000000200000800000000400a00000000002008000001000000000040000004100000020000000020040000000000000008000000000000000000080000001000000000084004400220000080000002000100000020000000000000004000080040000000000000000290000200000000000100000040000000008040030000002010100080000000220010001008002000000000200000000100008004008000000000100020000000004004000000000030000000800002000400000000040000004040000000008000800800010000000580002040010101000008000000200000800440001000000004000210040400000000000100000000000020009900000000400000000000000200080000010020014008010400000001100000000020000000010200000000000000002000000000000000040000001000000040000008000010280010020001012001004000004000200000000800020000088002000080002040400014008000000001000000002200008000000000000040000009010000000000006000800000000800000000400020000000000000000000000000000000000000000000000004800000000000100000000000000400000000004002000000040000002000010010000b08100000028001084000000000000000000000020000000080020004000000000000000400000000000000040000088000400000001000001000000000000004100000000000000000000000020000400000002010000000000000010010000000050050000000000000820000000000080000000000000040000000000000000210000000000040002000000020400800000020200000000880000800000000000000000200000300000000002000020000400000000408004800000000040000000000002000004000000000000021000000000000000400010020801200000000200002000404000000008000000000041000100a0040000000040000000000002000380000002080000800000000008110000000000020040000002806008000050000000004002200000010080000000000020000000040000000000000000000000000000020040000000020400000000000000200082000000000000006000204000000000000000004000000000001000040000008000101400000000004040000000200400000400000000000110000400000000000001000800008000000000410000401000000000000000000000000140000000100000080400002000000000000000040000000800000000080000000000000641000000000040180000200000020010000001000000000000000000200100000000008800400000000100202200010000000000000104000040000000000000004080100000060000000000000000800010000000000000000000000000000000000000000000000000000001000000004002000100000080002000020000000000004002000000000000000000000010080000004000000000008000002000000000020000000200000800000010000002000000000010008000000020001000000000200100004200000000002000000000000202000000000000000020000800200000000000000000000100400082000000200000101000018008400000000040001004004008030200000000001200000000000000000002004000000000000800400000000000000008100000000000000c0000000000088000000000000200020000000010001100000004001040000000000002100000000000020000000200000010000000000004000c00400000400000000001000000000000100000080000040480080000000280000004020001801080020000100008002000000004020010000800400000000000080002008800000000000000080000080000000000000800000040000200000000000000002800000000000101008000200000002104000000000000000000000000014000000000000000004020040000100018000000000000000000010000000000000000000000410000001004000042000100002028008200000000000088000400000200000000000000008400000000000000000000000000000004000800000000000000000080010000000200000000000000004000000800000000000000044000000000000000000000010040004000000000014000000000000000001000000000000000024000100000020080001000000000000000000000000100000100008020100000000000010000000040010400000000000000001000000000000000000002400000000000004000800000000000008000800000001000002000100000020c00000004001000001000000000000000000000020000000000000000001000000008000000800000000000006004000000000400000001000000000008000000000000000000a00002008000040100208000000020001002000010000000000000000400008000000001000100200000200000402000000000080100c0000000000404100000000001080008000003200000000000120000000000000000004000001800000000000000000000000020000004400000000008800000000800800200010000004000000000104000000001000808080010000000000000000000400000000000000200020000040000000000000008080000000400020000000800400000200080000000040024000000000000000000000000000044001000090000000004000000020100000800002080000008000010000000000080000000002000000020000018005000000081808408000000000040210000000000000000000000000000000080200000080000000008000000000800001000000000000010000020010001000000000000804008200000000010000410008006008004000000000020100800000004a00002801040000000c00000002000001800000008000000000001000000001000300010008200008000000000800000000040400000200004000004000000000020001200000000000008080000000000000004000101000000000000002000000200000040c0044000000008000430002400000002001000042000000000008000000010088800000000010000000008000040000000003008000001000180000000020800200000000100000000000020200080800200000008086900000004000640000000080040000090000020000000000500000002000000000400018000000000001000008002000000000022080000080014000200000008010040010404420000000000004000000048000280000000800000040100000000200200080000001001800010000001910000000020000000000000200000000000000000008800008080000002000020010000400004000041002000001008010000000000000000100000000000010000000000000000000000000000000000000000001000000000000000000000000000402000420000040000000200000800000000000000004000000000000000000000000000000000110020400000000c000000000000800000818004002000000000001000000400000000004200004000000018000000000006000000000400000000400000000000000000000000800000000000102000000000110058000000000001000000000400000400000400000000000403000000008008380000000020008000001804000000000000000000001800000000000104000000100002c40000200030040000800000001000000000000200002001000000000400000000100001000000000000000000400000000000000000000000000800400804000000000000400200000000000201000004000000000000000000008000000000000020000000000040100000000000000000000001810200000000800004004000000000800000000200000000000010100800108001008040000000000200208000020000008000000100000000030080100204000000200008000000140000000400000000000000000000000000000000000000001000000140008000120000090000000100040000000000000000000010000000000011002008000000000000000000000000000040000000004000201010000001081000000400004000000000004800040000010000200000000000200000000020000000000000000020202400040002090000000000000000800000000a0000004401000000000100002100000002410008000000080001000000000000200804000000000800000000000300000000000000000100000402000000400000004000000000008004000000100000000100100000100000000002000000000000020000020000000000000000000080000000004000010400000000000020000010000000001080060001000000008000080000000000000000000080000000000000000000000000000000402000000000800000400200000001000000004000008000000040000000000000000000000010001000000000000100000020000000000001000000200100002000000000000002020010000000000000004000000028800000000002000000000000800000080000000040000000000000010040400010000040000001000008000000400000040000028000440000001200000000008000802000180088108000010008000000000000002000042000000008000000000180000080000000000000000000008000008000000000000000100000000000000000000000004000000000000080000000000000000020000000000200040400000000000000000000000000810000010000000000004000000200000000002000000000000001084100001000000000000000000000400000001110000024800100000000010000800000001000800000000000000000040001008000040000000000000000000000000010000000000004200000000012000000000000000000000000000000100800004008000100000400000000400000400220880120000020400100000000000800080000000104000000000000000000000000000400200000000000000000000000000000000000011200001000000010000000000000000000000004000000000000000200000000000200020004000080040020020000020000080000c000001800002000000004400000000000800000002000000000000000000002280000000400000000000000000000000000000020000000040004000000000100000000000500000000001000002000000000840020000200000000180080003000014202000000200000000000000400000400000021000010000a00200000900641000008000400000c8800008000000000040020000040000800000000500000000000020000800000008000000000002000002000400000000010001010080002000200000080400000000000008200000000000000010000102008000000000040000000001000000010000000040000000009000000000068020000000004044000800040000000002000800000000410000000005000000040200010000200040002000000000000a000000000200000090000000000000010000000000000000000000100000600002001000006002088000000000000000000080000008020000000000000000000000020002000000000000002000200000000000000000000002000000400004400000000800000000100000000000004008000000000000000080000000000000000000000000000000400000008000080200000000008000002000000008810000040000000008000000000032000000100000201000000000040001000000400000a0002000000010004000000000000000080084400000000000000000000000000000000800001000001000800008000000000080000080006000008400000000000a00000020000000004080002000880c000000000008000000000010001084100000100004000010000000806200008000000018010000000003000000000080000000000000200000100000040000000000000000000000000008000000000000080000000000000000000200002000000000040500000000000400012000001000000000000000080000800020000900000080000000080000200004840000000000000008008000000100000000040000000000000100000000000020000000000000000020000010004000000000000000000000000000200000000000000000200800100080c00000088040000000000001801100000000000004120000c00000000000001000000000020e0000000004004100000000001400800000010404000010000040800000000000000080002000080000000001000000000008000000000300000000000802000000002000011800000000002000004000000008000110002000000002000000000400000400000002000000000000000000080080000040000200000000001040200000000100000c0000000000010010000000100000040000100000600800002800000000004800020002020000008000080000000800000000008000000000008800008000000010000000000140040040000000108000010000021040220000000000000018000000000000020100000200004000000000800000000204002000000000000400080010000000000002000000000000408000000000000000000000080080001000000000000200000000000000000000000000000020000000000100040000000008000080000000000000000020000000000000000000002000000040000008000000800200000000908000020400000040200100020010000000000000000000020000080000200000000004000000000000000000020000000000000010000000080000040000000000008000000000000000000000000010200100000000000000080040040000001040004c010040010000010800000204000001000000000010000001100000000000000200000100008000000000000000000004040000100000000000000000000000020001000048a0000000000004000200000000000002000100000008010004080000100089100080000000000080040002000001000000100000800000200100000502000000008000010200800000000000400000000000000000000020000000000004000000000000013000000000002024000020048000000000040000000000010000001000080000000000800004000000000000000180000000000000000000001000000008800020000000000000080008000400800800000000800400000000000400820000000001000000000000208020000000000000000010000000000004000000000001000000000000000008020000000040000002004000000000000201000400001020080000100008200000000020020004000008200000000000000000000100080000004010008000000010000000000102000000000000400000000002082000008000000000000000012080400004000400200000000000005000044080000000200001000000002000240800000000000020000000810000000040002000000000020400004020000002000000080000000001018100004000004020000000000080000400000000018000000000000800000004000208000080042000000080001000000000400004000020400004000000009000000000000200000000800000000000002001002001001400000000000010000008000000000000000000008220040400000000800000110000002000800000a444002000000004000000000000400000a0200000000000100000000000002000000200000020000004000000010008008000000081010000000000200080000000040000000000002000102000000200000400000000000080000004000400000000000000000000000000000008000000000000000404400000000000040018000000402200004000000000100000000040000001000000000000010000110100000000000000008008000800000000000012000000000000000000800000000008000100000020000000102000000800004010000c02000020000000110000080002004880003200000804000040002000000000100008000000400000000000000000000400400000400000001000000000000200000280044000000000800000009100100004000000020000000000000800100000000000210201820000000008004048000000001000000000400000000010001000980000002240000402000002000088009002200000001000000000002000000000000040000000000000000000004000400002080000000000010044000000080000000000200000080000400000000000000000000000000000000000000008000000000040000300080000900100800040020008900400002000000000002040002000000010000000000011000000002040020010001000800000000000500010000000000000000000020000000040002000000100000000200200000000001000000000400000800000000000002000000050000000000000000c80002000000100004000000000000000000000020080000000000080800800000010000200000000000008000000000000000000100800000400800000200100080200000000000000000002020000000020000200000040000000000000001000000000001000000010000040100000040000000000c08000000000000000000000000000081000020000400008080080000000401010104000040000102001000800084000000020000000001100040800000802000020000020000000080040000008810040100000000000120005002000000008810000400000102020000000002020000200000000080044000020008008028140000001002400004020004040000800000002000000400000000010400401000000248000000020008800000000100100000001c0004000000020000800040000080000008000010000000100001800000000100000008000002000000100000000000000000000000000400000000400001005002000080201010020000000082000000004000042000000000000100010000000000801000000000000004100000000200008000000002000800000001000080000000000000000000000000400000000000400000000000000000000008002000001000000000000008200000020001000020000010000108000020080000000002000044002000200400080001100000000000010000000004080000800000000000000100000001000000400000000082080000000000600020000000040040000000000010800000000000004000180200004000080008020100040010000002000080000000000000000840000000988000104000000000020410001000000002000010000004400000000000001000000000000200004004000800000000200000000004140000100080000000000100000000008c0000000000000000a081000000000000000030004000000a00000000000000000000004004100000100804010020010000106000200040000010000008000100000010000000000000000000000200000000400000000000000004000000000000000000600000000000000000000000008002000200a000000000000002000000000000008000000100001000000400000000000000000000000001000000020000010000000004000000200000000000000800000000800100040000000000000004000000000000000000408000000000010400006000000000800004000000062010000000140000002000000004000000080000000400000000001001000000000000200001003000000000004000000000000800000008010400000010048000000000000000000008000000000000000400088000000000002200000000000001000880204000001000010000000000000000004000000000000010008800000000000006000008000000440800020000000800204000000000000000000000001000000000044004400040000020001000000000000200000000000000000000200000010008200010000000000400000000000000040000008000002000000000000000800000080100000004002024000000000002000008000000000000000000200000100020200000000000400100000000021000000000000000000000000000900000000000204000000002000000000000000000000001000800000000000800000000000000000000000000000000000400000000100000000400402080000101001000000000000220000080000000000000000000000110002004000000000200000000000001000004000000000000000000000000300000010810400400004000000000400000400000000000001000800000000800000000000000000000020002000000200010000000010400018000000002080000000000420005000000080000000080020000004000480000008000000000400000000000000000004020040000200200000300048020004020800000400000100200000002000000000000008000000010001000080000000010000000a0000040010008000000000000100000200800004000044003020010000000000002000000000000004000000080000080000000000000000000000000004000000300004200000001004000000000000002220020000800000000010000002000002000000000000000004000000020080000000000000000000000000080000000000000200022010800001000408004000000001000000000000000000824000000100000000000000000000040000000000000000200820000048000000000000000000000000000000000000015000000000c00000008200081000000000000200000000000000000000000000001200000000000000000020004100200000000000000000600000000000008000000004080000000000400000000000000000000000000000100000040000000000000000040000000000000080000000020000000000000004000000000040010000000010410080000000004010000042100000041100000008008000080000000000000000000002000000004004000018100000000000000040000004000000100000000080020002000100000000010000008028000000008000000080002000002200800400000000000000000000001000020000120090000448000000000001000000000001000000010000800000000000402000220000000600001880006000200110000000000102000010000000000800000800000001000000008000400020000000000000000000040000000000000000200000020400000000010000000000000840000000040048088000014000001000000000800000010000800400008000001000002000200002000000000000048008000001001000000000000000c000104400000020020000000004008200000000000000000800200100800000000000000000000200000000001000000000004004504000001000001000080000000200000002000000000002002800000004800000000000480000000800000000000000020000012200c0000040900008100000200000030000000000000000000000000100002000000010000000000000080000200110000000400000000040000000000000000200000000002001000000000840020000040000000200000000000000000002000000000000000000002000000001000000008000000000020000000010004000000000000000000002000000000001000000480010000000400001000000000010010000000000020000000000000400000000400000200100000000200010001000004100040000000000000000000200008000000000400000000002008000000000c000000000000000000000000000000000004410000000040000000000008110020000000020000000008080080002000000004000009001000400001000100000000000000000040008000000008100008020c1002000000000200008000000040000000400200000000000000000002c00000000000001400000000000000000000000800000000000080004000000a000000000000000000000000040900000000000000200000000000001000000000010104000000400000c00000000008004000240000000000000000000000400000000000000000000000000000000004000000000800002000030000012000000000000000000000000000000000300000000000000000002000000400000000000000000100000280000000020000000000000000000000000420400008000000000000000800000002000000000000000000000100800000000000000200010000000000000000000000000000000000000000000000000031000000400000000008000000000104c020002500010000000000000020000000000000000000101000000000000040000004800400000000000000000100000000000040801002000000802000004400008400002000081000000001000040080000000100000400001000000001000080000000200008000040000100000000800000200000800000080000002000000000005400200000000010040000080002004000000000002002000000000000000208004000001000000804000010000000400000000000002000002000400000000000100000500000000020001200000004000200800000001000108000020300100008000080000000010040004000000000010000004080000010040000000000040000000200008000000000000000400400000000008000000000022000000001004081040000020080020200000000000000001000000200400004000000000000000040000200000000000000110000020001000000000000000000000000020000000000040080200000000010008800000000000000000001010000020000040000000400001008000000000000000000040b0100000004000002000004000100000080000000000008200800000002044000600a0000400000000408000000000000020000000010004400000000020000000000000080040000000012000010000000000000008000400000080000000000000000020000000080000000000000000000200000000000000002200000002000000010000004000000000280000000000000000000000000000010000000004a01000000000400000000000000010000000008000000000000000020000000000000000000000000000004200400000000000000000004000000000020000200808000000000000020001000400000000000000800010000080000000000000024000000100002000000008000000001008000400080208000400000002080000000004008000000000051000004000000000008000000000000204001000400000008000000000000000000100020000002000000080000010000000001004000102000000014002400000002004000002000000020000020000000000000000000001000000000000000000201800000000000004020000000000800000000004000400000020000000000000808000000000002000000000000000000014000004800000000100080000000000000000000008000004001000802000000100000008200008000001000000000000000000000010000000040000000001000000000002400300000100000000021000400000000000100400000004040020000102000100000000000000000000020000000000000000800040000000000000000020004000140040200010000000100000040000040000008026000000020000000000000010010000000080100000800800201000002082144000000008020000000001002000001000000000000000000000000000008000000000a00000010000000000000000000000000400000000000000000080020100000000000000400000000200080000000000000000104028000000000000280020000000050000000200000000000001000000000000000000000040001004000008000800800000220100000000004200000000000000020000000000000080000020000100000200000000400002000000080000000000000000000000010008000000000040040100000208000000000000000808000002100000000000004020000000000000000000000000040000000008400400000000000400000000200000020000000c00000000000080000000000040000000000008401100001000400000000000000000041000000020000100000000018820000001000000004000000000600000000000000000000000000000000000000000000000000010000000000000010000002000100000020000000000000200000000000200000000000c00000000800000000000081000000200000000000008080000000000200000000000000800000800000100000000000000000000000000000000000000000000000000000000000010000040040001030c0000040000000000080004000108000000040000000000100000200000000440000000080000000001008000020000000400400100000000020000080000000000800000000000000000000004000000000000000000000000200100000040000002000000810000000000010000000002000010000000010000000000024480000420000401000011000100000000202000200000000800000000101001800400000000200000000000000021000000000000004000000000080800000000000008000000000000000000080002000000000002004008000010000600000000000000200100000001002000000000300040000000000020000000040802000000000400001000100008000000000200800000800400002000000201000000200000040000000800000200000101000200000002000200000800008020000000000000000000080000000004200000000000000900080180020000020200000001000004800000000008000000000000000000000008000000000000100000000400000400000001000000000000200000042000800000000000800000000000011000000004004000000400000002000000000000400150000000000000000000000080000000400000000000200002000008000000000000000004000000041000000200000100008000821030000200100004000010000000800000000000200004800000000200000000000000020001000000100000800000100080000000000000000002000000010020000000040000000000000080801000000000200000000000040000a00000004000220001000001000000080090001000000000002000000000000000080000401000000000000000000000420000000000200000000000100000000000004000000000004c000000020000000000000000000000000000000000000000000048020020000000020080000000000090000004000008000000000000004002000000000400001000008000000000001000000110200000040000000000000000000000002000040000040000000000008000200180000000000010400000008100080000000000000001000004000000000001010000001002002000000000000000000800000000100048000020000000000000000000c10000000000020100000000000100000000000000000000000000000000000000000100000000000000000000000000000010008102000004000000000000000000000000000000000000000800000840002000000000000000000000400000000000021000000000000000000000000200000000000040080040010040000001000000002000000000000000000020000800000000000002000000000000000000008000000000000000800040002000000000000000000000000000000000000000100000000000000000000000000000000000000006000800000200040080004000000408200040040008040000000000020001000020000100000000000000000040000000000000000200000040000400004080200008010000000000000000000000600020000040080010280000000000000000084010000000000000001000010400080000000000104000800802002001004001000000000000000908080000410000030200000008005000100200000004002180004000880000002000000000000000004080040000002010000000080000000040000200000000100040018000020400000000008000000000000020000000000004001000001000080040200800000010010800000800008100000000000000800004000000002040000100008400001040000000200008000000008000000000040000000000000000000000000000000000010000022000000040000000000800000000000000000000000000200040008000000000100008000000000000000004008002c0140084000010280000000080000000008001008000000000080000000000010000000000001400020000000000000000000000000020000001000000040080110000000000000000000100000008004000600000900000000000000000100000040000000000100000000000020100000080004000440000000000080000000000001000004400000010000000008000060040020000008000200000000000000800000000000100008204000040400000016000000000002000000000000000000240000000060000000000000080100800800001000020400000000002400000000000000206400000000000000000080040000000000000020000000840080000000010400000800800000000000000000010401200081000000040000000002001101000000000020004000010020000000000200800000040000000100000000000c0000000000000100000000400000000000002000000000000000000044000220000000100000000000020000400031000040000004004000000020010a000000000000400000000000080000000000000000000000000000008200810000020000040008000608004000080000000000001002000000000000000001010000000000010040000220000000000000800000000000006000000000000400000808000000000000020000020002004004000004000000008800000000000080000020004000000800000000104000001000100000000000100000000001000002000040000000208000000000841000080000002000020400001400000000000008820000000e00000000008900000000000000000100000001000000001000002000100020000004000401000000000080000000000c000001000080120000000100006000001000400040200001084000200800000000000400000000000200001008000004008000000000000200000000010000400000000000802400004008000000400010000000000002002000000000000000000000000000000000002008000000000010000000000080000012200000180000000001000000402000000000409000000000000000008000000000000031000000022004000004000000000000041080000000400014000000404000800000000000000000000000020000008208000000002000000004000400000000000081002000000100041080000820040000020000000100000000000000000004010000200004000000000200000008001000000000008000000000000000004000002000000000000008000000041001001000000000000010020000000000020000001000002000000800040000000010000020000004008000c00000000c00000004000000010010000001020000000000000040000000100000000100040000200000000000000000010010000000000000000000008000800600000000000001000008000000000000400000020010000000a000000200000c0001000000400000000000000000000100000000800000008000000009800800000016200002000880000000400400000000000004000000008000010001c000000028001000a0000010000000000000000000000400080000000100000000000000040000000040000100000008400020408000000080000000400a000400000000000000000000040800000000002000000000000000000800000000000000000000000020400000000100081000201001010200000000000000000200000000000000000000000000800800000000000100008000000810000000000000000000040100000000000200001000008000000000000000000000004080000000080000000100000200000000000042008000000000004020000000000000400000812400002000000c009000000000000000000010180000001020000008000000000001000800000080000000000100000000200000010000000a000000400400100800080000200000010800000000000000000000100000000100000080200000000100200000000041440000220000080420000010000002040000000440000000000000000000000000020008002080000040400000000000000800000000200201000400000010008000080000000200400002000800800008008000100000040008000000410040020080800000100088000100020000000000000904000200000000800000000000000080400000000010000000010000040000000000000000000000080000000200000000006010000002000000800000000000000400000040000000000008100009000080020000004000000200000800000000000000000001000000000000009000000000100000000200022000800800000000000800000000000002000000400000400000000000100000000000000000000000080000000000000000000000000000020000100000000003002080000000000800400000004080400000000000000000000400000100000000000008000800000000024000000000000000000000300000000000000c0000000042010004000000100000000002020000200100000080000010000040a0001800000020000000004084100001001000100400020000000082040000100000000100300000000020020000800000001040002000000000000400040000000000000000000010002000000002040000800000008000000000000080000000600100000000000204100000200000000000000000000000000200002001080000804010040100000000000000000200000000000000001000000000000400000020000001000000080000200000010001020000010000000000000000800080000400000000000000000000000000000000000000000000001080000000000000000000000002000000000000004800000012000000008000000000000000000020000210000000000000000000504010010000000080000000000006000000040000000000000008000000002000040000000000000000600000400000082000000404000000200010000080100000000000000001000040441100008000041000000000000000000004000001000000000800000000000000000021000006000000080100000000010000003000000020000020000044000001000000400224000000000000000200000400080000020000004004000004000002010000000040000004004000000040000000200000100000000000020040000000020000000008000080000000020010000050004000000000000000000064000000080000000000008018002001000002002200000000008010000000000000200001000820004020000000000010000000004002000000000000000200000800000000000002200500000000400000000000000000000000000000000000004800118000000000004000008000020080800005000000000802200400000000020000000000000008000000000000080000040000400000000000001000000100000200001800000000001000000400200000000820000000080020000000000002400000000004040000080000000000000020000000000000400008000000000000000020100000000100080008000012010000020200200000800040800800000000100000810000000000000000001000000000000000000080000002000000000000008080400000000000000000000000000000000200000000000020001400004200400000000000021000000040000000000004001000000001000100000008000000000000400000020000001000002080040000200218020000000041000000000000000400000000000800000000000000000008002000000000000000000001000100100000000001400000000400000000400010000000001000100100080004080000000200100000200040000200000880002000000140000000100800020422000000100040020000040000010000000000480000080000040000000000000000001000000000000000004040000000000c00001000000800400000000404000120800000000000000180000040000000000001000000000100000008200000000000000000040010000000000000200000000000000000000020000000000000000008000000000400020000000000004000a00000040802020000000080000000000000000000000000000900000000000080000000008000400000001000000000080008000400000200000800010000000000000000000802000000000000000000000004000400000000080000004000000000400000000400001100000000004000000010000000000000001000000100000040000000000000400000000401000080000004800000024000000000000020004000200000000000001000000002000000000000000000080100000000010000000001000000000040000080000080001808000000000000000000100002000008000000000010000000000000010000000000000000040001000000000001000800009000000000000020000000400006001000000800080000040002000014020000400000000800600000000008000800000000020000040000000010000000000000000210000000001000800000010000100040001008000000040000000000000000030000000000000000000000000000000000000001000000000000000042004000000000010000000100000000200000010000210000000000000000000080000002000000000000080000000000040000000000000000800000800048000000000080000000008000000100000000000000002000000000000000000002000000002004000200040300010000000104082000000000008000000000204010000010008000000040c008002000000000000000200000000140000004200000002000000044000000000000410008010020002020000000000000000000000080040000002010000000002000000000000008800000008000001000002000000000400000000000000000020000001000000000000000000300000020000000000000000000200024080000801100002000082000000400000400000000000000000040000000000000001080001000400000040800400000000001c000000000000040400006000100010000000000000000110000000000002000000002000000000008000000000000100000200100000000000800000002000001000040000004000000000000000001000800000000000000100804000800000000000002000000208002400000000005000200000800000020008000000000000000002000000000000400000000000000000000004800000000100008000000000000000020000040400000000000002040080000002000000001000000000800000000000014000000000000000000000000000000000200000804001800000000001602400008200004200000000002000001000000040000000000000000040002000000000080000000200000000000000000000000000002000020000000000001080200000008051000002000000804000000008000000000000001000000000200000000100100a020002110000800000000200000000000000008081001040000000144000000000010810081080000002001000000040002000000000001000000000000000010008200020000000001012000008000000008400000000006000004020000011000000400200000000000020000010101002000088002000200000000002000200000000000100800002000000100008000000000000002000200200000008000820060000000080400000000001000480000000000000000100008000000000000000000400400008004004200000400000000801080080000140000200081010000060804000000000000010220800201002401000008000021040000000000400100000020001020101000000200000400030810002088000080404200800000000000000002000000004002000001080000000000000000000000000008000000010000c00000000000000a000800080004020800800000404000100000000002080000000000008008010000001004000000000100088000018000000000400020002000012000000000000280280000000000000000000000001000000009180020000000004000040000000820000000400200000001000020000000004000002000000008000000000080000001100010020800400c0000000200008000008040000000000000400000000080041800010000000000800000000000000000000800000000000080008000200000c0000000000000000000001000010000000100000010400a08000000000042c000400000000020000000000000823000000000000040000000202100100000000804020000000600240010000080000000040000000000089800001080000002000000328000020000040c008000000001801000000000801000000000080080000000001000000000000008000000020008000000000800042010000000000000800000800000002220000000000501100000000400000020000000020400000004000000000000000000088000000000003200000000080840000000002000000001000008000000800001002090000104000000000000020000004002000000002200000040020024000000000004000001000000000000010000000000002000000002200000000001100000000004012008000000000000000000000000000000040000000020000000000001000000200080004000020000000800000000002100001000000000000000005040000000000008000040000000000000000000000000000840002000200020100000000000040040000000000a200000000000004000044000000010000000080042000000000000800001100020000000000000000400000400000040200000000000100004008004020002000000800000004000000000010000400000000041002000000000000408000000000001000008280100020011000000080000000001000004400828000000000000000040000000002000100014100000020900000001040002028010000000401000000001800200000042000000180008006000000200400000100040000000000402120000021001000000200042200000400000008000000000401800401000000080000204000000020000800000800082000000000e10000000008000800000001000100022010000500000000000000000000000800400000440000002000080080000002200200000800000800000000000100002000000000000800000100000500000000000000020000000000000000041000011004000000000040082000000000800200000000008040000000000000000000200000080000100000000400000000000004000000000000010000000000002000000080000001000011200000002040042000000000000000000000000000000000000040008600400010000000000008000000000000000000000002000040005000710000900000000a0100000000010040000000000200000000000400024000004080800c00000008000001020040000000000000080004000000000002000000004000000000008000020000000080200080000000800010000a00040000000000000000020010000030000000400000400800000000000002484088001100c00000008000100000000020000000000004400000008001200000000001000000000000000000040000000200020200000000800800814000008000100800000100080000000800010820100000808800000000000000400082000200080000000200000c001202000002000000008024040000000000000000000000000000000000880041080010102000200000000400000000000000000200001000000000000000100000000000000000000000000048000001200002000000100000040000000000000000000000404000000008400400000000400000000000000000010000000000028000012000000000400000000000000010000080400100000000000400080100000000000200000000000100000000000000000000000000b80000008000000800020880000100000080000000000000540000000000000200000000000000000008100000000401200000000090000000000000208000000000048400000200010000140200100000000000000000000110000000000000000010000000020000040000000010000022000000080100204020000800402011000010080040020000040204010000048000000540080000000008000000000000000000004000000000000620000002088060090000408200910009000040020000080000000000000000004008000000000000000002080040000100000000010000000800000000010020000000000000000000000000800001000000004000408000400000001014000000000300000800000080000004000000800040800002000000000008000010001040800000000000200000000000008000001000020000010004000000001000800000000000000008000000a000000000100000000040020000000000000008040000000080000003000100200004002010000800000000000100000000000800002000040000000002201000080800200000004080300000000000000002000020000020100000080000000010010000000000000000000000100000020000000000000002000000000000000000004000000000000001000000000000000000001000400000000004001200000000c00000048000000000000000000000040000000000000100000000000000000000000000000000080040000010008000300000800000200000200008000c000000000000050010000000000800004000002000000000000000100000000000000800009100000000000020208000000004000201000000002000000000040000000000000000000000000000000000000100000182000000400000008000000000000000000100010000000000004000000000001000000400000100440000000000000800000000000080000000808000c000010800000020000001000006000011000000000000010000000000020000000000000000202000200082000100000008000000000001080000040000000000000000080100000000001000400020020000088000000000000004000000000000000002000000000000000000020004000000800000010000000200002210900020020000100000000000000800002400000000000101000000001020200000014004000200008800020000000000000200000040000001000002000008010000200000020020000200004010000000000002022101040100000000004202008040000800000200080040020000040000080401000800000002000000000000400040000810001004000090000000100040000000000404008000000000000002a000000000000400000004002001800001000008241000001000000004000101010010a1000010040000240040020000040118000000000420000200000000040000008000000100000030000122000004040008000000108080000000000401000000000080100000000008800000021800000000004000000000000c00000000000000000000400800000000080200000000200000000000000000000000000010008000000108200000000400002000200000202200000002000002000022000000000000040a000010000000000020000000002010000000000100040000004002408000000002080800020012080000041000000000000004000200041020000002000004000008000000800000800000000000800000000000020000000200024000000000000000000000008000000000000020080000000800104000000000000000100010000080004000800000000a000208044000000000010010000000000002000000001000400000204000900000004000001400000000000080040600041181008000000000000000000000000500200000080c0001000000010000000000004000002000000000000000000000202000020000000002000050040000400000000000000000000008000100000200000000400080008000090000000040104841040000000040000000001000004004000000001000000002000044000840000000020042000000000080410000200010001000100000008022000000000000000000000000000000000000000000000000000000000000000000000000000000008000000001000100000200000020020000000800000004050000000000000000000000800000000000002000000080000000000400000000040004000800000000000080200000000002000000000000010002100000000000220000000000020000000000100440040000c000000000040000000088000000000000000880000000000000000822000000202000008000400000001000000020010000000010022000002000000400000400800000000000200010000000000c000000000800800000108000000000800000040000000000000000002100000040020408000000000001000000000000a00000902c000000080800000000100032000000040400440000800081a0010800000000004000000000000050480400000032000000000000040000000001200100000000000020000000000000400000a0000000080000400000000008000000000a00000820000004002002000100000000800040000000001085000100000000000800402000000004a0000800000000000100000000010008001000000000020100020000004088000000000018004500000000000000000000040000000006000000000101100200000000008000000000001100000000100010008000800040080800020000000000000010000008000081080080000000000000024000000000000080922000800010000000200000000000000004000002000802000800008000000000001000000000000000001000000100000000000000000204000000000000000004000000008000000000000200080000080000000030001004020000000000000020000000000001000000000000010000000000000040800088000000000000000000004000400000000010000020000000000000001000200480001000100000000000000000000800000000000040000080000000800000008100000000000000000000180418000010000000040000000000800100000000000020000002000000004000400000000010500010000002000080000008000000001000090000086204010000a0008080000000008020001010040024000000004000000000802a1014000010000200000000000080000120000000000000000000004200020000200004000000000010000000000400000000000000000003000002000400001000004000200040000044000000000008000000080000001000100800000000800000000020000001000020000000000000000004008100400000400000001200000002000a20010080800002200080000000402400000000000080000000018001000400000000000100000022010804000080000000000000000048000000000008000400000000000000040000000000000000000440100000002000200000000004000000000000000000000000000000000000000008000080800000000000000000000000000010000008020000000800410000100000180000080000050002000002002000200300000010042000218000000000000020002000001000400100000024080000200008800208000020000440020000000004004000000000000000000200a00000000000100000040104000000600000000001000010840000000000000000000004c000001001000000000000020000000000200020000018010800000004000100000100011100000080006000000001000000000002000100001000000000000000040040001000800000004800400000000002000000000200400000000000000000000010090000000200000200000000800000800004104000000000000000000100400000000108000001008800000000000200010000008000400000010000000000010000000004400000202000001000000000000400000000000000000000000000040000000000400000910000008001012100000000000400000000000000000000000001000002000000000001484000000000010000000000000000000001004000000000000000060000000000000008000000000000000100290000000000000820200080000000000000100000080000002000000000010000040000000000000000000000000000000000000001000200000000044100000000000a1000000000000000000000002000000000000000000010400200080002000000000000000000400000000000018000012000002000100000000600000400800000000080000000000800000000000000000000000800000000000000000000000000804000000000100002000010401000000004000000200000000100210000024000400000000000000040000000000000000000000040000840000010000000000021040000000000008000000000010000000000404000000800801000000000000200008000a00000000200000000080000100400100080000000001010000000001000001100000000000000020892000000000000700001000000040200000200000000000000400810008800000004000020020000400006180022000000000400000304800080002000900002080000100400000008100000000010006048006400000000000000000000080000000002000000003000800000000400600000000000000800010000000100000200000000000010000000000000020000000002008000000200000100100000200000000c000000000200802001000000000000000000000000800400000004000000010c0004400002000004000000000000008008010000004480a0000080000001000000080000000800000000000200100000000000010020040000100000000100000000040021004000010000000000000000008000000100000100400040001000000000810400020100800200000000000000020000000201000000100000000020000000080200000002800200004004000040102100000000000400012440000080000040000000000008000002300800001000000000001400000000400000020000800000004000000010000010000080006402000004000000010008008000000000000000000000000000040000800000002100000000000020400000402000000000000208000000400400000000000001100000000c002000000800000008000000020000000000900000000000000000002000000005001008002000000041020000000000000000000000000000020000001800000018000002000810000000400800040200040000008202000000000000004000080200000010000000000012000000004002000000400040000800800000010000001004000000000400000008000200000000000000000008000020000000010800000000030002000080000001000000010000000804000000400000080000000a62000000000000004000000040000000000080802000000100000000000000000000010800001200000004100000000000000010000000400000202000000000000800000000006000000000000088000000000000000004008000000000000100000000000000000000000000000000000000102000000000000000000100000000020000000000000000000200480800020000000000000000000080080000000420800000000000000800000000000000600040000000200000000020000000200020800000900004000000800010080002000080000400040400000001040000000000000010000000000000000000040080000020008800800000080000000000010000000000000000020000040000010004000100000004010020000000002100000200000080000002420008080004000000000000000000000000080000000081400000000000000000a000000000000000000100000200000001000002200080000000008000800000001000000004080000000000848200000000800040000000000082000000a00001000200005000000000000000000000000000000000000000002440001048000001c000002144002020000400000004000000000000100000000c40000000948000000010080000004000000000000004008100400200400000000000001080000000880200100040a200001000000800080000401002000005000000400001080000400004000000008002010000000000002800000400000000081140000000800000100000000000020101000048001000000000000000020400000000000000400000000000008200000000000000000000110008001000000000000010000400400000900000000002000410400000000081000000000080001000040002000000000000010000010000100020000000100000000000400000000100020100000000000000000000200000400000000000001200000220000000800000000000102000000000000000000000004000200000000000004000000000000000004001200000820004009000009000080000002000000000020010200000000000000480000000040043000000000000200020200000011000000080108200000040a100000000011400000000003000010000000030010000800400000001000000000402280000000000400820000000008010000000000020802003000004000000000020000400200800008000000000000000000000104200000016008100000100000000000102000004c0000000080000000000000000200080000180000800000080000100010000000000000000088400002002010000820000000021200000000008000000002000020000000000004000020100000000010000000004004440000000202208000200004000002000000100000000000010200000200000000100408800000002000100000000008000000020001000000000010000003000200000001080000000010088000000000000400000000000000000108800400000000001080020000000100000000000810000001000000000000000000014080800008040040003003080088002400000000000000800001004042000000000000008000101000001000088204000000000000800101104200008000000000800002000000000000400002000000080010000000000400000000401020200000000000000000008000000000201000200000008000020210000000000401901000000002100100000000000000000000000000000000000002000000c00010000000882080000000000400000000000000002002000000000200000040000120800004000020100100000000000004000000000000000002000000000004000000804000000000040002000020000000100000000000081000002000000020000008000004000401220000000000000008002008100000000000000000000002006000000010004009000800040001040040008000000004200000000004000000000000000800000000000012000000000000400000000000000000000000000010000000002000000000000000010000000141100000040002000000000000000000014080000000000000000000000100000001001000000000100004000260000000800000000000800040102000000800a4800000000000000000000004000000000000820000000000000000080000800000402000004000000000000000800008000000000000900000004000001020004000000000000404000000000000000440000080000000000000204000000000240000200000400000010000000000800000000000080000000000000000000000000000080000100000000000040000000000000000000000002000000000000004300080000000000003202000002400040000000020000008000008000000028002000000000000400100000410000000000000000220010000000044000000000000002008000000000000000000000100000000620008008000040800000000440002000800000000000000400400000000008300000200000800000000000800000010060c00004408000000010044080010000002010300008000006040000001001000000008000010022001000000000080000004008012800000000800018000000002001000000000401004000000100000000200000000000009000000040000020800100000004000000080000000500001600000004000445000000000000c0000000008002000000800000000481000000000000200000000000040002000000000100000000000000040000000000030100000000000020800000100004000000010000000600004000000000000000040000240000000000000002000040000020000002008000000000008000001020001601400000000400220810000000000080000180000030000000000020000200000006001040800000000100100000000000000001004000400000002040000000004000000000008400000000040002000000000008000000000000080002200220000000100000000000000000000000004001000480020054000090040002080020000000000000080200810008000004080000022000000080000188000000000811000030180000000000000800000800000000000000000000003000000000000000000008000000080000042010800000210000000200010000000004000000004020000000000010400000001142000000000000000001801800000080800002000000000000404000000008000400200200000000080100000008001000001800008200000000000000800040100040000000000400000000000080400000000000001000000008000200100000000000000004000004001000010000000000000000004200002c000020100400000000020000000408000008000040401000004000000000600000000000001000010000000200000000000200100000000000800000080006100490000000000000040000000090004008000000000002000001004000000000000000020002000040000010000000000004000000000000020000000000000000001000220800000006000000000100800000001000000300100080000200000004000008000000010000808000000000040000000000000002000000000000000000020000021080008000004000000000001000000000000000010004200000101000000004000000000000010100000002002000000000001100020000000000000000000000000080000000100400400000000080000000000000020000000000000000200000009000600000000100000000000000000020000000000004200800080000000000040002800000000200c0000000010080000000008000004000b00000100010000008000042200010000004050000000002000100000400000020001001000000000000200400000400000000100000000000010000100000000000008000004000000002002000200020002020000000008000008000000010860000000000040000000004000000000000004000000000600500000000100000000020000c00002000081000401008010000000001080000000000000000000000000000402000002010000000000000008000000002000000000100000000010000000001020000000001024004102010000800000080000000000000800020008002004000400000400100000000000030000000000080400100800002800000000000000000080000000000000211040000000040000000008008000000008000001000000000400000000020004000000809800510000008002010a400
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1284505599 4 lowWeights highWeights (1283981312+i) || R86RankSplit.branch 1284505599 5 lowWeights highWeights (1283981312+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
