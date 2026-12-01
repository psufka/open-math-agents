import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x20800000000140008000040008000000024000000000000800000000000002100002100000400000004c000001000000000000000000000000004000000000000000000000024000008000000090000000000112000042000201000000008000000000001010000000000000000000000000000000000000000000000000000000028000000010000000000000000000000000020000000000000000040000000000000080000100200000000000400000000000008000000000000010001000000000000000000000000041000000000000000000008080008000000000e004200000000000040000000000000000000000000100400800000200000000400000000080000200000000000090000100000408000000000001000000000000000000000010000004010004000000402060080080200100010000000011000000000000000002000000000000000000000000000000000000080110000000010080000000000008400000000004000200000000400008004080000000000000100000000000000010000002400001000000000000083000022100000080000090000000000800000000000800000010004002000090008000400010040000000000008000100080000000000000000000000400000080000000000004000000000000000000000002000000000000040002000000002000000000001000000000800000000000200000000000000000000400000000000000000000100000000000000000000004000000000000400200800000000001000000000001000000000000000001020000000820008010000100000000000004000000040000000000000000000001000004000000000020000100000000000480000000000000080000000004040040000004000000000004000c0004000080000400403000400000000000000400000000000000800000000000000400000000002040800000000400000200000c0000040008000002800120000100100020080000800000010000000800200000000000000000000000020000480002000000000002408000000000100000002008000000000000000000000000000000020000000000000000210000000000001001080000040900000000000000001040010000004000200000200004001800000000080000000000000000004000002011200000020100200100000004400002c000000808000000000000000000000040000000000000000001000004020000104000200200000010000010000002000000000000000010000002000200000000000002000001000400000000000000000800400000000000400000840000001000000000000104000000880000800000000000800000000000000400104000000000000010000004410000002000000080000001000000000000000200000000004028000000810000080001000000000000000000040000010000000000100000000100004012000000000001000000000020000000000000000080000080000000200000000020040000020000000040000000000000000000000010000000000801008000000008000000000000008000000000000000000002008000002400000020004000800000004290000001020002400400000000000000000802800000000104000000000000000200000200000008000000800000020000100000000008000000000000040104000404000000000000004000008000000000040880000041000008000000001000400000000000002000008000000000100000000120000201000080000000000020200000008004000000000200010008100000102002000000000400000020000080200040000009000010000000000000000000208020002000000000002000020000010800020080001102008014000000400000004000000000000000081880000008000000000000040000080000000000220000002020001000000000000000000000000081080000010000000000000000000000000000000400008000000000010000000000000000040000000000000090000002000000000080000000000000000000000003000000008004001000000010800000000000000004000000000000002000020010000000009000008000000400c00028000000004004000000001800001000000080100000000000000000000000202000210000000000000020005000080000000000000000000000002000000000001000010000010808000000000040802000000008000001001800002100006000000000000808000000010001000000000000000a4000000900200000000000400000400000080020081000000000000201040000000100000000000000400000060000004200000010020010000222000000000000080001000100010000000000004010050000000000000000080000000040080000000001100000000002020000008000008000000000001000001000000000000400001000000000002000000000000000000080000100100000000100000000000000000800000010008080000000000000000000010000000000000000100000000000000000002000000000040020000020008020000000000000000010c800000000001800008000000020401000000000000000000100020080480000000209040000000800040000000800000020000000000000000000000000000000000800000a000000000000000300008200080000c0000000100008000001000000000000000000000800000000000008402000010000000000000080000000200000000000000004000000800000000040200000000000000020000000200000000020000200000080000000100000000000000000000000001100000010000000000000000000000002000000000000000000000020000020000000000000005000000000000008002000000000004001000000000000080000000000000000000000000040080120000000000140000000020000000200000000000000000400000000000000000000040000040002010011200000000000000004000000000000008000000000400400000000020000100080000000080000000000080042000022040000000022000010000000000000000800001001000200080000080000000000000000008000000000000020000000010004000800000800841000000800000000000040000000080000000008000000408000020000400000104000000000000002000000000000000040000004000000000000010800001202502000010000000000000005000000002200100000000000000002000284400000000000a0000000008010000000000200900000000000800040000010040000010020000100000040000000020008000000000000040000000000000000000000000000000c000000090000800000100080000400000000000000010800004000000000000000060002000000040000008000000000000000000000401000000000000000006000000000000000200000000080002110000040000000000000080600104000200000000000008002000000000000000000000040000000000000014000001000400000200000000000000000000000000000000000000000818000800000000040002000000200000400000000000000000000000004800000000000180000000000020010000000200000000000810000000000000008000000000000010000000000000000008044000410004000000001000000000000600000408004000000000000001200824000204000044000000020000008000000000000000400000080028800010000000004000000000000000000010008000000000000110000200a0022000000208000000c002009000002000001040000400000000002200000000000000000000001000c0000000000400212400000880240201000000400020000401800000000800002c000600800000000000000000104000000408004001000004000000002000400000000008840000000001080800001000000000402000010010024048000000004001101800020000400000000000001000000800000200000200000000004040006002000000000000000000000000004000000000001030000002400080010000008001000000001000010008000000000000040003000200000000000100800800000a0010000000000000080200010000800000002000000000000000000080020000100000100010010000000000000100000000400000000000000000001000080001000000000000000800800000000040000000000000000000020000000000000000000000000000000000000000000000004000120008080000000000800400000000000000000000002000004002000080000000008000000000001800000400080408200020000002020000000010008000020010001400004400020080200000220000000800001101a001000000000000000000000000000400000300040020802000000000200000000800000001000000004000200420000000000801040000000108044000040000084801008080000000000000000104000001000000000000000000000000032400040080000000000100001000000820080080000002202000000000c00200000004000020000000000000000008100000200010100080000000400000000000001000000000020000400120000000000000200001000000000000000028000000010018000000004000040200000000008000020010000800000000004000401020000000000000000000000000100020000000000001080000040000004800080000800a00040000000080000000400000000040000000000000104000021200020140000000000000000000100000000000204000008000000000000104c40000100000000200000080000000000000000000000000000000000200000000000003000000000000000100000400000000000400400000000000000000010000000040000880000001000200000808200000000000000100000000000001000000040140004080080120204000000022000000800000000000040008000000020420000040001080600000110010000000010040000002000008000000000100080000000200010100000008800420402000100000000000000000000000200008004000000000080020002200000a0000000080100000000010000000000001000002000000000008000014000000000000000000000000000008000a0000000000000a02000000010042000000104800200020000080000000080040000000000000001000020000000000000000000008000000000000000000000000000000000010000000000000040000000000008000100000000000000000000000400000000000080000000000000010400000400010000000480000800000000062010000880000400000000000000008180000200040800000000001100000008800020000008060000000000004400000000000000020000000000000000208022000004000000000000080000000000000200000000000000000004a20000800000012000000000012008000000040000000000000100408000002000000020800000030000000000020000010000000008000000024020000000000102000000000040040000000108000100000000020008040000004000000000880000012001100000800000004000000400000800000000210004000000002000000000000800000002000000000000400001000008001240000400120000000020404010000000001000004000000200000000000400000000800002000000012420000000000000000000200000000000000000800002001000000100000004000000000080800000000000000000000000000400000000000000000010080000000008000000100000000400040000010000000000000220008004000000100020080000001004000000000000800001000000000000000000000000088400000002808000000000000000000020000000000800000000000000000000000000080000000410000000000040200000000000000000060000002000400080400020000000040000000044000000000000010000000200000000040440000000000120000100000020082400000080010000000008000020000000000000040200000000000001010008008000004000104400100800400010000010000002000000000000008000000000100000004000020000003000002000000000008000000000000000000080000000000020080200001000000800004020001020000000000000400000000000000000004000000000110000000008000000000000000080000000008000000040002000000400000000000000000000000041100040000000000000800001000108001000004080000080020808048000000000800020000020000040000000080000000000001010990000100000040000000000008040000000400000000000000000000004001000000000000000008000000000000000000000000002000000000c010000000000000000000010000000008000000400000001000000000000000400000010000000000000000000400200000000000000000000000040000000000000000000030048014808000000000001060000000000000104000010200000000201000000000000400000000000000000000000000400000000000001000080000000000001000020000000004000200000080008008000000000000000180000000200020000000000000000001000000000000000014000000000000000000000000800000000000000800000c0080000200800004800041002010000000000400000080000000000000000040c00000000090000000008100000b00000020000000000004000000002400000000000001000000000000200000000000000000000010000800000000008000000000010040000000400000020080800020080000000000600018000000000800000000000090000000014000000000000000080000040000000000000000001000008800001000100028002000000804000000000000008000000a0000000040000000000000122000000000020000000000000000040010020010000000040000000000000100800000000000200000100000080004000000100000100000000000000000040000002000004000000000000000024100000000000000000000000020000100108200080040000800010010000000000000840000008000008010000000000002000000400000400100009000001000208200000000000000400000000000000000000000000000000000010000200000000002080000000000000000000000000040100100000000000000008400200000000000000200000040000800000000000000000000000000008000000040001000001020002000080400401040020000000008000000010400020100200100000080080000020011000000000000000000000020000200000000800002000040000800000000108000800000022000000002084000000000080000080000008000000800081400000000420800000020004000000000000040000000000400000004280000000002408800000000001104000000000200000000800000004040000200200400100800000000020000000000000001040002000001000400000000002004024000000000800000000000000000000000000000000000000000000000010000004000000000000000060000000400000000100000200100000000800000000100000200000c0000000000000000000000000120000000020000000020001000100080000000400020000000080000800000000000400000200000000000000000000800000000100000020000040000000000004000000000000400000000000000000080000010004000200000100000050000000000800000000000000000000000000000000000000000000000002020000008010000000000000000000400000000800000000000000000000000008200000001000010002000000000000000000000000000120000000200000000002000000000000000000000000000000000006000100000010200000000000004400000000000000000000000000000000000000001001000000000200000000000000400081000000000000000002000010004400040000000000002000200004400020020000000008800400000000001000000000000000800040002080000000002000400000000000200000000000000000000400000240000401000000000050280000000000000001000000000000000800000000200001001800020800000000000100000000000000040008000000800000800000000004020002000000004800000000200000020200044400000000040000000210008800000200000048000000023000000004000000080a800000000000002000000000000000004200000000000000000080040000000000000080000000000000000000000000010002000100000000000004000000800000000100000100000000002100000008000000a00002010000084000001c002000000000000180000000000100000004000000000000810000104000002000000000000000000000200000010000800000000408400000000013040000000000201010002000000100000020000004000001000000000000100010600200020001000004002001004000000000000800080000000000000000000000000000002404000000000008000000000011000c0000000000000100000004000000200000000000000020020040000000080200400008400000000008000100000004000008000040000000000400000000000000044000000000000220002000004000014008000c100000030000020001000000000000000000000000000100004000100000400000000000000000000000080040000100000040020000000000002000810040000004000001000000000000000018000010000480080000040000800200208040800000000103000040000000000000800000100011400400000100200001000000401800200100080007000080608000c000000000000000000000000000000080002000100000000400014000000000000040000000000000000000000001000080000400404002600200000840048000000004001000000200000000800000400001000008001040000001000200000004000002000000001000000800000000800000a0010000000012020000020004240000020000008020000000020800000800000000000002000200000004000004000080000010000000000000000000000000840000000004000000000000000000800000000000000004000000000000000000004000000404000400000100040000000001000000000000000000000000800800000800080004200000000004000000000008000000000000000401802402000005001000000000204000000010000000010400a040000002000000000000400010400000080000000000034000000001001000000000004000000000100800000000000000800008002240040000020000010800004000000000000000000001000008008000104400000004800c0000000010808000000000000000000000400400000211001001000042000200201000120004000000d000000002400000020080000002100010200020000000040800000800008400004000000000000000000400000010000800000004400000000020011002005000000200008000000000001000000000000000000000000000000000000000800040000800000004000000400000000008080080000000000008000000000000000000400000000000000002000000000000080000004000000000000010080000000002090000002000200010000001800880200400000000000401001000000080020000080000000000000000000000000000400008000000000000000000000800000000204000000000004000040020000000004000000000000020000000408000000000000800000000000080000000000000000000080000000010000100800081000002000000000000000000020000000040000201000000183000000000020200000000000040000000000010000000000000000000000000400000000008080082010000400400000000000000800000000100800000200000006000004000000010008000000006040000000500001000000000000000010000001000000010100000100400000001800000000000000400000000000000000020208000000000000000000004002000000000000040010000000004080000200000000000000000100000040200002100001000010000000000000000080000010000000000000400000000010800000008800040000000020000200000804c00000000210000000000008800010020000104000000000010400000000000002000000000100008000000200140000000000800000000000100000000018021000000002000000404000000000040000020000000000000a100002000000000000000000000000000000000000420002000002001210000001000044100000000040800000000100000000409000000000000020001000000000000000102600000002000000000200008000000000804200000000100080000040800000000000000000800000000000000020010000020002140080000001108100000000120068204000000000400800020001000080000000000000200008000004040000000000002040010000000000000000002200001000a0400800000000001080040000000200200020000000006000000200000000000010000000000000040004000002000008000020000000000010001000008000000000000a20012000000004200008080000040001008000200000080000000808000040004080000000000000000020000200200900000022050000000800100200000000000020000000010000000000000440000000000008408000000004001000002900002a100008880000000000810040000000010002000020000040000000080000200440010000000089010000000000220000000000200180000220000000804000000000080000000000140000040100000000000000000000002080100000000000000000000000000000000080400000000010000000000000000000000220000000000100080000800001000000008010000000000020000000000024000000000040020000000000100000080006020000000020000000010000000000000040020000000008020000000000000000009020000800800000000000010002000060004800080000000000001000020000000000044000000000000440000400004002000e000000000000000000042000081000000000000020000000400000000040000100000000000200000200000000000000104001100000000000000180000000000000000002102000004000000000000004000000000000000000000000000000000000000000200200000080000000800000200000000000010000000000000000000010000004003040080000000000000044080000020010400000000000008000040500040020000000000004000000000001220000010000000000000004000000000000000402000000000010000800000400002010000000000000000100000000000004400000001000000408080000000008020000000040000048000002000000400008000000200000000020000820200100000100000000000004000004000000008000000008000000000000000024000000080000000000208000000010041000000000000010000000000000000000402000000000008000000000000002200000000001000080000000000008000000800006008000000000011000000000002044000000000000800000800000000000010000000c0000000000010010000000000000001000008000000000000000000000004401000000000000000004028800000000000202008000000080000800000048000000000000000408000000020040800200100000000101000000000000200000000000400110000000000020400000800000000000000004000000010000000000000000000080800001000000000002040020000800000080000000000010000000000202000000000000010000000000400000000008000000000040404001008000000000000000000000000000000c0400001000000002020008000400009080000800001010000000000000000000000002c00004000000000040000004000000000000000000104208002000900000000001000000000000000000000000000100000000200010000000000000000000000020000000000002000000000002000040200400000100044410200000000400000000200000000200801800000000000004000000002000800010040000000040000000000000200080004800300000000000102000000420000000000000080000000200018000000000002000004000100000001000000000000240001000000000020020880020000000000000000408008000100000020040c0000000008430601010401000040014080000000000008000000001000008000800200000000000208800000020000108000000000000000010000000000000000000000000000000000004400000000002000040000400800000000001006000000000000000000000080008421003000800000004000000000000c03000000000000008000000004000000000000010000000000002000000010000000000004000000000004004040102080000008000000000000000000120001001000000008000410001000000000001000000402000000000000000000000000004200a004000000100008000000020009000000000000000000000000120000000000000000000000004008000010000800100000000000000028000000000000000000000080000000000000804080230001000000200100000000040000000000020000000010000100000000340801800000008002008000400020402100000000100000000100000020000000021004000904000000011400200000000002846000000000010000000000808000002000002000000008000400001003000002000014000000000001800004000000000000000208400000080000800400020400300010000010000010000000404800000200000000080400800000000080100000000000200c010000001004000000000000000000010000002000082002000000204000020440000010000008004012000000000000000008008000001000000200000001004800000000000000002004001000000000000000020000000000000800420000000002001000200200c00200000000002000000000005400000000042000100100000004000000000000000000008000000002001000200000008000000000001100000000000000002000080000080040000000802400000001000400000002000028400010000000000000010060010000000000000004102000000000c01000022000000000850001000100000000000000000010000000000400010080000008000000000000800008000000000000404080000010200000000080000800004000000102000000000000000000000000018410010004002020000000000004000000080400080000000004000000c080000000810000201000000400848010004000008002400000000020002800000000000000001040000000000000002000000000000002000001000000000000004000840000080800006000001000000400008000400000000000000000000000000000000080000000100000000000000000001400010800000000040000000000000004000000004000000000400800000040000008000000080000020000010000000000001000000000000001000001000900000000002100000000200000000800000000000000000020000000000000000001000000000100004c0000010000080000000101000000000000004000000000000808000000000800420000000000004000000000000400001000000000000010020000000000004000000000000000000000000000000000010000000000000000000000000000000002000100000000000800000020000000000000000240010000000000000000100002000020040000040004000006000000200000000000001000000000008000000000500000008000000000000004000000000000000000000000000080000000000000000000000000400010000000002040000080000000010004400000400000000000110000000008004010000000000200810000000100000000004204000000002000004800900021202090080400002042000001000000000000200000000000400000000801000100001800004004000000000a000000000000000000010000004000001002402000000000000000020000000000000609000000000000001080000000000000000008000002800080280000800000000210000000000000000200000000020000000000008180000002000840400000000008280000000000000000000000050000080000001000000000008004000010000000801008800090000040000080000000100000004000000000080120000000000004800001000000000400081000000000000800000000e10000800001000001000000000000000000000000000010800000100102008000001000000000000004010800000000000090000020c004000000000004000008000000800400000060800001800100080100000000000001400000000800080000000000000000002000000000500000000004000800000018000002000020000000480080000100000000000000000002040000000120000001000010000040000000000000000000000001009000000000200004000000200000a00000000000000020000000000000400000000100008000040202c00000000400280008200000040000000000204800000040000020008000000080080000010000010000000000000010000000020000000000000080002000240010000000200000000000041120009000040000000100000001000000010024004000000000000800000000000000100000040300000100082020200001000800200000000000020000000004000000000000d180000400004000402000280880000000100000004002000c0004000000008008000812810000000000400004000000000000000040400008000001104000000008020010000000024002000000084000000000000200000000c008000002008000200008000000000000400000000004001000000000000200020000000000000000000100000000000000000000100000000210000000000000000000000200040000044000082008020004000000000000000000000800000080000004000000000000800000200000000000000000000010010020002000000000000000000404000000000001000004000000208000000000000030008000000004000000000000000000000010003002002002000000010000004000000000000000000028000000004400400000011013000000000024020000080008c080200108000080004000400200000000080000000000010024002020100040004104084000000010010000020002000000000008004808000000020000000140204000000008000004200000028000000020004000000000000010020000000002000000001000020000000000040100000000000000000000000001000000000000a000010000000020100000000004000800000042000000800100100000800000000000000000404000000000000000100000400908020000800003000000000040400080000000000002120000000000020000000000000000000000000800020000000000000000000000000000000000000000010000000000080200000000000000000000000040000000000000000000000000000004020000000000000000000000000018208000000000000000800000000400000000040000000000040200020000000000000000000c0000000000100300000200002020400000000004000000000800000000000000004000000200001800000200000000400001800001000000100000000000000000000000100000008000000000000000000000000000400000000000000000004100000000000000000000000000048000000001000000100000100000000004000000002200001000000000000000000000008000000200000000000000000004000000800000000000002000000000400401040800000080000004008000001002000004020000100000400000000000000000002000000000000000000000000000000000000000000000008020000000000000000000000004080000000030800000000140000000000062000000200000000100000000010000000020000001008000400000000000000000000400281000000000000000018000000004000141000001040008000000000000000100480400048000008000001000040000000208000000000000000004040400002008002081000000000020000000080000000000000000000000800100c00000000004000000000000802000000000000000210000010000000004000000002001000000000000800000002000002000000801000020000000000000100000080000000000000001000001000000104002004000000900000800000000000000000000000010000408000020000000000000000000000008000000000000040080000110040300000800000000020000000000080204000000000000000001000000000000800000000000000000000000000000000000000000000000000100000200000000000000000000000100000000090000028000000000000000000000100008000020000400008000020002000000000000000800220000000002000000010200000000000840000001000008000001000010000000004000040008400000008000400000400000000000000000000000000000000000000000000000000000040020400000400010000008000000080000000000000800000000080006000000001000002000000040001100000000000000000000c000400000000000043000040000000200024000000000004000000002000000000000028000000000001800000000000000000000000000000005000000000200800000008001000400000800000004000000000000000200000000000000000000000000010000000000010000000400000000000000000000008000000000000800000400000908000000020000000420010010000000800000000460000001000000000008000800000000000000000000002000200810000000000c00000040000402000000800000400000001000000008a00080000010000000004000000000000000000000000000000000401000000000000000080000000000000000000100000000000000100000000000000000000010000000000000408000000001080000000040000000000008000200000000080000000000200000402000020000000000000000000040000000000000000000000500000000000000c00008000000080000000040000000100000000000a80200000000000800000000100100000000000000200000000002040000000000000240010210040000001000000000000000000010020000000000000000000000000800082800000100000041000000000040000000000000000000000040000000000000200000800000200000000480200000000000400000000000000000000120000100002010400000008000080400000000000400000000000080000100008000008000000000002024000040000024000002000400000000401000000000000080000000000000200000000000002002000000000000000000004000000000000000000800002240000000000000010000000000000000000000000080002004000000000000400020000002000000000110000020000000800000000004020000801020000000808200200000000000000000008400800000000001000000005000200000980000020001000001001000000600002000100001000020800410300000002000000000000400000000002800000080000010001000000000000000008000000000000400000008880400000000000000000000800000000000400000000020200010000204000800000020000100000400000001000000000000000808000001000040000000000000000004000001800000040000000000000100000000000000000000100002000000020000200010008000000000000000000000000000000010000000040000000000000000000400000000000000000000000000000000000000000400000000000040000000008000000000000102400000000010080000000000000000000100000000402060000000000001000000000001020000000020200000000004000080001000000000000000000000000000000000010008004000002040000000000008000000000001000000002008000000c00000080000000100000000000000000000000040100041000000000000004020000201200800000000800081040000020001000000000080000000000010440000884000000000004011000000000010100000000012000002020000000000000000200080000000021000088000000000001800000002012004000000000004000000200090400000000000040002000000008000000010000000000800000004000000008000800000000000000000010000000080000000000400000200000000000000008000020000040000004000400000000000100200400000000000000000000000002086000000000000000010000e020000000000000000000000100000000100000080000000000000404000000100000000000080040020000400020000000000002000000000800044004001000800000001000000800080020000040800000004000002000400a000000002000000008000000000000000000000004c0000040000000040000800000000000800000000080000000010200000000028000100000000090000010000010000000001000000000000000000024000080014000010400a000400420001600802000000000000000000000000000100000000020000000100002000200000000000000000000000000000020000000000000000188010000000000201000000080040000800000000080000400000000000000000000001010808000080000000000000000000000008000010000800000000000108401000000000020000000000004000000001000000000000800000000001000010020004000002000000000000000000000000400000000000002000001004800000000020000060002001000002002000000000000000000010000004000800003002000200000400000000040000000080018000000000002000000000000008200000200001000000000800000000000100000000004000000080000000800020000000880000000000000000002400004000000000000800000000000000000c00000000000000000000100000000020000000002040010008400080000000000000000008000010000000200000000000100000000000000000000008008020000000040000000000124000008000010000000000001018000000000000008000000080000010000400022100840000000000808000c0000000201000020010040000000100200000000000000000001000000000801000801000000000002000000000100400040000200008000400002002000000020000000000000000000000000000000000000002002000000000010000000400000080080000000008200000000002000000004000080000000000000000104020000001040000200200002404000000000000800000001000000000044000000000004010000400600400000000000000000000001000080004000800000000010000000400000020100000000400000000000000000800400000000000809000000000000208000020000008000000010000000020000000000000001000000008020100100000000001000002000000040000000000000000200000020000000102000000080000000000000000000000000000000080000010000000000000040000000110408000200000000000000002002040800000010001020020000000000000020000000000000801805000000000080004000000200000800000000000000000030000011000080000002002001080000000100000000000200001004000010000000000000000000000000004000000000000002000000000000800000000020000004000100010000080000003020010000000000000000800000000404000040000000000104008000008000001010000010000010000000000000000000000000002000000040000018000000000001042000000000000000002000000020008009001001000020001000000000000002800600100000010000000000000020000008100040020000000844000000204000000000000804000000000100000400000000000000020000080040000080000000002010000008000048000001000001000008200000000100020000080080000880800010200008000001000080004000000000000010000010000802001001004100100000100000400000000002081000002000008000000000000820020000000006010400000000400000000000004000000000004002100010000080000080040100080000009000000001000040400000000000000000000004200000020280000000000000000000000210000000000000800000000000100000104000000000000400800080000080000000000000020000008000000080000080000010000040000002000000002000000000000200000000000020a000000010402402000000000010400000400000080000000000000000000000000000000002000000000000020002000000001120000000010000000510000000000000000000000040800401000000004010800802008000000001000100000000000000000000280004108100000000000004000000000800002000008008002000000000900080280000800000200200000000040040000400000000000000000008008000800400000000000001000000000800300000000000201804080000000100000000000100001000020000008002000000000000000000000000000000000000000000000010000000220021040000000010008180000004200000000800000000000000002000000002400000010004000002002000220002001800000000100000000000000000400000000408800000000000080000400000400000801440000000000000000000200000020000000800000000000500000000000000000000020002400000000100000400020000400000800000000005020000000000000000080000040000000002020000000000040000010000001020000000004000000010000c000000000040000000000000000400020000004000004001000000000000000000000000000000200400800800080000004000000800010000000002000208000001400000000000000000000008002000000000000040100400000000000000000102000000000000000000000040000000020000000000800180120004000012000022000080000000400000000010040000020010000000040000000000000000084000000000800000100400024010000010000400040200000188008000000000000001002000200000008000000000000010004006001000000480200000000000000200000201000000001c001090000000004000200009020080040000004000000000000a004000000000000000050000000000040010400020001000001000001400000000000004100018000000800000820000200000004484000000000000000000000000000000200100000000410000000000040000080000010110000000002020000240000000100000000000000000000000000000000084004009000000040800000080000000001000010000000000000000202000004000000008000011000001000002000120000080000000000100000000008020400000080000080024c00000000000208000000000120000000080020000000200000000002000084000000008048000000009000002000200000000000080000000020000000000000000000800401000000100000000020000000000010000000010000000800000000200000000800200800000002000100000040000002000000000000000000002020910000000000201000000100000004040000200222800420020020040200000100000000000004090000008000000000000000200010100000000800050e0000010000c000000000000000400000000100000000000000000000000000000000000000000a000000000800080000000040000000000040000000002000000000024100000000000010000000200082000000000000000000000800800000080002000000000200400000000040000008000108000000000000000000005000000000000200040000000000800000000003000000001000100000400080000008000020000008000000000000000000000100080000000040000004000000200000400000080008080000000000000040000000000000100000000008020000001002000000000000800200200010014000000000000020092400000000010000000000000002400000100000000000002801010090000000000008001800000000003000000000400014002002000000800200a0004000040080000000000000000200000000000000100000000008408402000000000080000000010000100000800001000400000000008084000000040000010000020002402020410002000000010000000000000004000000000000600000000000020000002000000400000000000000000100040000000220000400800000800000000200100000000080000000000000400000000020000080000000000000008000000000010000a000200000000000800000000001400000000800400000000000000406000000000000010000000000002400000100000010000002800000010001006000080000000400000820000000010000100040010000000400000001008008008401201400000000001800000000000000010000001000000000000200000800000a2001000440100000000000020000000000000000000010013400000180040200000008008000000000003000000000000400000000200000040000004804000100000b00400020000000000000000000049002000200000400000000100000100000000000002400000800000080000000000100400420004000004200000400000000000080040000000000000000000800002000100000000010300000000000000800000800000100000000400000020000001020000000800200010100002000001000000000204000080000000000000000000000000000080000004000000201000000000042000000000000000000000000010000800000000400000000020001000000000000080000004000000002084800400000000000000000000040000000000820000000008000080000000000000022000000000000000000000000441000000000001040000000000200100c0000000002000000000100000088000020000000201000000000048000001000000040000000000000002000002000000000001000000000000000000000000000000000000000000000000000008000a0000000000400202000010000040000000004000220000000008000000000000000000000000002000300002002000000000080000010008000000000001080000000000000000000000109000000200200000000008040000200020040000400000000200000080240000000040000000000000800008401000100401100000100400000020000420000000080480200120010000000000000000000000400000000000000000000000000008000000000000000100080000000000000000100000004400401000000000000000000200000042000000000000100c4002000082000000000400000a0000080002000000000601000800000440100000800000000000000000000800000000000080100800020100020002000000000080400000000010000080401080000000000010000000200400040000000000008000240000800000000020080000000000000008000800010400800002020000002640000000400000000080000000000400000001000000080100400000000000000000010100008000000000000000002020000000000000000000000021001086000000000001000000080000012000000000000040000000010008200010200000000000000000000000000000000000020020000000000000000100000000004000440020400008081000000144000000000000000008010000000000000001000004000020080000040020000000000004100000000004000040001100000000010404080000000040000200000c08000000000000000001000008004400002800002000000008000200000401800000000001000000420000000300002001000000040112001000002000000000000800000080080002000020000000400000010004000000000000000000000000000000200040000800020000000000200000000000040000000000004020009000000000000000000000010000008000000000000800000200000400000000000000500100400000020004000100081000410000001000013000000100010200000420020000000002000000002a000008020000000000002004000000100000000000008104088000001008000200000004000000240000800004001000000100002000200000000008000000000001000000000202040000000000000003000000000004040000010000000000008000100000000000000400004000080080000180000200000000004005200100000000010000002000002002008000010000000000001000100400020000000000002000400000120000000000000000000000000000001000008100000000005200000000000000800000000200100000000000000000000040000002001002840000048040000000001000000000000000a0000022000000000000008400000802001000000000008000040804041200000000000100000000000020000000000400000000808000002000020020010008000004000001000010000b0000000001000000000000000001008000000008200000000000000800000000000000000000000040000000010000020000000008000000000000000004000040000000000001000400000210000080000000000000000001800000000000002000800000000000080000000000080000000000000000004000000000000000000000000420000002800000000000000000000000000000001000000000402000004000800021000000900010000001040000000000200000000000000000201000000000600000200000000000000000000044020000001020004100004000000000c001000400000800184040000080000800000000001004000000000000010080800008000054000000000000100000010008020000000020000000020000004000408400080010000020000002000404000210000100000080200000040000004004000000108000020000020000000004000000200009000080000000000008000400000000000000040000000000040000000000000004004000000200000000008000000000000000000000000008004000000000000000001000000004000000008000010002000000002020000040000001000000000000000000000000000000000000000000000000000002001100800000000002000000010000000c000000001000001000080000000100000000000000000000000000000008020c0000000000000004000000400000000120010040000000000080000000a100000000000004000040001000a0000000200000000004000100000400100002000000000000000000000000000080002020000000000400000000004400000000000000000001000004000000000000000020100800000400001000000000400000000000080000000000000101000008000000000000080000040000004000000000000000000000080000000000000200000040000848000000100010000400020000404000900000000000a00000000000400020000000001002080000000220000000000000000000000000000000000000400000000400000000000000004000000004002200008000000000000200000000080080800005000000100800000010000000000000000010000000001000000000080080000204400000000000000020000000000000020000400003000020000000000000000000000100000000800000008000000008008140000020000004000000000000000000000000000000080040000400000800000000000000000000000000004000000012000080000000000040000000010000410000000000000000400000000400040000008000600100000000000020000800000000000200001000000000800000000600920008000000000000100000000000000800000000000002020000201010000000000000000000000000000000019000004000000004000000080000800000020000000000000040000000002002000000000000008000000020001000000000000000000000200000000002000000000000000040000000000000000000000000010008000000000000900100000000000000000000000060000001800002480000000006000800000000000022200040000000000002040800000000002002000008000000400000000000000020000000000000000000000000000000000000000010000000000001000000000000000004001000010210000000000000400040a0000200040400021880040000200000000020010000000024000000010040000000800040040000000008000100800800001020000000000000040000000000000000500800020000010400000000000000002000000000080000000000001440000010020200000800000000000000010000000100000800000000800000400000100000000000002000000008000000000200224000005000004000000000400020000000000200000100000000001000000200001000000000000000000000000000000000020000400000000200a00008040000000000448000010000120000000004000000000000100000000000000400000000000080000000000000004004000000000001000020000000000000002200000000808000800200000000000000000000000000000000000080000000000000004000000045000000000000000400000000000020000000000810000000020000000000040000000402010000008000020004000000400000000000001000000000102a000000000200000000000002000040080224000000000000300000001800000100000010000010000000000000000008000000000420000000000000040000008000000040001020000000000004000000000405000000001000005000000044000000000020a10000000080400000000000000800050004000000002000040000800c00000040140081000000000100000000008120080008000120000000000000080000400200010100000000190000000000010200080080000004000210200000000040000001000000200000020000000000000000000000000000c00000000000000000300000002000001400200800400200000080040000020c000000000000000000810000040000200000060010000040000002000000800000000000000000000000010000008000000000020000000000000080000000004010000000001000000000001000004000000000000000000804000080000000000000840000100000002000000000004400082000400000100008001000000100000200000000000020080000000000000000000000800001000000000001000000008000000000000200000000000000000000000000000000000000000000000000000000000000000008004000000000000000000000040020080010800040000020000200000000400000000000040000080002000000000000010040024000000000000000001800000000000000400000000000000000000000010000000000000000080040000000000000004000002000020000000000040000010008000000000000000080000000400004000000000000001000400808004008000000020010002200206012000008040600000100000000000000c00000000000000000600000080000000000100200000000000400000000004080000000000008000000000000804000600010000001001000080000000000000000080040100000000002000000800000000000a0280000000000000010000000048000001011180028000100000404000000000084000000000000000000000000008000000000000020000000000004000000800000000000000000000400020000400000200080004000000000000400000000000002000000080000000000000000000100000000000000000404000040000000c0004000000008000410000000000002001000020001000000008000000000400000100480000000000000000000000000000000000400000000004024030000000004000000008000008240000000000000000000004c000000000000000000000010000000800000000000000001800000020000000000000080000000008010000004000120004000000c04000004000003400200000000600004000001000410100000040000001000000000001004000001000000000000000001444000000000000100010000000000200000000000000801000000000800000080000002021000044000400100000000000020400100000000082000400000000088081000000000000000000000000000000c0000000000020102000000005400800400000010000400100000000020000000000000880200000000010200000000000140000000080002000000110080000000100080000000000400000000020080000000000400000080000000000000240200010008040000000000000000000000000400020000000080000008008000840800000000200000000000000000200000200100000800000000000100080000000000000000042000000000000100000000000020000000002000000000040012000100000024000000080000000200010000100000000040000000024004000000100000000000000002004000000008000000000000000000008000000000000000000000000000000000000400000000004200000010000000000000000102000000000000000000008000000000000000080400000000000000000100000000001000004000200000000080000000000000000400000000000040000000808000010000002000000004000400000020011c0000000000100000200000008000000010000010000800000000100000100000a0008000000000000020000000040004000000000000010001000000000200000000000800000000000000000080000200020000000040000010000010000000000102008000000000080001000900000000020000000000000080000008000010008000000000000002000200000000000000000000000100000000000000000000000000000000080000800000100001011000800008000000080000000000040000040000008100008000000000008003000000004000000000000000002000000000000010000000000000004080000000400000000040000000800000010020000800000010000000080000000080041000000000000000000000000000000008200400000000000000000000000000000210100000080000080100000000010800000000000001200008000020012000004020000000000000000000000000200000001020000000040000000000010000000004020040004000008108000000000000400000840100080000000000000000000000000010000000000000001000008000000400000040000400200002000000000000000000000000000180010000080004080000000a0000100000020000000400000000000080000000000000840000200000001000000800000000000000081000000040000000002040000000000000000000000010410000000000040000400000000000000004000000000000000048000008400000000000020100000000104000000c02000800000008000008000000004000000080000000000000000040000000000400500108000000800010000000020100010000020000001000000000400001100000000000048004000010000220000000000004002000000000000080000000020000200000000440040000004000100000004804000100000000000000400000000000000000180400000000000040000000080040000000000400200000000084000000000008100000010000000000000080080042020000000000010000000000000000000008000010000000060000000000004100200000084020000000000000000000000200000000000400000000800040010000000000000000020000000000000000000220001000040000000000000000481000000000000020028000801000800000000000000000000020000080000010000010000000000000400000040100c0020000000004080000000000800000000000200000000000000000140000a002004000000020010000000400000000000000200820401000000004000000000041010000000000382000020000000800141000004900000000a0002000000000000010000000000000080000000005000000000000000000000000000400000000000000000100000000000040001000040400000000000000002000000000000000800000000002000000000000040001000010020000000000000002000000008240000040000000000000000000000000000000400000000000000000000000000000000000002000000000000000000200001000000000802000000400100200200000000000000200004000000000200000000810000000000000000200000000000000040000000004000000000808000000000000000000000800000000000000010000004000000000000000200000000000011000004002000000100800000000000000100000010440000000000000010080000000000000400000000000401080000000000200000040000400000000000000080000000000000c00040002000020000100000000204c20000000000000000022000000802000000008000500000000000004010000000000000000000080000000000000000080011080000008000000040000000800000004002000000204000000400000000000000000020100000000800000000000000000000000000000000000000000000210080900080400000208000001028040020000200000000000000c000000000000000040004040010800000000000102000000000000000000000000000000000200020800000000000082000000000010000800000000001000000008000000800001000000000000000200001000004100000000400000040000000000080000000100000000000000000000000001000000020000000000000000000000000000000000000000000010000002000008240000020000100041000001000800004000001000400000400000000000000000040000000000000000000000400102000000008000000000000000000000000000080001000000000000000000004800000000000000000000084000000100000000000000000000000000040100080000100000000002301000000800000000000000000080080000000000000000000000000000008000400000000000002040022100000000400000020000000000000000000000800000000000000100001000000000210040100000000000010008000010800000000000000000040000000000000000020000040000408000040000001000000020000020081080400000180000010200018000000000102001800000060001100000000000000000004000000004000400000000010140000000002140000401080000021000000c0000000020800000000000080000000000010000010010011000000020000000880080300000000080000000000000820000000004000010060000008000000000000000004000900000000000000000802040021000000408000000080001000000000080000400001000201040000000840000000000002000000000000408000000000000000040000002000000000001000000000000000000000000000000000000000000000000000000000008000000000000000480000000000000000000000000002000000000000000400000008040000000000004000040018000000000000000000000001004000000000008800000000080000000000010200000000000000100000000000000001400080000000003808000000000208000080000000008000100080000000420000800201022004800000004200100000000c0100000010000000000000000000400000000000800000020000100282002020000000120000040208008000000090008000000040000004401000020000081004000000000000c00000000000400000020000002001008094000000000010040202000000208000000000050000000000180000000100000000000000010040000000000000000000004088000800000000010820802000000000200001000004001000000004000000000000000000000001014040200000004000000000000800000000400000000000000000000000000000000002000000000000000000800000000000180000000000020008000000042000004000000000000000004000000100000001000000001300800000000000000040000080000000200200000000088800000180000002020000000000400001000440200000040000040000000604014008000000000400100000000000008000000000400001000000000000000100000004008004000000000024000000a00008050020052000802002000000000800400000040000000000008300028002000000400000000100080000000000000000000000204000008004000000000000110008080060002000000200101000004042020000000000408011000000001000000000000000000008001000000000080000000100000800020000000002000000000000400000080000000040000000001000100004400000020000008020000000100000000200000000000000000000000000001000400001000000140000000100000004000000000000012000000000800000100000002080000000042400220004020200040002040000000002002010000000000000040000000000028400002000024800000000000000040000000000020020100000000004004000000000010010000000018000002008000000408040000c00000400000000044000004000040000000002000000000400000001000010000800040020000000040000010040000000000000000000000000000008500400012000001080400000000200000000000000000000008004000040000000100000000000008001000000100000000000000000000000000000010000000000040000000000000018200000000000000000000000008000010000000000000000082008000000000000000001008400000001000000040000202000000000000200000000000000000000800000002080000800004080000082000000808024004000000000000000000002000000000000000828000000000000000000812080000001000080002000000000000000000000008000000000000004000000000000000800000000000000000000010002000000000000000000000000200000000000000080080000400801000000020002000020004200000000000000000000008000208000000000400088000802000000000800020001000000000000000100000000000200400000400000884000081000522000000200000000000010024000000200000000080000020004020000000000000000000020400000000000010000000002000010000000000000040006000010008000000000000000500000004800000000000000000100100000800000000000020008000a08000040100002800000000020108000000010010080024011088000400000040100001000108100000200001000000000000010100800000000000002020010000001400000000000000000000800000000010000008000000000800000000000000000000000000000000000000000400000000080020000000008004000000000000000000014040000000000000000004000000000000000010000020000020048001000000000100000041000000000020010061000040000000000000000020000040000000000040004000000000000000000000000000000008010000000400000040000000800048000000000000000000000100044000000080000010000008000802009010000000400050000000000000000000000001000000004000100000000010000002028002000000000080000000000010004000000000010010004100402000080010000040000002000000000000000000000000000000000900000800048061000000001000000000000044000000000000120000000000000000000400020000200000000000008800000000000000c11000000000000001000000000000000000190000000000009000004000000200200000000000000000000008000000000200000080000200000000040100000202000006000000010040022800100080000000200400000010000480000000010000200000008004001000000000400000000000000000000000001000000000080008000048000000000080000080000000000000000120000000000004000000000040000000000004000001000800000000000000100000000000000000040002000000000000000000000000000008000000000400000000000024000000000000800000000000000040022000800000000000004400000002000000040032000000000000208002000000000000000000400000000000800000900000004000000000000020000000000000008200000100000000c00000000000900000000200100800200000000000010000000000102000000000000000000900000000440010040002000000000200400001100000000000000004280000400000000200000000000040000000000000000200000000400000000080008000000000010000000000000000200000080000c00040000000000000010000020010800080000000000000100040000000000000100000000200020080010004800000000000000080000000020002200040000000140000040002800800000001a01001000000000000000000040000080040000000000000100000000000000000000000000000000000000000028810000400000080000084004000200004000000040000000000800000002000000000000000000000000400200000000000200000008000004000000500000000000400040200000000000000001000000400080000000140000009200000000000440000800200000000001040000010040000000000000000400000010000008400100000000000000402000000800080080000000002000000000000000001000100000000000010000000000040000000400060100000000000022000000008010001000001048002000000200002000000000000001110400000010000800020000000000000800000000000000000000000000800000000080000004000000000000000040000004000000000000800000000010000000220800000000000000a00000400000000000001080040000100000801000000000000000000400000400000a010080000000002008002000001000800000000000000010000001001000040000000404010100000000800020000200000000000000000000000080000000000001000000000000000080000010000000000000008010040000000000008100000000000020010000000000000002100001000000001000000000000000800000000000000000000100001000000000000004000000000000800020000000000020000008000000004400400000040000000824000000000000000104010020000000000040000000000008000400002000002000000018000840002001000000000000000000000000808000000000000000002000000a000000000001000000000000401000080002084000000001000000800000040000000008000000004000400100000082400000000800020000000003008000400000c00000000200000000010000800000012000100000020840000000080002000000001e0040000480000000000000000000000000102000000000020000000000000020008009000000000000002000000000001000800000000100000000100000020000000000000000000000000800080000000000000000400000800002204000000000000000010000000400000000000000000000000000080000000010000000000008000040080000020000000000004800000000401001800000400000000000020202000800c000000004000400000000001000000080000000000200000800000000000800000000000000000004000100000000000000802000000200080000000000000000000000000002000000100010000010000080000000000000000082000000000000000002000000000003001000000000000000000000100008000800000000001100000200004004000010800000800004000022000010000000000020010000100000010000002c0000000008009000000000000400001040000000000000080004800221000000000000100000000000200000000000000800000400200100000400000000000000000000000000080000000200000000020080000000010000400001100000000000000080000800000020000000040000000080401100000000080120000000800000000000800000000001000000000000000000000000000000000000000000000000000000000000200000000000000000000000000040000000000000000000040000000000000000400010000000040000000008000200000000c10020000000000000080000000000011000000001000400100020200000004000020000000020000000020000000000000000800000000000000004000000800000000000000000004000000000004000000002413000001002000010082000000000004000000040400000000000000008000040000001000000100000020000080000000000000002000000000000000120080001008000001000000040000200000000100000011000130000000000000000000080000002000000000000000000026000000000400001000010080000000000000000004000000000004011000000000000044000008000008800000020000000000004000000000000000000000000100004080004000000000008105002001000000010000000000000800010000002000000000000400012000000000002009000000000019400000000000001000000400000200000001002408000000600000000040000000000040000000000000000040400804001000000100000000000000400000040000000040080000000000000001000400000048000040040000000000000800200890000000040010002002000000000100002000800800000100040008000000000001000400000000000000002090000004000008080000010100000201000020000040200000001200000000000100400400800000000000000000004000000011000002000100000000000000000000000000000100001000004000000000000000000800000000100000000000000000000000000000000002000080000000000000100100000000000000000a000020400000000008000200020008000000002046000020000080000000000000000000000000000000000000400100000000000100000000008000000000000800000000000000000200000008004000800000000000100400000c100000000020800800000000000040000000000000800400024000080400101002200040000000000000000000000000002400000000000001400080000000210000200000002011c40800000400000000208200001200000000000000800000000000100000000010000008082000800000000000800c00022000000000000000000000060400000000002000000000000000000000002000000000000000000000200000000200000808000000000100000000000000000000000000000000800108000000000000000000000010000000002000000000002000000000008000000400004402800000000020000000004000000014000000000000000800000000000c080000000000000000020000000100800010000000004000200000000010040001000002400001000100000004000000000000010004001000000000000080000020000000011009080024000000000000020040000080000900000000010000200000000040000000080008000080000000800000000000000000000500840000000040400080000000180000000400008000004000000000000000080000040000010280009180001000000000600005000001040080000000200000008000200020800000000000400200000000000000880000000000100000000000800000000040000200000000100800040008020000000020040000000000000000200000021000000080000000000010c022010000000400008000100000010000100000840008000c022000000000800000100000000000000000000000010000000000004000000000000010000000000002000000000000000000004080000000010000001000000000000008002000000000100000000100008000000000200000001000004000000008020000000000080100000000040200110000200000008008000000200012000080000008040000000020008000000000080004008000018004000000000000000000000000002000010000200000200009000001000000000000000000080412210000000040000000800004000000000000008040000000080000200000000000000802800080000100000000000000000000000000000000401000000000000402000000000001800000000400204000080000000001000008400000000000000000000000000000000000000040200001040000100300010000022100c00000000004120008020000000180004800000000400002040000080000400008008000400000000002000000000000001000004080000000000000400000200000300001000000010002000200008000000000000000100000000000000000008000000000000000000481000800000000800000100000004010000000000000000000400000000000100000000200002000000000084000000400000000020002200080000080200400000000200000000000040000080000001000000000000000000200008008000100020000010080000400000000000000080000001002000020201000000002010808000000000000020008002000005001820080400000002000020000000400000008000000000000040000100000080002038000000000000000000000000200000000000000402004000010004010000000000000040000004000008010480c0000000000010200000000000080a000400800001000080000100040200000020000140802000801030106020000400000810000001000006000008200000000000000200400004020000004000000000000000002000000000201008000000080001000000000000000010000000000000000200000000000040000000000000000400c000020008000004800000001000000000000004020440000000800001010400000080120000000000004200040000000000000000000000000050000000000003004002000000000000000000000040010000000000100000000000000020020000000000000000000080200000001400060000000000000000001000020000000000000800000000008000004000000004000000040000000080000000000000001000000004000000840000010000000000003200000000400000000000010000000000000400002000040001000000480000200000080000000000400000000010008100400000000000000040000000000000100000000408020000004004002000000000010000000000002000000000040002000000000480000000000400000004800020000000000000000000000000000004200001000000001800000000000b0000004009010000800000000800000000200000000000000012000000000000000000000000010004006000000000000000000c00000000000004000040000000000000101000000000000000400000001000000000000000010000000040000000000000000000000000000001000000000000000100000000000000000000000820000000240000000001000000000000010000800010000100010000000000000020280000000000040000020000001020002000080000000000000203002000800048000000000000000000100001000008020000004040000000000800000000000000000100080008000000000000c21000000020000200020000000040005000000401000000180080200000000008000000080000000000800102000010200000008040000000001000100800000000020000414002000000001000000000008600000000000000000020000000040000011020080000884204400480100000800000000400a0200040000000000000000800000100200000000008000400010000802002000080100080000000100000000000000008001000000004080020210002000000000004000000000400000000010000000000000000000000000010000000000000000001000002020000000100000000a40200000000000000200000000000402000000008000000440000000020000000000000000000000c00000201000000000000804020010000501004880000010008010000200000002a00000840000002040100000000504000008000a400000000400080000000000002000000000800000000000000000004010000004201010080080000802000000400900000000000800000000040002010100000000401000800000000040000000020800008000008000001008008210000200020020081000a040000100000000040000180200000100000000041020000000000200400000000000000000100000000000000800000800000100000000000000000040000000000002200000000000001000800200200000000000004000000000c40000020000002000000080005c0000012080000000000008000000002000004000000008008400420001000000000100000000000000004000008100000200001004001080000000011000000000002002000000000080000010000100000082000010004000000000000000000000541000000000040000000000000400000004000000000000000000220000000060001000900000000011000000000004000004004000000000000080000000400000000000000000000000000000000800000000000013000000000000000000000000001000000000000000808000200000000000000000800000100001000800200000080000400000000100000000004000400000000000480a300000008800200000000000000004000000000000000440000001000000000000005000003000000000020000000880000010448000000000008000040002000000000020008040020002001000000108001000000000504000000008001000000000000300001000200000001004800000002001c0a000000000804400080000190000000000000480000600000000000840000840001202010008020000400800000080000000200008080000000800101000004108000000000500022000000000004000004004000200180010000000000002000000000000000000400000000004020020000000000000000004000200000011000000000000002000008210000000200000040004000000008000000000800000000008000000000000000000000000000008000000800000000000000000000000000000000000000000000000101000000000000800000000000000020800000000820000000000000080000000000000200000000000040000000000040000000000400000000080000001000400000000000000000000000000010000024000204000000202000000051000000000000000019800200000000104000200000000008004000000000000001000c0000000000000010000000000020010000400000000000021000080000000200000200000000800040000000000000000000001000000000000000000000000002000000008000000802000280000000500100000000400000000000000000010000001020000200100002000400880c0000000004008000000000800000001002000008002000008000004000001000000010000000000002000000000200000000000004020100000000800000000000002008000000000000100014000000000000000000000010000000800000000000000000040002808000000000202020000000000005001000000400000008001008000000040004000010000000804021000080000200000000000100010000000000002210000800001400400008040001000000000100000000400020200000000000400000000400001000000002c00200080000000000000000000000000000100000020000000000000002000040000000000000300000080000020000000000800400000000500000100000040000010000080000002000800000004000000000000000004000a040000000000000001008000000000000000020000000000020020004000040000020018000000000013000000000004008800000800040000080002000000000000400000020000080000000004020000000000000000001008000000001200000000000000800000000000000000000100104040040002000000000000000000001484800000000005000000000000a0a00100000000000420000000000000000000040000201000000000040000200020000120001000000800000000040200001000008000000200000020100040000000a000400020090000041000004000020004000000000100800000000000004001000000000000000000000000010000000002000000002000000800000020000000800020000002200008a0000000400000000000000020080480000010000001080010000000080000800000000000000000000000008020000000000000008202000240001020020000100004000000020800000004400000000000000000000001000040000000000000000040000000000000000000000800000400000000000000000000010000000000010000000800000000000000000400020000000000000000000000010030000000802000000000000040200000008040000008000000000000000800000010000400000000000004010000000000200000000003020000000008000000000008000000000000000000100000000000200000010000000000000000000000000000000000000000000004180200000000000000000000020000000100000000000000000000000010000020000000004000000000000000060000000000000000020000000200000010000002000000000000208013000000001800080000000000000040000000000008000020040100000202010000200000002800000000000000000200000002000008000000000000000000240000000100000008000000000000044002001000000000000000081080100000000000040048000000000200010000000000081010000000000008080008000000000000000800100000000200022400008000000080000421406000000404400030000008000002100200000000000400000000080180000000000000000000000000000000000000000000000002000100000000000000000100200000000060000400008000000000200200000000000010000000000000000000000800000000000100000000210002008000000000000000000000000000000000000000000008000000001000000800000004000000001006800008000400020000008000000000080000000002000004080000000200800000000000000000000000000080000000000400300040000000000000000004000002000000840000000000000000080000020000100000000080002000206010000000000000000001000000000000000000004000000000000000000200000000000040000000002000000000000008000000000000002000000000000d0080000000008000002060000000840040a0000100000000000000000000000000400000000010800000800000000000000000000400200020000000000080000000008000000020000020000000000004000000008000080000000000000000000200040000000000000200000000000400000000000000400040000100000200000000018001100000004000000000000000000100220000200000008080000000000010000000400010000000400010000002308000000000000004000000040000000020000009000000000000000000000042000000000000100400040000044000040000000000000000000001000000000100000000080080200000020004002400041500040100004004000000001000201002000000c00011000000000000000004000000010000900000410000080020000c0002001000000300c00000000020000000000609020004000001200188400040000010000000000000000000000001800800004001010002000000020000c000000000800000200100100044420000000008010000000000022000000000044000000000000000000000000000000000000000000004000100000000000000090a000080000000200000000000040800000000000000000000000000000000080000000002000000200000000080200000000000000000004004000100000100000000000000000000000000002400010100000000000000000008000000000000000000200000000020000010000000004000000000000000000000400000000800000200011000080000000040000000020008280000000000004003000102000000000000000000002000000800000000001800000000200080200004000000000000000400000040004000100000640000000000001200080000000200000000180008010000000000000008002080400100000000200010020010004000004000000000040010000000000000000000800200000012000000000040060000000000008000000000000000080000000000000000400010008000000000800000000000000000008000808000000000000040004000000000000000008000000000001000000000000001000000000800000000000002000040000000400000800000000000002210000000000408000000000000000000000000000800000020200000480000000000800040002400000000000001000000000000000000000000000000000000208000000000000000000000000000040800440000200000000000000800800000000000000000000009000000000000008000000000000010000000082000000000000000002000000100010000100000000000090080000000000000002002000000000000000002000a000000000000000102000000000000200020000000004000000000000001401000400024000000010000120000000000000000000000000000000000000000000000000800000000000080040000000000000000800000001000200004000000020000018011200000020000020000000000800100004000000001000800002024000000000000012000008000002000000000000008000400100000000001000000800004001000420000000080080080000000000060000000000024080000080000000044000080204000400002040400800002100000000004000040000000000000100001000000020400001000000008000000020000000000000000000200200000020000000001100000000000000000000000000000000000000000000000020000000800000000010002000000050000420000000000000000000010000800801004040000000000008000400000000000000040000000010000000000010000000000090000000000000000000000008000088000000000000000080000000040000400000000102000401001020000040000210000000000000000000008008000000200200000800000000000000008000000000000420000000000004000100100000000000400400040000080080000000088000802000001000000000000008000000000000000000000000000400000080008880020000000800000002000004000000800000000000200000000000000000000000000000000000000000000000000000000000000000000000400000008000000406000200000060000000000040200010000000000040000800000401000001080010002002080800000000000000000100000000200000001000000002000100000000000480040000000000000000000100000800040000480000000820080040000001080000010000000000000000000004000000000000000080204000000200400000000004400000200102000000000800000040800000000020000010000000000000000000000100000000000000000800400200000000000000000000000000000000080000000000000200270000000040000000000000000000000000000002000000000802000000000000101000040000400000000000000000200000000000020000002000000008000000000000000080000800000000000400000000000000800000000000000000000004000010000004000000000000100000000000000002000000800000000000800080000800000000000000000000000000000100020400010000000401000000000003200000800000200120004000000020000000000000200000100200800000000000000000010010020000000040000000000008000000000480001400000040040000000000000000000040000004000000000000000000008000000048000000000005100400800000000040000000000000020004000082000040010000400020002400000000012001000000000000200000000000004000800000020000000400000000000000000000000000000000000000000000100000000020200008800100000800000000020100000100000000044000000000000000000000000000000000000004000a00000000080000000000000000100000000000000010000000000000000084000500000000000001000100080000000000480020000008000000410000800001000000000040000000000000020401020000000000010000000020000000002000000000000080001000080000000000000400800001000000200080000080000000044080002000000100000000008020000000000000020000001000000000006000000000000000000000000000000000000000000200200000000000000000100002008000190000000000000000080000000000002001020000440000000000400000000800000000000000000000000020000000000200010000000020800000000000100080000020800000000000010004000440000000080000104400001000000000800002000000000000000000041004000001000000000200000040004020000000000882000240100000000000004000000000000004000000000002000008000000182000020000800400000000000080010000000000000000004000000002000010000000000002000028000000000000000044000000400000000080000000000008000000101000000000010000000000000200080000000001800000000000100200000000100000000c000084000000000000000008000010000000c200000804000840000000000000000000800000000000000000000000000000000000000000000004060000008000000000000804000000000204000000000000004000001000804000000000002400240809000000000008000000000000000000800000000008082001000800000400000000002000000120000000000000200000000000000c00000000004002108000002100400000000408000000001080000004000000801000000000081041020000000080004000000000040801000000000100800000200020002000000800000400000100000000000000000000040040002220000000808000400000000000080001000002000200180002000080100000000000001000000000240000c000000200000800480000000000000000000000000002000001000000000000914000020000200c000002000000800000000000000000001010000000000000000002400000008000000000800004060001000200800000000000012018160000000400060000000400002000000000000000000000000000000000008800000100000000000000000000000008000000000200000000400004000000000000010000000080002004000000000000000001001000000000000000000000000020000000200000000000000018000404000800000000000000000030000000000000800000000000000000000000010000000003000100000000000000000000010000000000000020000000000000001000040000000004800020000c008004000000000000c00000000000002000000000040001000004000000000000000000000000000080000000000001000030000804000006080006010000010000400000000000000000020000000400200010000000020010040000000000000000000041200000000000000028000000000000000000010000000800000000000040004000000001002002004001000000000020040000008000000000400000000000000000000000000400000004000000000000000001000000800000000000000000000004000000000000010000000000000000800200008400000100020000000000000400004000000000000800001008000000000000400000000000000000000000010000000000000000800000000000002000180000000400002000000000000000000000000000000020008080400000000002000000080000000000134000100000000000000000000000000000001000000000000100008000000000000000010100000000000000000000000000000000410000000040000000000000020000000000000000000004020000000100000000100000000000020000000000000000005000000400004000000000000200002000000002000000000100000002000042000004008040000000001000088000100000000000100400020008000040000840020000200000000080020000000011000000000004000000000400000000000000000000000410000003000000000000000000000000000020000100100010600400000040000000000000000000040000040040010000000000020000002080202000900000000004010000140000000000100000000000000000000000000000000000000202000000000400808000040000000000000000024000000080000000000010000000000000000000000200000000400000000000200000000008020001000000000000100000020000000000000000000000000d0000000000008210000000000000080000038400000000000000000104000000800000000800000000003080008000000000000000084000000000000040000000000000010011000000100000004000000000000880000000000000000000000008020400000000000000000004000201000100000008000100000000000000000000000000400c000000000000000000200000000000000000000000040000000000404000000000080000010100000008000000400010000000880020000080000000000002000001000000000800000000200000000000000000050000000000000000000800100000000202000000000002400000000000000800000000001000000000000000000000000000480000000000000000100001000000000080000000008000000080000000000000040200080000008000000000000040000000040004000000108000000000002000080100b000006000000000000000000000000000000000000890000000000000008150000001000180000000001000000000000000000100800020000020000000000420020004000400010000000040000004040001010000000000000040000000200008000000040000000000000000400000800000000200000000000000000000000000000000040020000000000000008000000800000000000000000000200000a000000010000000000001000004000010000000000000080000260000002000000000000100000800000000000002000000004002404000000000100000000000200000002000000000000000000008100800000000000000000000000000000000000200010008400000000000000000000400000200000020100000008001080400000000080000000000000800000000400800000000000000000040010020000000500000000000020200000400000000000008000000000000100000004800800020080000000000000004004000000800000001000100000040000000000008004000000000000000000100000000280000084000000c00200a000080000800400000000010240002100088000000d0000100022000000008000000000000000000000000000008000080058804080001000100080201000030000040000080008000004000000000000050800800004002000002000000001000480800000000008000000000000000002000000000400200880000810000000000002000000010000400000000000000000000402000000000000000000020020020000000080000000440000001000000000010000000000040800000000000020000000101400004000000008000000000010000042000000008000000000000000004000200000000000010100080400000000004000000000000000000010000000000000002000000020000080010010000100000020010020010000000020000004000000000000000008000000000000200000900204000000000004000400000800000001020000000000000000040000002000000000800008000000210001000010000000000000000000000440000000000000000010010000000000400000000000000000000008000000800000800200000000280000000001800000010001000001000000400800000020000000000040200000000000104000280a088300000400020000400040004000000000000000000002060001000000020460004000000000000d00020008000000000000000000000020000000000000000000005008800000000000000000000200000400000010000000000000004002002002000006008040040000001000080040000001000000000010000000000005002000020000000080400080000020000012040800000008000002000000000900080000000000010000000000001000000008000014000100004000800000014000020000040000000100000100010000001000080000000004000300002000040040010010000000000000000000000100040000001008000000008002000100000020000040010200000002000000010000100000000009001000000000000084000300008000801200000000000008000000800000000000000000080000000000020000000400800000000000000000000800000008048008000000000000040080000020000000000000000904100000000010000000000000000000080008402000000820000000000000000000000000000000000008401000000000010000010004000000000048000000000008000000000000000000000002000000000080000000000020000000090000000010081000000200000000000000000001004004000000000000020a00008008000000000200000000040000000100000010000000000000100000000000400400800004000280000000004000004100000000000001200080000000000002000000000000000200040040000000000000400000000000400000000000000000000000000014080008000001840000000200000200000040009000800100001004100010100000424040000000000000001000000000100000000000000000000080008000000900a0000000000084000400000080200100000000240000030010000000000000000000000000000400000000000000000000000000080000200000010004000001000c000000000000800000000000000000000100020000000000000802000000000000080000000c0000000000020440000000000040000100200000000400042000000000000000080420000000000000020050000000000080000000002010000000000000000000044000000000000000001000000002000000000000000000000000001000000000000800800000000080000000000048400000045000200000400800000000008000204000000000000000001004000040008040020000000000000200000000000000000000000000000000010000000001000000000000000000000004000000008000010200000000200000100000000000400000000402001000000800000400000000000182000800000000410200000101080040c0000000000000202000000000040000000000000800000000c000000000000000000000000000000020000001000000000000010140000010000000000008000000000000020000000800080000000002000800000000604100000000014000000000000100000000000000000001040000000000000000000002000000100010008000000000009000000000040000000000000480000000000040000000080000000000000000000000020000000000000000040001000820020000000000000014004002000000000000000220000040021000200000000010000000000802040000008200008000000000801000000000000000040000000000000000000000020400010000040000020200000000000000000000000000000100400000008000000204001000000000004101001200000000000000002000000004000000000000814000400080002000000000000000002004200000000000090042000000008000800020020000802000000000000200000000000480000000004000400010188080400000000000000200000100000040000800000000000000000080000000000000200041000040040000100000000000200000004000000040000004000000080000000000000000000000000880000000000000000021000000000000000000000000001000040000400200000000001000980000000200010002000001001004000000000080000200200000008000400000000000000000000080000010000040820002000000002000000000000048002000000200000000008050400001000020000000000004000400000040000000000000000000000200000000020100804000000000300000000000001800800001000100000000440800004000080000080000410000000000000002000000000000000000000800000000000000000000010000400900000800000000200000000000040000000020000000000100000200000000000000840000000040100000000008000000000080000000000010000000000000020000000020000000000000000000000000000000000000100000100010000000000000040000200080008000000080000010024020000000000000000000000000010000000000000000004002000010000000200000040000000000008042000100800002008000001000000000000000000000000008000200000000000000040000000044001000000000000010000000000000000000000000010020040400000100080000000c0001400200080100000000000400000000000001000800000000200000000000000000000004000004040000000000000800000000000100000000000000400010000000000000000008000002000000000000000100010000000000024000880000000000000000000000000000000000020000000000080000000100000040010000000000000000000040000000000000000100400008002000000000000000000000000000000000800000000000000000000000000400000000000000000000040001100000000800000000000000000000200000000040000000020000000002000000400000000000200100021100000000000000000010000000000000040008040800008001000000000000008000000000000000000000040200a00000400000000000000000100000004800000010000000000400080000000000000040010008000000001000000000000000000800000040000000800000100000000000020000000000002111004000000000200020000a40a000000000000030000004002000008820000000800000400400000000002000000040800200000001080001000000004000000000208800020000000800001000008100000000000000000000000000000020004010040040020208000000000000000080020000000010800000004800060002000000000208000000000004000000000000200000800002100000000000000020000000000810000800000000000020000000c0000200080200002080000004000000004000000400100000000000000000200000000000400000000000000000020000200001010000000800000000020100000800000040000000000018000000000002040000000000408000000000000000800000100000000200000000000000000000000400000000040020000000000002000002000000000000000000800010000000800000000000420401100000000000000080020000000000000000000801200400800200000000000018808000000000100000080000000000000001000400006400000018000200000002010004000000000008000800200000000000000000040000000000000008000000100d00060000000200004000009000000000040100000000000080000008080024008800000200080004000044010000010000000000002000001000000000000000000001a000000000000000000000000401000000008000000100000020000004000804000008010080000040002000000000010000001000000000000000000008000000040400000000000100000000000020000000208000000000000000000000080000000000000000000000000000000000000080000040000000000020010000000002000200000000000000000000000000000004000018000000400000000002200000000000000001000000000000000000408000000000008000400000000000000000800000200000000000000000000000000000000000000000000900000100400000000000180000000000000010000000000000000000000000001010000000002000000000810000000002000080008080002820001000800000000100100000000000000000401208000008000001000080000000000000000080000800001244200800000000040000040000000000010000800000000000000100120040000000040480000000200090020000000000000020000000004000001000000000000000000000000020000000100004010000000400000440000200008008040400002000000000200000000000008000000000004400200000000000800004400000000080000020000000002000000000000020000000000000000000000000010000000000000000008010001000000400080000000000200000001000008004000000000800880000000000040000000000000000000000000008088000040000000000000000000008000000002200000000000000800000080840000000000400000000011002000000410000000001000000000000000000800000000000000800000000000a00000000000000000100500008008000000000000000000000000020000000000000000240008000000000000008000000000000000000000000102000000000800000000000080001010000000000000000002040000000000000010000000c00000000000008000040000000004000000000800080000800000000000000000200010000000000000000000020000020000000000002000001000000040000000000008010000000000000800800400000000000000000001000000000000008100000000100000480000208000000220401800080000000100000000000000000080000000000400200000000000040800020210000000000000000000000000000000000000000008004000000004000000000000000000000000000400001000000000000002000800000101018000000010001081000202120000011000010000040000000000000000001008000000040004000000000100000000000020000000400000000002000100000000000400000000000000000000000c00000000000000000000000204000000000002000001000000000000410000080000000000000000000000000000000000000000000000008000000000480000000000000000000000008020000000080000100000000000000000000040000040000040000000000000040000000000400002010000000000001100000420080000200000000000001000400400000000000040000004010011000000020000000800000000000000001000000000000000002000001000000008000000000001000000000000000000000400000000040000004000000030000000a00000200200000408002022000000000010001002000000003000010000000008004004004000000001000210000100000002000008000100000100400800002000000002000008100000400041004440000000000080000000000080004000001400000400000380000000000008888020010000800000200000000000000000080000000000001080000000000000002000000000000800000000000000000000000000800022080080002000000000100400000008002080000000000000000000080000000000000000000000010000000000000000000000010022104002000810000000000000000000000080004000000000000000000000004000000000300000000000000000000000000000000000000000000001000000000200000000000000000000000000100200000a20000000000000200000000020008008001000000000000004000000000000000000401400010000000000000000000000041800082010000000000008000210000001000024000000000600204000000000000000000004000020000000000200000080000000000000000000000000000004020000000200010000000000440000000000100100000008044020000000000000000082000000000002000000000020000000000002000040120000008000020000011000000000100000000000120800000000000000080000000000102000000000000100020000000800000400200000000000000001048000400000000400040000000000000000400000020000000000100000000000000020000000000000000000000000000000008284000030000040000000000000000000000280040000000010000026c000000000000002000020002000000000001400000000001000080000000000000200080040100000100080000400200d00000000a00000000004042000000000000400010400040002000000000100000000c010a00000080002000000000000000000400000020000002000002000400000800080000000000000000000000000000000002000000000000000000000000200000000000000000000000000040000000011100000000140000000000000040000002004000000100000030001000001040080020010000000001080002804000410000001200010000000000000040000008000008080008000000000001880800100000000000000400000000000080000001000020400002000000000000100000000000080000000000000000a200400000000000000200000040000008000000000009001000000000000000000000000000100004000000010400000000000080800000000000002008000000000408000000000004000000000000000000000002001080000800400010000000000002000000080200000000010000101010000022000008000000400008000000000000000000000200000000000200801000000000000204000000000000806000000000100000000008040000000000010000000000000000000000002000001020000000000000000020010000000040000000100440200000400010000000008000000000000000000001000000000004300000000000001800000000000100010000001000000000000000000000002040200000400000000000000000001008000000000000000022100000000000010000c0000400000000000000000000000500000100000000000000000200000000000000000000400000000400300000000000000882000000000100000100000100000000000000000000000000000000800008000008000001021000000000000000000000000000000200000000040000040000001000000000000000000000000200000002080000800000000800000004000008000000004000000000000080000000000000008000000000000000400002000800080080002000000000000000010000000000000000000042000400004000400000000000000000080200000040100000080080000000000000000000000006100400000400010010020000000000040000004001000100000000000030400402000000000080000000000028000008000c8000000010080000004020001000808000000000000800000020004002000020000000000000400000800001000000003000400080000400001000220000008024c00000000000880200000004000000000000000000000200000000000100100000000000100000002800000000000000010000000040000000000000002000000200000000801000000100000009800000000800000500000001000020040000020000000000000000400008010000802000000040000000000000100000000400020000000020000000000000000080000000000000000000400000000000000000000000000010000000020000000400000400000001000000000000084000000000000000000000000000200000000000000001c0080000040000040100000800004200000401100000000000000401000048000000000000100000000000020000000200000008000000000002000000004200000000040000000044200000010000000000000000080204022000010000000000000000020000000000000080110040002010000820000102000000008000031010000020000000000008020c00000008020080000000004410000000000000000002000080220000000000000000004000000000000000000000000000000000240000000200030102000040000020004000008000000000080000020000000000018004000800040000000000000104000000000000000000000000000100000000000000040040a080000004000000000000200400002000000800000000000002000004000004401008410080000000002000010008080000000000000000000000000000000000040000000000100102010000000020000000080000000000000001000000500000400000000000000000000000000000000000204100020000000000040800000000000000000130000000000100000020000000000000020000000200100000100010004002000000000000400000804000000000000208000000000000000000000010000000100040020002800200200000008000000000005000000100000000000082040100200008200000000000040000800000000000000000000000000000004008000000000000004020010000000000000000080002000200000101000002020080000020000208000000000100000000080000000000800010000000000050008000000000000000000000000000000001800040008000000000020000030008800080012200000010040000001000000010000000200000040000000000040000000000000000000010c000000000001020002000000004080080080008000000000000014000108000000000010040000000040000a00000000000000000000000000000000002000000900000800040000000100000000000000800200000040000000000000008000000020000000a4010000820000000002000000000000000000000000010000002020004001084000000000a04400000000000000000080000000000000000002000000000000008040000000001100000000000000200000000000000008010010000000000000000000200000008040000001200000000200000000600000000000000000000000800002000000012000200010000001000000008002000000200000000400002000000000001000000000000100000000100800000000000000000400200000000000000000000000000010000000800000000000000000000000008020000000200000000200000000028000000000000000000000002088000082080000100010040100000000000000410000800000000100800000000000001000000001080000080008000000040000000000000000000000000000000000000000000044000000000000100000080000130000280000000000000000000000000000000008000000200410410000001000000000000110100040000000000000040000000000000008000000000002820020000020004010008000140000000000010000000402010820001000103000002204022040000208800000000000000000000000200010000040000204000010000001004800040000400000048000080000000000000000400040000000000000000000000800800421000084200100080002000000010000000031000000400000010220010000100000000000000000000001000000800000000024000810000000000000000020200080000000100000000000000004102004000080000008002004000001000400100080100000200000200000000000040800040000000000000000000000000000009000000000001000000000000000000200010000000000000600000000000100000000000000000000000000000000000000000000300220000000002400082400800080000000000040000800400020000080010800010000000040000006003108000000008000000200000000000000000408000000000000020000000000004100000400080080000008004000000000000000000000000000000080000010800040000000200008000040010000000002002000000000440000000000000100000000000021000000000000000000020400100000000000000000000400000040000000000008000000020800040000000000000000040000000000000000000400000000404030000008004000040004040002008100000100000100400004000000000000400000000800200044000000004000002000000010000000000000000100000040000010000100000000004000000100004000000000000000080005000042080200000000000040002000010001000000000000000008080040000000000a0000800000010000000000000000004100000000200002000000000008008001000004001100000000000000080000020000000200010000001040400000000008000000020000804000002000000000200001080000200000000000000000300000000000000000000000000000000000002400000100000001000800000000000000000000000000000000000000008000000000000000000000000000400020000000200000000040000000000000024200000080080100000800200000000010000000000020008000200082000000000040001000000000100000000000060000000000008000000000000000080200000800000000000000020000040000030000002000000004000000000000000000000000008000020000000800000000000000000404400000400000000001000004000000800000030000100000102000002000000020000000000000020020000000000000000000040000000000000000080080000000000000040400000002000000020080000000008000000000000000800000000000000040000000011000400000000000000000000040000000000000000800003000000000002000000000000088000800000000000000400200000000000084000000000000000000004040140000000010000080008802000000000800000000000000040000000000008410001000000000000080000040000000000000002000000000000000000082000000000000000000001001000000044200000000020000000800904000000000400000000000000008000000000002022800000000200000040000000000888800000000000000080420000000000006000000000400000000000000000000000001000000200000200400000800040000000300000000000000000000080000000000000000004400000100000004000a8020000000000000000000000000001000400400000420000000100000002002010000000080400000000400200000004000000002000000000000010000000000000003100000000008000000000000002208000000000008000000000000000000020000040000000008000000001004000000000000000000000000000000800200304000200000000010010000000000000000000100000000082000000000000000901010000010000000000000000008080000000000100000200002000000100100040000000010000000000080000010410001000000001002801000000004000200100000800000080000000000000000004000000100002140000000000001000000000c42400000000000100200000000020000031000002600400080080000004410000000002000000000008800000080000000000000000060000004800400110000c00040020000210000010400000000000000000002040010200000000000080800000000000100000000001000000000002000000000200001800000000040000000030000000010100000000000a0010000010040010000800000000000000000008008003010000000000008800100000000000100080000000001000402000000008000010000004020000000004014200200000002400800222000000002000c000200014001000000002000000000000000010000000000000200002001000200000000020000000000000000000000000000004000000001000c0000000000c0000000000008000840000000100000000000040000000102044000000000000000400000000000000000020000000000001000000400000000000000000000000080000002000800001100080000000008010000000000000000100c080000000000000000000004000000000000000000000200000040004000000080200000000000000002000002008220000000000000000000000002000000000001000100010000000000002000000000000000400000000000004000000000020000002200000000000000100000000320002001010000800000000400100000000002010000008000000000000080244000000080000000000088001110000000040020000000000000000000020000040200880200200100800000002020000000000000000000000000800000000114400000040000000000000100000000080000000002000000000001002000020000000028000000200200000110000005000004100000000000800000000000010000010800024041200000000008000000080000040000000400001000000000200004000100000202000000401000010004080200000400000000000100000000000000400000000000080001000080001000100000000000000400000100004040010000400000010080040000004000000100400400000021040000000010044200040000000000000000000080001100002240000000000000000000400000080000000000010000040000004000000100800000000120000000000010000400400000000000000000800860008020040000000000008000000000004000012000000000401001000000010000000000000040100020000008008000000040000000d00000010000202000000000820400081000000001000000080000000002000040000010100420080020400000a300000000004030000024000804000000304000d000000000800020010000000006000040000000000008000800000480000000400001000000002200220000000000040000000010400000000000001000002082400200880000000000010002001000000000000000000000000004010000040000000a00000000001000000000802004080000800000800008000000000000020000400000004000000000000080000400000800028003000000000000a0800000000000000000000000001000000000000000000000000000000800800000080000000000000000000000000040000200000000000000000080010002000000000000000001000000000100000000400000000000000000000008000200000008000020000000020010008000000400000000000000000002000100000000010000400000000044030204000008008000000000000002000000080000120010004000000000000000041000a000100000000000000000400000080000023000000000400280020080810050000000000002080008002080000000300100000000000010000000201000040000000000008000002000000800403000000000000140000040802000000000002000800000000400000000000000000000100800000000000400000000800080000041000000000000000008000000000000000020200000000001940000800c00000100000000408020000100000000000000100000000000000004000000000008000000100000000000110800000080000000000080200040000020040080000000000000000000000200000024008a0002010000000000000080000000000000000000000000000001000800800040030000080000020000000000000000000800000000000000004002008000000c000000000000000000100088300000040018200000001000080000000000000001000010100000000004100020004000400000000010004000000002000004004000100000000000080102000000010000001008000000000008000000284040000022000408000000000000000001000000000000010000004000000000090000400000000040080000010008000000000008000000100402020000000000004004400000000010000000000000020100000000000004000200400000020012000000000010000000000010000100000001040000000000008040041000020000000084010000080404c000008000000004008000000000800020080000080000000000000000000000010400000200000000200000020000000000000020004800000080000100008000040000000001000000000100888000000000000004040200000008200520000200000020091100000000010000000800000400000000000000000000000000800008800000000000022088000200004400000000002000000000000020000000000000000200044000040000000100000000000020000000000000000000000001000000000080040000000000000420000000080000000000000000010000000000000000900000000000108000004000000000000000000000010080000000000000020000000000600100000800000002000240000000000000400000000000000000210000000010000000002880000000000100000000000000008030000080000000002804000000000000000040000000003400000000000000001000000482000000000100000000400000200000800810800081002090000000500c010000001000401000000000200100000000000000400480002000000001200000100080240000000000000000000000000000000000084000000000800000000020080002000000080080002000012000002000000000000000000000000800000000000000000000000500000002000000000010000000020000000800000000000008008010a001000000000008100000000001000000000001000000000020000001000000000000000000000200000000002000000000000000000800000000000000200000000000000000080000000080001000001800000102000000001000000804000000000010000000000000000040002000000400000000000800006100000000800000000100000004000000040002022002000800000000000100000000000000040004000410000001000000000000480020000000021000000000c00200c0000020080000000400100000000801000000800026004000041000000c00010380800000000060000000000008000018810101000080000000000000000000000000104000000000000200000000000040040010000010400300000004000020000000000000401000200080020000000000000081000000000010000000400000000001004100008000810010000000000002000000a0000000000004000000000000000000000020810000000820140000000000000400000040000000000000000000000000822000004000000020010000000000000000000000000000002000000000000000000000000001000000004200010000000400000840000002000000000000040000000000000100001800000000000500000000000000000040804000004003000000000400020000000000000020000000000000000300800010000004008000010400000000100400000010400000002002008802000000000043001800000000000000c8000110000020000000102000000000000000000002000000000028000000000000008000000001000000000000400021000080000200010004110000020440200000000008000080080000000000000000010000000080000000080100400000000000401000000000080040004000000000040000000000000100000000000020000000000009204000000004000000000000010000020001000000000001040000080000104000000000000001020000000000a0000004400004883000020000000a484000000000410100000040008040001010000000800001300000020000000000020000000100000000000040800000000000002800440000100404000100400000000010000000000011000000000002008000090000000000000020000420020401000000000200020000000040004000000208001004400000000000000001000000820000000010000050204900200000002000000002000008102000000081000000000200420000022000042080500600080010000080000000000000208000000022240000200000000200000000002000800000000000120000c0000000000020000000040000200200004000400000000000002002000000002000000000000000000080200800000001000000000000000000000020000000000002400080800000200002000080000000804000000000010400080000100000002000000110000000000000400000020000080000010840201000000110100000008000020040000020000082000c040001000020800000000400000000100000000000800000020200200000000040000800080000000000000000018000000000000000001108020060001000c0400000000008000012000104000000001004000040400080000000001080020000000228000000000000000001040010000000000000400000200080200000010000000000000040000000000008080000000000200000008009001000300000000000000000000800000000000004080000000000048000000000000000004004000000000800000040000008000000000002000000000002000000001010000000000000000001003400001000000800000000001000000200000000000000000000000800000000014000000280008000041000040000000010000000000080000100400060000000100220100008200402000404004080000000000000000000040000000000100002000000801c000800010004840000000000088000000000000000000000008000004020000080000010000000000002000080040040040008000000040000001001000000000000000002000000080400000000008000000000004020000000000000000001000000000100000080008000000000000004000000000040000008000000000000000000002000080000001000800000000000800000004002000004040000000002040000000000008000800000000040000000010000000000000000400000000000000002000000000000000080040000002000000000400100000c000c00000040002000040000000824000000000100000000004400000000000000008400100304000000000100000000000020204000000002000010000044000000080800010084000200002008000040000000100000010000020000000000000082000001004010040000000000080000400000000000000000000000000040020820800008000002000800000c804010000000000000080000010008000000000000001200000000000884000000000002000040000800002020180040080040020000000010000000000000004140010000000000002000220008400001000080800000000010000010080002082000100a0101000000004800000000200000040000001008000080000000000040080100002000000210200060000040004000000004000040000000000400088000048020000200008000200040000128000002000000000000200020500800400808000000000100000000004000004000008110080000000002000800000000002800000000000000000000000000000140000000000800100400000401020000000000000000000000000000000000000000008000000000000000100200000000000028000100000000200080000000000100000000000000000000000020000000000002000800000000000080000000000000002000000000000000400300000000002000000002004410000000000000000102080000000000080000000000000280000000000040000000540000000200000001100000120000000080440000000000000100000200400220000400804000000004100000000008000040000000000000010008000000000002b00000200000028000000000a09100410010000000000000000001000640000000000001040400000400200400000801028000000010200a020000000000000000a000008001010028000000000405020000800001020040008000200000000004040008010090012000022200202000014008040040010000000000000000000800c000000000000051080000000000200800000000000900000000008000000000000000000000000000000000000020000000000000000000000000000400030000000000000000004000000012000800000000000080080000100400008000000000000200000000010400000000000000000000001000000000200000a00400002000000000080000040000080000000000000040080000000000000001400000000000004000000000010800040013000000000001000800000000008000020010012000040000000000200008004108000000000000200000000000c00401000880000000004020000002080800200000008200000000001050020000008000200000404000208000001000020010000200140000008008000010000020000004000004000000810100800804100100008046000400040000000000000800000000100104000000000001000000011080000000400004000004000002800080080000001000202200000000040040000010000000000000000000120200080008000000008000000020000000800000000080000000000001000400000000080000000810000000030008000000000101002800000800000000000222000004000030400000000000000024010000040008000000c0000100000100000000000100020000000800080000000000200010000020002082000001000000000000010000008000000000004000220000452000000100000048001002004008000000000000020000000000024200000000040000c0004002000010000000000100000000000040000088000000100000020000000000200080000000000018010000000100000100400100000028000002000040000021008000000000000040000000000000000000000000001000000000000c0000000000000204100080008040000000000000000000004320000400000000000000000000000002000004000400040040000000000000008020000000000000000001000800000030101000000000011000000000010001000002000000000000000040000002000000000000880000100000002000000008000420000000000800000000040000000008000800400200001140800000000000002000040000000000000280000600080a000000000008000080000000010000000000000020000000000000481000040000100004000000000010800100000000018008400000800000000080000000000200000000000000000000001000100800000012080000000000008000000001000800000280000000000082000000000000280000000010040000000008000000100004000000001d001000000000840000020010008040040100000a000100002000401001400000000002000000000004100000000000000000000001000040000000004200000000000820000900020000000010000000000000000000000003004000020140000000080004000004000000000000200000600000800000040001000000000400000100080000000802000000000a88008000001200000000000000000010000000000000000000000200420040040000000000000000000000000000000004c0020200004000010002000000000008008000004000001410000000100000000000000000000000000001002000000080000040008040008000000120000080000406008000000000000000240000000000000104000004800020020000000208008000000000000008000000000000000000400000000002021000000000000080000080008000000000010000000000000002000000c0001000000001200000000000040004000004000000d00004000000000000800200000000002000100000800402000004000000000000040000020000000002000000000201010400880200000001000004000000200040000000000000000000000000a004000000000000010000200004002000000000040000001420000020000000000000000020408008002000000000000000000000e0000000004400284000000080050000000000800000000000000000000000020060000810000040202000000000000004000000100400000000000000804000008020000000000020200000000004200040000008002800080000200180200000000000000000002000000000000000000000404000008000001008000800000200404000000000200000000004000000000000000000000000180000008000000000000000048000040000401000000020000000000000004000000000040000000000080110000000400000080000100000040000000000000010000800000240c0000200000010000000000002000000200000000000200000000900000000000000080000000800000000004000000000020000000000020000000001000800000000000801000000004000000000000000000000400000000000100000000100020800040002000000004002008020000000081000000000000000000000000000000000000000000024000000000800000002000000000000000100000000000400008000002000000000600800000000000004000000800000000000020000000000000000000200400000000000900000000400900040000000000800000012000000000000000000000000000008000004204000000000013800000000004000100000000020000000006000000000000010000000a00002001004000000001120080000000004010008000120100000040000100000000000000000004000000000000004020000000880080000000000200000100000840000000400004000002000000000000008000000000001020000100000000000000003000000000000008402000000001040000000000000800000000000100080000000008000000000000080000000000000000000000000080000000000000000040000000000000000011000000000000200020000020000000000000080000000000000800000000080000000000000000000000010040000080000000000000140000000000000000000100000400000008000000000000020080002000004008040000000000020001000000000000200000002000000000080000000000000000200001000200000000002000000008000200000001000000000000000180008020000001400000000000080000008020000004001000000000002020000010040000000800004000020000018000401000000008400000000000000100004000000000020000010040000300000000010000800080000000100080000000110008000060004c400000001000000000000200000080008000020000000000000100000000000000c030000100101800200200000004000000000001000200000000010000000000000880000008000000200000900000040000000008000008000000000200201000000000110000000000000000001000001000000000000100000000000000000880000000000000600000000100040000002000000000000000100000000000000000040001000000000000010000000000000000000002100000040000000000000000001000004040000000000000000000000400080000000000000000000820200000000000000100000008000002000000090008000000000200000000000008000400000010000000000000000000000000000000000000000000000000010000500000000000000020010000000000000200000000040000000000000100000100000200000000000000000010000000000000000000000000000000000000000000020002001000000000000000800000000080008000000002008000000000001010040100100004000000000000810000000000000000000000000000802008000282000008000000220000100000040000008000000020000000000000000000010020100004811000000200000000020040000000000100002000004000000000000400000000002000008000000400000000003001000000100080024000000000000800002080000000000000000000101000000000000001000000000810800002040000010000002940000000004020010000080000000000000000020401000000000108000100000000000800000000200000000001008800000000000010000000870000000c040202000000000600000000400000000000000000000200000000000001000000000000200000000200000000000020000000400000000008400000400000000000000000000000200000000800000000040000002040004000000002000002400100000020000000001000040004002000000000000000000000000000000002000000000004808200020000000200000020080000000000000008020800000000c00000000000000000010400000080800000000000200102000000000000001004080000000100000004000800000000000011000000800200000060000002000000000000000011010000200000a00000000410040000000810000000000002000000000200800100000000000044c000002002020800000210000810000000040000040020000c004080004000000000020000024010000000000000000082008004000010000002040100210110008000400000041000000000008000000000000000002004000000000010000000000000000110048000000000001000800000000000000000000000000002001200000000000800000000020400000000000009000002080008200000800000000000006000000010000501000000080000200000000000020000000000000002000c00000000208000000000001000000000009000000000000800000000000000000000010000000001002200800000000001000c0042020000810000000000000000400000000010400240000000044000000000008000000040000000000000000000400000000040000002000000000020008000000000001000082000810000080080220000000420200000000010000000000800100000000000000000020000000040000000000000000100010040000010002000000000000000400000000000000000000480000000400000000100410000800000000010000000000400001000000040000020088001000400000040000000100400010000400000000020008800010458000000000040100000009008020008008004800000200001020000000000000000000000004c0000000010000008200014000002000a000000000001100000000000000000002481218000000000a00480000000040c800000000000018008402800000000000400000000400000000000088000000004000000000000000080000000000000000000000200000000000000000000020000000000040000000004000100000000000020000020005080000000000000000000820000000080418000000800200800000002000000000008908002000000001000200020000800000000100000000020000010000080000000000000201000000001040000000200000000000000200000000104000020003000c000000000008000000000100000080200008001000006020a000080008000000000000200002100000408000000040000000010004000000000040010000400108002000000001c00044000000080008400000000000000000000200000000000020800008000000d0000000000000000400000000001000000400000004040000000900200104000000000030000000000000000000200000800000001800000000000100000000000000000000000000000000000000000000000000000000001000000000000000000000000800020000200000000000000000400088000000300000000400000181000000000000000000400000000000000000008000000020000000002000100000000208000000000000004010200000001000000000000000010000000000001000000000000020000000000000000080114400000008000000000000200000000200000050002002000000200100c00400000040010000000000000000000000000000000200010484000000000000000000000000000000000002000002000800400001040000000000000100000000000020000200010000000000000000000848400000000000000000000000000002040000000100080000002000100000000000001001020000008000000080040000000000000000101000000000001000000000400000000004000000000080000040000000000000000000004000000000000000000010000004000000000000020201040002200000000000000010000800008000000000110068008000000004020000000000000000010800000020000000000800000004000004001040110004000000002000200000080000040200120010040000100010000020000140000000000a00028000000000000000400000100004140000000800000000084000007206102000300002030000000000002000000000000008000202004001000000408000000008001000000000000002001000018004100000000000800402200000000180200080000200000000000000001000900000400000000000000010000000000000100000010000010410000080000080000000240000000000040000000000000000010000002000000204000000000000000000000000000000000000800001000000000000002020001000000000800000000004000000000000000404000404000000000080000000000000000000000000000000000400000000203020000000001808000000000101000000000000000000000000002008100000000000000000000000100000000000000800000c0000000000002000000000000000000400400008000000000040000020000008300020080020020000010020000000000008000000000020061008800000004000000000000000040000000000002000080020000030001000010002080c00000000018000000000000000400000008000000600010100000000000000000000018000000000000102000000040180104000080220800100000200010000000040000000000000000000000000000000400080000000404808000200000000000000000000000020800000000000000000000000400000000000000000004080000000300000000000000000000000000000000000000000000020040000000080000040100800002000000000d0000080000000000100000000400000000100000000000000000000400000800020202040000080000000080000000408000000000080100008000000010000004000000040000100000008008000000000000080000201000000200000000000064000800000000000000080284040060000000000400004100000000000000000000000002000000000030040000000020080000000000010000060000000000000010200040000800002004010040000000001840400000000108000000000020200000000208000020200000802000000020000800200000000000002001000000004000000004080010000004010002000000040040000000120008000001013000000000100000000080000000000004100000000000000600004488080000001060020000000004004000000000000000000000380010000200000e02000000020180281010000000000023000000000000000004100000001000000604000000000480c00008100000000000000000004082000008000000000000000801000042000000020000000000002000000004000010000000000006100000000c00000000400000000080010000000000000000c0000900000002010000000000000000800000400000000000000000068400000000000180488010200030080000000000000000010080800020000000004000000000040081040040002000000000300400040040020100000104000000000020002000000000000000000400004001000000400000000000100000000000008000000000400100000002000000010000008000000080001000000000200000002000040000000000000000000010082000000000040040000000008000000300000004000000000000000000000000c00020000400000004004000000000010800000200008000000000000000040000010000000020000000000000000008880000020401000000000000000000000220000000000000014008000000400000000000000000000000000000810002080000000000000000040000080000000008000000000000000000000000000000040800010040200000000000000020000000000000000000009140204000000108008001000000020901020800004001200040000004080000000000010200000020006240000000200200000000001000000004800000000000002040000002004000000000008000000200001000000010000008000100080004000000000c0000000000000000000000200000040000409000400000001008008000004240000000080080000000002000000000000000000000000000000010000000403000000000042000000000000000000000000000000000004400000000020008000000000000200018000002000000000000000084200008000000000800801000000180000208000000020000800000000000000000000000000000008000000400000000100000000000000000008000000000000000000008000a001000000200800000000000102000800a000034000000006000080108400000000000000000002000080000000400000000000102000800000000008060000005009008400000001000000000000080000004000000000000200000000000000001000000008000300000800000040000000000000100000010000000442000020184088000000408010080000001002000000080a0000080020080001000000000201104000000042000800000000008000000000040000000000000000100800000000020002000000000080408000000000000000000040000000080100000000200800000400001004000002000e08010000010000002000004000000100000000000000010000000800008000000000004000000000000000000040000080000000000000000000a000000400000000000800000000000000000800012000000000000000100000000000000000010010004000020000080000000020000008c0000018000010000000000000200010000000800000240000000000028000000000000000000004000080000000000000020000000001000000000000000000400810008800000008000040000880000000000000080000000000000000000008000000000010000000100000000002000000200000200800010000000100000000018000001000810020000000000004000000000000001000200000000000102000080100000800800000000008000400000100002000200000000020000000000000000008020000000000000010060000030000000000000000000000000000400000000000000008000020000000000000090000000000010000000000000000000000080000040000000000000000000000040002000000000000040000000000086000000000000040000000884002000000008001000080000000200010020000200001100000000010008004010005000000008000034008000000003000000088000000000800200000000000040000400002000080000000008000000002001040000000000008000000000010000095000000000000000000000000000000080000000000001000008000000010000020000000000004000000000000000000000000000002100000000000000080000000000100008100000000000000400000001000000810000004000000000000800000000000000000020000044000801000028000000000000020000000040004000000008000080000800000800200000000000000000040004000000000800000000000000000200000000000000000000000000000800000008000100000002000000000000000000000000000018000001000000001000000000810000000000000000100010000800000000000b02000100000002000080000800400000000400000000021000000120100000000000000d00022080000080000000002400000000000000000000000000000002080000002800000200000000008040000000000000000000000000000004000000000000000000000000000000000050000200010002000000040020000020000000200000000000201000400002100000000040000400000000200080000880000000000004020002000000000080000000000010000000000000008000000000000000000400800000040600000000008000900000401020000000000000020000000001000000000000000001010000000000044100000000000001005800000000010140000000010000000000000000001000080000000000000200000000240000001000120000000000000004021000000000000000100000000000001000000000010000000002000000000200000008000000002000000000100040010000000202000400000020000000400001204000000400100000040000000000000000400200800040000100400000000000000010000000000000000400000000000000404000000004000000c20000000000000008000000200000001800000000080000004001000000000809040000000000020800000000410080200000001002800000000200009200000000001000010000000400000000000000000000000000010000000000002000000000000000080000000000001000000000000000000408001000000100000000001000000308000000000000000000004004200020100000000800000200001100100000000000000440004008000080010001002108000040001000000008400000000000000004010000000000080040000000000000000008100000000000000000200000000000002000000000108000000020000000080000040000000000080000000200000000800804001000000000000001000020200000004000080000200000210000000080880400000000002000000000000000080000220440400000000000100000004080000000004000000000040000001c0000000002000400000008000000000000000000022040020000000010000040001000000100000004010000000000800000001014401200008000040040004000008000000000000000004000000000000000000020000080000800810000000000040020000000000000402000002000000100000000000000008000004000000010000000000c0000000000000000002000100000008490000000004001000000000022200100080000080000000000010000000800800000000000000000000000020000000004000000000000040000000000000000100800020000000000100000000000000000000000000000000000000000001001000080000000000010000100000000000000000000000400040000000002000000801000080040800009000040000000008800000000008001080100090000100000088000000002202000000005000100014000010000000008002200000000020001020080004021010010000000000000000000000000000000040000001000000000010000000200800042000000000408004000000000000000000040020040000000000080000000100010201000000080000000004000000000020000000000020080001400030010000000000210000002240000000080008a00000000001000000000000000000000000000001000000104000000000400400000000000000000000000000000000000020000000000080000000082000000000000808000000000000004100000081000000840000000000000100800000000020000000000000000000000000000000000000010000000000000000000000000000000000000000000000800000000000020200000000080000000000000000000000000000000001000002004100000008000000000000000000000000040040000000000000000100000000400000001000004002000000000000400800040000000808000000002000000000000008080000000000008000000000010021010001020000000000004000000000000800004004000008000800010000020000002004000000000000000000000000000000000000042000000000800200000800000000000000008000000200000080000004000000000600c0000000008900000200000022000000000000200000000000000000000000000000000000088004000002000000000000000000000000000800000001000000000001202000000801000000000002000204000006800000000000000000500000000000000000000000000000800080020000000080000002108000080020000000000000000000000000000000000000430010000000800008000000004000000400400000004180080000200000000000000040004000040000000000001000001000001041000000002000100000008000020000000000000000000000000000000080000000000010009000010000000000008200000020000001000000000000009004000004000000000020002008000000001000040000100000000000800000000040002400000200000400000000000002000000000000000000000000100000200000800000000800000100080100080000008800000000000801000000000000800000000000000000060000000000440000000000000000000000000000000800001000000000000000000010220000000000100000000000000000000080010000000000000000020000000010000000000000000040002000000000001000000000040000400802000000040000000080800001000000010000044400000000000a0010080000000000014000000010200000000000000000400000000000002000002000008800000000000000080200000800100000000000000000000011000000000040004000080200021800000000000080000810000000004000400000010000000420000010000000000000040010208000088000040002010008000000020010020000000000004004000000000040800000000440100000000000024080000401002001000800110000020400000001000040000000000804000000000000000020008000000000040000000000100000010000002000000000000000000000000002001000010000000000000000001000000000000000000000000000000000000000000000000001001000000020000008000040000000001002200000800000000000000000000000000000000000000000000008300000000010000000024000000000500000001000a000000048000000080000000000000000000000000500000000000000081000008000000000000000000000000000010004000000000000000600000000000000000000000000000000018000010600080000000200200000000000000000000000080008002000000000020000000000000000000000012108000000000000000001000080200008004000000000040800000400000000200000000000000000008010001000000000004002000100000010000000000200200000000000802060000000000000000082000000004000000000000008200000000000000000010000000002001000100000000004000084000020c80000000002000200000000000040000100040000000000000000000000000260000020000800000004000000000000000000000080000000080200020000000002400080000000000010000040000000000000010a0000000000002000808400000000800000200000000000040001004800000010001000080000000000001000002000000000800000004080000000800040000000000000000010000020000011000100000202000200080000000000000000400010001000220002000000000021000840000000100000400400000000000020400001200000000020000002000000000008002001500000020000000200000000000404800000000000100080000000000000000000008000000080000000000040000000008000010000000000000000000000000000040000000002018100000000000020000200000030000000800000000000000000000200000000040000000020010000000002000000000001000000000000000080000000082000000200000020000000000400000000000000000006000000400000000000000800000000000000000400000000000102000000008000000020000000010000000480000000000801000000102080004000000000000000000000000000240420000002000100000800800120100008000000020200000020048060000004000100014000005040000000000000000000001000000000800002202200001808000000000004000010000042000008000010040400200001000001004000004400208010000800000002000000010020005000000000080000000000090008004040100001000000000000011040000000080008004020000000000000000000000000000200000000210001000404800000000000140000200000000000800820100000000000800c000020000080820000080000804000010004000080000000020000000000000000000000008020000000800000400000000000000000000000000000800004000000000000400000000000020000000200000000000000000000000000080000000020004000000000024000000000000000000000440000000040000010000000100000000000820005000000000000000440002002000000000000400090040088200000000040004010000000000000008000000000000040000000000100000800000400400000081000080000000002000000000000000000000000410080000005101000c00100100200082010000200000481001810000000800000000100000000000002040000080010001800000800008000000400000020000001001004001000200020009104800000000020802000a00004000400000400010000001008142000880004000400000200000080000140080000000000000400001000000400000000200000000100050000000010000100000080200000000010000800000002000100000008000000000001020008000008004000000000000000000000000000000080000000000000000000200040000000400020002000000000000400000001000000000010001000000000000000000000400200000000004000005008000000000100000000000000000000001001000400400000100000000000000000054000000008000000000000010400000010010200000000400180000100000000008000010000000000000000000000000080000000000000000000008000400000000200000000400000080002000000010200000003000000120000000000000000000200000100000001200010040000004001000020000000020000000020080000100000000000010000000002000200000000028000000008011000000000a00040000000000218000000000000000000000000000040000000800000000008000000000000001000000080200010008000010000000000000004000a000000800001000000000000000000010000001001000004100000080000000000000008000000000000000000000000000008100000000000000001000006000000000000000080000000001014001000002001200100000000100004004001040800100002800008100000000000004190000000000800400000080000080000021400000008006007000000000000b2000002000200000000200004001000200000400004100002000004800400200020040080000024004000000000800800400000000000000004000000080020000000000000580000400001010000020000100000002000000000000008000000000081040000000000200200018000040000000000008000000000002040800000100000000000000000000a00000000000400000000100001000000000000000000000000002000000000000008000000004082000310000002200000000000040010008000000000000000000000000100000000010800000000000000000010000000880000020000200000420000020000080000000000000010100000000000000000200000000020040040000000000002001002000000000000200001000000428000020000000000000002101000000000000004020000404000840004080000000400210000000000002000004000400800008002000100000110008024000800201004000000080000000000010084042000000000090400000000002000020400000040000000008008100000800000420000080000004000040000000000000001000205000000004800010000000800002000000000000000020042020000000000000002000000000000400000000000001000088000020200000000000080200000000210000000000000000000000000000000000000000008000000000000000010000000000000000000000000000000180000000000004400040000000002010000040000008000000000000000008000000000801000002280000200800020002000000000000200100000000000000000020003000000000400004000000000000800008000400000000000000008010020000004000300000000001000100001100000000000008001020800000000400000000000100000b000000000000024000000001004000000000000000000400200800001002000000000204100000010000801004000000000020000000000002000020000000410000000200000000000002100000040000000000000000000000400001000000008000400000000000000080000080004000000000000000000001000008000220000080004040800002200000100000000000000000200000810200000000000000000000000010000000000020000204000000000000000000000000000000000000000000000000000000000000100004000000100000000000000004000041000000000800000002008002010040000000000000000420000000000000000002000800900000000001000000000401000000000008000002000010010000000000000000000000000000000000000000800000020100000010000400000000000000000000000100000800402000000000000040000000000000000002000000000000080000002000000000020000000000000800408004200000000000000000000100000000008000000010000000002200010000000000800000000000901000000000000000000000042004200001200000000000000040000000010000000000100000000200000000000010100000000800000108000030000000000000000000200000000000080000800000000004000020000004080c00c1000000000000000800000000002000000800200080000208000800000000800100000001000080000000000100010000000820004020004000000030000000008082000000400000008000102000000040010000000000000008000010000000060000020000008000000005000000000002000000040000000000020000008012000008000000040000001001008000000000804000000000000000000000200000000000000000080000000000000002400000080204008000002010001000000000000000000000000080001000000010000000000000000020000800020200000001800040000040004000000000000000000000000000000000000010080000004000000000000000000000000000000000001000000000000000000000000400001000008040000000000001000000000080000200000010004002002008000100000000000800021050000000000000000004010000000000004101000000050010004000608002000000000022000002000004000000000000000000400000000000080000000000004000004000000000000004000000000000000000000000000800000000000000000000040000000200000000000000000002000040580c00002010001000000000000a000000000000100001004000800000000000000000010000020004040000000000000000020000400000000200000000000000000008100000000000000000000002004400000000000000800000000080000003000002000000000000000000000000000000000000000000000000000000000000000080400000020000400100010000000020000000002020102000000000000000000000040000000000000001000000022000000008000010400000000000000000400000000400000000000000000000000800800000000004021000000021000000040022000000400000200000000002000000048000040200080000004080000000000040002001000000000000020001020000000800200000000000000000000000005000000000000002081000000000400000820000001000200000000211000000400000000000000000100001020000000000000000000000040004000220000020010000800080000000100010600001008000040800000000100000000000000000000000000008000000000044000001000240010000000000002000000020000002000000400008000000000000200020840010000000000000000002000841000000000000000000000000000000010008104000400000000002004800000000200002000000000000600054000000000a0000000000000080000000220010000010000800000000000000800000000000000100000000080420000000000000c0000000000000140800001002420010000800000000200010000004000000000000040020000400000024000000000000400000008000000000000020000000000004800000002000001000000000000000000001000400000000000010220c000001000000010000000000402000200000000002006000004000000000008080000000000080000000001000084040020120000000001000000000000000000000400000000002000000000010000000001000800000000100002000050000080400000a0020040000000000008900000000000000000100200110008000000000000000000000000000000040000000000002001008001000000000000000000000040000400000000000004000001000c000400000440020000000008004000000000002000000200000000000000080000000000018000800000000c000000000000000002008000008000001000000000000000002000002002002000000008000000000001000000000200000010000000000000080000000000000040000040000000000000010084000000000000080400010000010000000000000000000000004020000100000040002000010000000000000008080000000800000000000800000000000001000000000000104000000020000800400100040000001000000000010200000000000000000000000000800004000180800010000010000001010000000000000000040000002010000000000000000000080004000000000000000000002401000000208008000010000028004000000004000010000040000000000000000000000100000000000000010000000040030001006000000008010000000000000010000400000000000808400800000100000000000001000000000000000000010100100100000000000001000c00000000006500000004000080000000080220080000000200
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1285029887 4 lowWeights highWeights (1284505600+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1285029887 5 lowWeights highWeights (1284505600+i))

section Proof


private def parentMask : ℕ := 0x20800000000140008000040008000000024000000000000800000000000002100002100000400000004c000001000000000000000000000000004000000000000000000000024000008000000090000000000112000042000201000000008000000000001010000000000000000000000000000000000000000000000000000000028000000010000000000000000000000000020000000000000000040000000000000080000100200000000000400000000000008000000000000010001000000000000000000000000041000000000000000000008080008000000000e004200000000000040000000000000000000000000100400800000200000000400000000080000200000000000090000100000408000000000001000000000000000000000010000004010004000000402060080080200100010000000011000000000000000002000000000000000000000000000000000000080110000000010080000000000008400000000004000200000000400008004080000000000000100000000000000010000002400001000000000000083000022100000080000090000000000800000000000800000010004002000090008000400010040000000000008000100080000000000000000000000400000080000000000004000000000000000000000002000000000000040002000000002000000000001000000000800000000000200000000000000000000400000000000000000000100000000000000000000004000000000000400200800000000001000000000001000000000000000001020000000820008010000100000000000004000000040000000000000000000001000004000000000020000100000000000480000000000000080000000004040040000004000000000004000c0004000080000400403000400000000000000400000000000000800000000000000400000000002040800000000400000200000c0000040008000002800120000100100020080000800000010000000800200000000000000000000000020000480002000000000002408000000000100000002008000000000000000000000000000000020000000000000000210000000000001001080000040900000000000000001040010000004000200000200004001800000000080000000000000000004000002011200000020100200100000004400002c000000808000000000000000000000040000000000000000001000004020000104000200200000010000010000002000000000000000010000002000200000000000002000001000400000000000000000800400000000000400000840000001000000000000104000000880000800000000000800000000000000400104000000000000010000004410000002000000080000001000000000000000200000000004028000000810000080001000000000000000000040000010000000000100000000100004012000000000001000000000020000000000000000080000080000000200000000020040000020000000040000000000000000000000010000000000801008000000008000000000000008000000000000000000002008000002400000020004000800000004290000001020002400400000000000000000802800000000104000000000000000200000200000008000000800000020000100000000008000000000000040104000404000000000000004000008000000000040880000041000008000000001000400000000000002000008000000000100000000120000201000080000000000020200000008004000000000200010008100000102002000000000400000020000080200040000009000010000000000000000000208020002000000000002000020000010800020080001102008014000000400000004000000000000000081880000008000000000000040000080000000000220000002020001000000000000000000000000081080000010000000000000000000000000000000400008000000000010000000000000000040000000000000090000002000000000080000000000000000000000003000000008004001000000010800000000000000004000000000000002000020010000000009000008000000400c00028000000004004000000001800001000000080100000000000000000000000202000210000000000000020005000080000000000000000000000002000000000001000010000010808000000000040802000000008000001001800002100006000000000000808000000010001000000000000000a4000000900200000000000400000400000080020081000000000000201040000000100000000000000400000060000004200000010020010000222000000000000080001000100010000000000004010050000000000000000080000000040080000000001100000000002020000008000008000000000001000001000000000000400001000000000002000000000000000000080000100100000000100000000000000000800000010008080000000000000000000010000000000000000100000000000000000002000000000040020000020008020000000000000000010c800000000001800008000000020401000000000000000000100020080480000000209040000000800040000000800000020000000000000000000000000000000000800000a000000000000000300008200080000c0000000100008000001000000000000000000000800000000000008402000010000000000000080000000200000000000000004000000800000000040200000000000000020000000200000000020000200000080000000100000000000000000000000001100000010000000000000000000000002000000000000000000000020000020000000000000005000000000000008002000000000004001000000000000080000000000000000000000000040080120000000000140000000020000000200000000000000000400000000000000000000040000040002010011200000000000000004000000000000008000000000400400000000020000100080000000080000000000080042000022040000000022000010000000000000000800001001000200080000080000000000000000008000000000000020000000010004000800000800841000000800000000000040000000080000000008000000408000020000400000104000000000000002000000000000000040000004000000000000010800001202502000010000000000000005000000002200100000000000000002000284400000000000a0000000008010000000000200900000000000800040000010040000010020000100000040000000020008000000000000040000000000000000000000000000000c000000090000800000100080000400000000000000010800004000000000000000060002000000040000008000000000000000000000401000000000000000006000000000000000200000000080002110000040000000000000080600104000200000000000008002000000000000000000000040000000000000014000001000400000200000000000000000000000000000000000000000818000800000000040002000000200000400000000000000000000000004800000000000180000000000020010000000200000000000810000000000000008000000000000010000000000000000008044000410004000000001000000000000600000408004000000000000001200824000204000044000000020000008000000000000000400000080028800010000000004000000000000000000010008000000000000110000200a0022000000208000000c002009000002000001040000400000000002200000000000000000000001000c0000000000400212400000880240201000000400020000401800000000800002c000600800000000000000000104000000408004001000004000000002000400000000008840000000001080800001000000000402000010010024048000000004001101800020000400000000000001000000800000200000200000000004040006002000000000000000000000000004000000000001030000002400080010000008001000000001000010008000000000000040003000200000000000100800800000a0010000000000000080200010000800000002000000000000000000080020000100000100010010000000000000100000000400000000000000000001000080001000000000000000800800000000040000000000000000000020000000000000000000000000000000000000000000000004000120008080000000000800400000000000000000000002000004002000080000000008000000000001800000400080408200020000002020000000010008000020010001400004400020080200000220000000800001101a001000000000000000000000000000400000300040020802000000000200000000800000001000000004000200420000000000801040000000108044000040000084801008080000000000000000104000001000000000000000000000000032400040080000000000100001000000820080080000002202000000000c00200000004000020000000000000000008100000200010100080000000400000000000001000000000020000400120000000000000200001000000000000000028000000010018000000004000040200000000008000020010000800000000004000401020000000000000000000000000100020000000000001080000040000004800080000800a00040000000080000000400000000040000000000000104000021200020140000000000000000000100000000000204000008000000000000104c40000100000000200000080000000000000000000000000000000000200000000000003000000000000000100000400000000000400400000000000000000010000000040000880000001000200000808200000000000000100000000000001000000040140004080080120204000000022000000800000000000040008000000020420000040001080600000110010000000010040000002000008000000000100080000000200010100000008800420402000100000000000000000000000200008004000000000080020002200000a0000000080100000000010000000000001000002000000000008000014000000000000000000000000000008000a0000000000000a02000000010042000000104800200020000080000000080040000000000000001000020000000000000000000008000000000000000000000000000000000010000000000000040000000000008000100000000000000000000000400000000000080000000000000010400000400010000000480000800000000062010000880000400000000000000008180000200040800000000001100000008800020000008060000000000004400000000000000020000000000000000208022000004000000000000080000000000000200000000000000000004a20000800000012000000000012008000000040000000000000100408000002000000020800000030000000000020000010000000008000000024020000000000102000000000040040000000108000100000000020008040000004000000000880000012001100000800000004000000400000800000000210004000000002000000000000800000002000000000000400001000008001240000400120000000020404010000000001000004000000200000000000400000000800002000000012420000000000000000000200000000000000000800002001000000100000004000000000080800000000000000000000000000400000000000000000010080000000008000000100000000400040000010000000000000220008004000000100020080000001004000000000000800001000000000000000000000000088400000002808000000000000000000020000000000800000000000000000000000000080000000410000000000040200000000000000000060000002000400080400020000000040000000044000000000000010000000200000000040440000000000120000100000020082400000080010000000008000020000000000000040200000000000001010008008000004000104400100800400010000010000002000000000000008000000000100000004000020000003000002000000000008000000000000000000080000000000020080200001000000800004020001020000000000000400000000000000000004000000000110000000008000000000000000080000000008000000040002000000400000000000000000000000041100040000000000000800001000108001000004080000080020808048000000000800020000020000040000000080000000000001010990000100000040000000000008040000000400000000000000000000004001000000000000000008000000000000000000000000002000000000c010000000000000000000010000000008000000400000001000000000000000400000010000000000000000000400200000000000000000000000040000000000000000000030048014808000000000001060000000000000104000010200000000201000000000000400000000000000000000000000400000000000001000080000000000001000020000000004000200000080008008000000000000000180000000200020000000000000000001000000000000000014000000000000000000000000800000000000000800000c0080000200800004800041002010000000000400000080000000000000000040c00000000090000000008100000b00000020000000000004000000002400000000000001000000000000200000000000000000000010000800000000008000000000010040000000400000020080800020080000000000600018000000000800000000000090000000014000000000000000080000040000000000000000001000008800001000100028002000000804000000000000008000000a0000000040000000000000122000000000020000000000000000040010020010000000040000000000000100800000000000200000100000080004000000100000100000000000000000040000002000004000000000000000024100000000000000000000000020000100108200080040000800010010000000000000840000008000008010000000000002000000400000400100009000001000208200000000000000400000000000000000000000000000000000010000200000000002080000000000000000000000000040100100000000000000008400200000000000000200000040000800000000000000000000000000008000000040001000001020002000080400401040020000000008000000010400020100200100000080080000020011000000000000000000000020000200000000800002000040000800000000108000800000022000000002084000000000080000080000008000000800081400000000420800000020004000000000000040000000000400000004280000000002408800000000001104000000000200000000800000004040000200200400100800000000020000000000000001040002000001000400000000002004024000000000800000000000000000000000000000000000000000000000010000004000000000000000060000000400000000100000200100000000800000000100000200000c0000000000000000000000000120000000020000000020001000100080000000400020000000080000800000000000400000200000000000000000000800000000100000020000040000000000004000000000000400000000000000000080000010004000200000100000050000000000800000000000000000000000000000000000000000000000002020000008010000000000000000000400000000800000000000000000000000008200000001000010002000000000000000000000000000120000000200000000002000000000000000000000000000000000006000100000010200000000000004400000000000000000000000000000000000000001001000000000200000000000000400081000000000000000002000010004400040000000000002000200004400020020000000008800400000000001000000000000000800040002080000000002000400000000000200000000000000000000400000240000401000000000050280000000000000001000000000000000800000000200001001800020800000000000100000000000000040008000000800000800000000004020002000000004800000000200000020200044400000000040000000210008800000200000048000000023000000004000000080a800000000000002000000000000000004200000000000000000080040000000000000080000000000000000000000000010002000100000000000004000000800000000100000100000000002100000008000000a00002010000084000001c002000000000000180000000000100000004000000000000810000104000002000000000000000000000200000010000800000000408400000000013040000000000201010002000000100000020000004000001000000000000100010600200020001000004002001004000000000000800080000000000000000000000000000002404000000000008000000000011000c0000000000000100000004000000200000000000000020020040000000080200400008400000000008000100000004000008000040000000000400000000000000044000000000000220002000004000014008000c100000030000020001000000000000000000000000000100004000100000400000000000000000000000080040000100000040020000000000002000810040000004000001000000000000000018000010000480080000040000800200208040800000000103000040000000000000800000100011400400000100200001000000401800200100080007000080608000c000000000000000000000000000000080002000100000000400014000000000000040000000000000000000000001000080000400404002600200000840048000000004001000000200000000800000400001000008001040000001000200000004000002000000001000000800000000800000a0010000000012020000020004240000020000008020000000020800000800000000000002000200000004000004000080000010000000000000000000000000840000000004000000000000000000800000000000000004000000000000000000004000000404000400000100040000000001000000000000000000000000800800000800080004200000000004000000000008000000000000000401802402000005001000000000204000000010000000010400a040000002000000000000400010400000080000000000034000000001001000000000004000000000100800000000000000800008002240040000020000010800004000000000000000000001000008008000104400000004800c0000000010808000000000000000000000400400000211001001000042000200201000120004000000d000000002400000020080000002100010200020000000040800000800008400004000000000000000000400000010000800000004400000000020011002005000000200008000000000001000000000000000000000000000000000000000800040000800000004000000400000000008080080000000000008000000000000000000400000000000000002000000000000080000004000000000000010080000000002090000002000200010000001800880200400000000000401001000000080020000080000000000000000000000000000400008000000000000000000000800000000204000000000004000040020000000004000000000000020000000408000000000000800000000000080000000000000000000080000000010000100800081000002000000000000000000020000000040000201000000183000000000020200000000000040000000000010000000000000000000000000400000000008080082010000400400000000000000800000000100800000200000006000004000000010008000000006040000000500001000000000000000010000001000000010100000100400000001800000000000000400000000000000000020208000000000000000000004002000000000000040010000000004080000200000000000000000100000040200002100001000010000000000000000080000010000000000000400000000010800000008800040000000020000200000804c00000000210000000000008800010020000104000000000010400000000000002000000000100008000000200140000000000800000000000100000000018021000000002000000404000000000040000020000000000000a100002000000000000000000000000000000000000420002000002001210000001000044100000000040800000000100000000409000000000000020001000000000000000102600000002000000000200008000000000804200000000100080000040800000000000000000800000000000000020010000020002140080000001108100000000120068204000000000400800020001000080000000000000200008000004040000000000002040010000000000000000002200001000a0400800000000001080040000000200200020000000006000000200000000000010000000000000040004000002000008000020000000000010001000008000000000000a20012000000004200008080000040001008000200000080000000808000040004080000000000000000020000200200900000022050000000800100200000000000020000000010000000000000440000000000008408000000004001000002900002a100008880000000000810040000000010002000020000040000000080000200440010000000089010000000000220000000000200180000220000000804000000000080000000000140000040100000000000000000000002080100000000000000000000000000000000080400000000010000000000000000000000220000000000100080000800001000000008010000000000020000000000024000000000040020000000000100000080006020000000020000000010000000000000040020000000008020000000000000000009020000800800000000000010002000060004800080000000000001000020000000000044000000000000440000400004002000e000000000000000000042000081000000000000020000000400000000040000100000000000200000200000000000000104001100000000000000180000000000000000002102000004000000000000004000000000000000000000000000000000000000000200200000080000000800000200000000000010000000000000000000010000004003040080000000000000044080000020010400000000000008000040500040020000000000004000000000001220000010000000000000004000000000000000402000000000010000800000400002010000000000000000100000000000004400000001000000408080000000008020000000040000048000002000000400008000000200000000020000820200100000100000000000004000004000000008000000008000000000000000024000000080000000000208000000010041000000000000010000000000000000000402000000000008000000000000002200000000001000080000000000008000000800006008000000000011000000000002044000000000000800000800000000000010000000c0000000000010010000000000000001000008000000000000000000000004401000000000000000004028800000000000202008000000080000800000048000000000000000408000000020040800200100000000101000000000000200000000000400110000000000020400000800000000000000004000000010000000000000000000080800001000000000002040020000800000080000000000010000000000202000000000000010000000000400000000008000000000040404001008000000000000000000000000000000c0400001000000002020008000400009080000800001010000000000000000000000002c00004000000000040000004000000000000000000104208002000900000000001000000000000000000000000000100000000200010000000000000000000000020000000000002000000000002000040200400000100044410200000000400000000200000000200801800000000000004000000002000800010040000000040000000000000200080004800300000000000102000000420000000000000080000000200018000000000002000004000100000001000000000000240001000000000020020880020000000000000000408008000100000020040c0000000008430601010401000040014080000000000008000000001000008000800200000000000208800000020000108000000000000000010000000000000000000000000000000000004400000000002000040000400800000000001006000000000000000000000080008421003000800000004000000000000c03000000000000008000000004000000000000010000000000002000000010000000000004000000000004004040102080000008000000000000000000120001001000000008000410001000000000001000000402000000000000000000000000004200a004000000100008000000020009000000000000000000000000120000000000000000000000004008000010000800100000000000000028000000000000000000000080000000000000804080230001000000200100000000040000000000020000000010000100000000340801800000008002008000400020402100000000100000000100000020000000021004000904000000011400200000000002846000000000010000000000808000002000002000000008000400001003000002000014000000000001800004000000000000000208400000080000800400020400300010000010000010000000404800000200000000080400800000000080100000000000200c010000001004000000000000000000010000002000082002000000204000020440000010000008004012000000000000000008008000001000000200000001004800000000000000002004001000000000000000020000000000000800420000000002001000200200c00200000000002000000000005400000000042000100100000004000000000000000000008000000002001000200000008000000000001100000000000000002000080000080040000000802400000001000400000002000028400010000000000000010060010000000000000004102000000000c01000022000000000850001000100000000000000000010000000000400010080000008000000000000800008000000000000404080000010200000000080000800004000000102000000000000000000000000018410010004002020000000000004000000080400080000000004000000c080000000810000201000000400848010004000008002400000000020002800000000000000001040000000000000002000000000000002000001000000000000004000840000080800006000001000000400008000400000000000000000000000000000000080000000100000000000000000001400010800000000040000000000000004000000004000000000400800000040000008000000080000020000010000000000001000000000000001000001000900000000002100000000200000000800000000000000000020000000000000000001000000000100004c0000010000080000000101000000000000004000000000000808000000000800420000000000004000000000000400001000000000000010020000000000004000000000000000000000000000000000010000000000000000000000000000000002000100000000000800000020000000000000000240010000000000000000100002000020040000040004000006000000200000000000001000000000008000000000500000008000000000000004000000000000000000000000000080000000000000000000000000400010000000002040000080000000010004400000400000000000110000000008004010000000000200810000000100000000004204000000002000004800900021202090080400002042000001000000000000200000000000400000000801000100001800004004000000000a000000000000000000010000004000001002402000000000000000020000000000000609000000000000001080000000000000000008000002800080280000800000000210000000000000000200000000020000000000008180000002000840400000000008280000000000000000000000050000080000001000000000008004000010000000801008800090000040000080000000100000004000000000080120000000000004800001000000000400081000000000000800000000e10000800001000001000000000000000000000000000010800000100102008000001000000000000004010800000000000090000020c004000000000004000008000000800400000060800001800100080100000000000001400000000800080000000000000000002000000000500000000004000800000018000002000020000000480080000100000000000000000002040000000120000001000010000040000000000000000000000001009000000000200004000000200000a00000000000000020000000000000400000000100008000040202c00000000400280008200000040000000000204800000040000020008000000080080000010000010000000000000010000000020000000000000080002000240010000000200000000000041120009000040000000100000001000000010024004000000000000800000000000000100000040300000100082020200001000800200000000000020000000004000000000000d180000400004000402000280880000000100000004002000c0004000000008008000812810000000000400004000000000000000040400008000001104000000008020010000000024002000000084000000000000200000000c008000002008000200008000000000000400000000004001000000000000200020000000000000000000100000000000000000000100000000210000000000000000000000200040000044000082008020004000000000000000000000800000080000004000000000000800000200000000000000000000010010020002000000000000000000404000000000001000004000000208000000000000030008000000004000000000000000000000010003002002002000000010000004000000000000000000028000000004400400000011013000000000024020000080008c080200108000080004000400200000000080000000000010024002020100040004104084000000010010000020002000000000008004808000000020000000140204000000008000004200000028000000020004000000000000010020000000002000000001000020000000000040100000000000000000000000001000000000000a000010000000020100000000004000800000042000000800100100000800000000000000000404000000000000000100000400908020000800003000000000040400080000000000002120000000000020000000000000000000000000800020000000000000000000000000000000000000000010000000000080200000000000000000000000040000000000000000000000000000004020000000000000000000000000018208000000000000000800000000400000000040000000000040200020000000000000000000c0000000000100300000200002020400000000004000000000800000000000000004000000200001800000200000000400001800001000000100000000000000000000000100000008000000000000000000000000000400000000000000000004100000000000000000000000000048000000001000000100000100000000004000000002200001000000000000000000000008000000200000000000000000004000000800000000000002000000000400401040800000080000004008000001002000004020000100000400000000000000000002000000000000000000000000000000000000000000000008020000000000000000000000004080000000030800000000140000000000062000000200000000100000000010000000020000001008000400000000000000000000400281000000000000000018000000004000141000001040008000000000000000100480400048000008000001000040000000208000000000000000004040400002008002081000000000020000000080000000000000000000000800100c00000000004000000000000802000000000000000210000010000000004000000002001000000000000800000002000002000000801000020000000000000100000080000000000000001000001000000104002004000000900000800000000000000000000000010000408000020000000000000000000000008000000000000040080000110040300000800000000020000000000080204000000000000000001000000000000800000000000000000000000000000000000000000000000000100000200000000000000000000000100000000090000028000000000000000000000100008000020000400008000020002000000000000000800220000000002000000010200000000000840000001000008000001000010000000004000040008400000008000400000400000000000000000000000000000000000000000000000000000040020400000400010000008000000080000000000000800000000080006000000001000002000000040001100000000000000000000c000400000000000043000040000000200024000000000004000000002000000000000028000000000001800000000000000000000000000000005000000000200800000008001000400000800000004000000000000000200000000000000000000000000010000000000010000000400000000000000000000008000000000000800000400000908000000020000000420010010000000800000000460000001000000000008000800000000000000000000002000200810000000000c00000040000402000000800000400000001000000008a00080000010000000004000000000000000000000000000000000401000000000000000080000000000000000000100000000000000100000000000000000000010000000000000408000000001080000000040000000000008000200000000080000000000200000402000020000000000000000000040000000000000000000000500000000000000c00008000000080000000040000000100000000000a80200000000000800000000100100000000000000200000000002040000000000000240010210040000001000000000000000000010020000000000000000000000000800082800000100000041000000000040000000000000000000000040000000000000200000800000200000000480200000000000400000000000000000000120000100002010400000008000080400000000000400000000000080000100008000008000000000002024000040000024000002000400000000401000000000000080000000000000200000000000002002000000000000000000004000000000000000000800002240000000000000010000000000000000000000000080002004000000000000400020000002000000000110000020000000800000000004020000801020000000808200200000000000000000008400800000000001000000005000200000980000020001000001001000000600002000100001000020800410300000002000000000000400000000002800000080000010001000000000000000008000000000000400000008880400000000000000000000800000000000400000000020200010000204000800000020000100000400000001000000000000000808000001000040000000000000000004000001800000040000000000000100000000000000000000100002000000020000200010008000000000000000000000000000000010000000040000000000000000000400000000000000000000000000000000000000000400000000000040000000008000000000000102400000000010080000000000000000000100000000402060000000000001000000000001020000000020200000000004000080001000000000000000000000000000000000010008004000002040000000000008000000000001000000002008000000c00000080000000100000000000000000000000040100041000000000000004020000201200800000000800081040000020001000000000080000000000010440000884000000000004011000000000010100000000012000002020000000000000000200080000000021000088000000000001800000002012004000000000004000000200090400000000000040002000000008000000010000000000800000004000000008000800000000000000000010000000080000000000400000200000000000000008000020000040000004000400000000000100200400000000000000000000000002086000000000000000010000e020000000000000000000000100000000100000080000000000000404000000100000000000080040020000400020000000000002000000000800044004001000800000001000000800080020000040800000004000002000400a000000002000000008000000000000000000000004c0000040000000040000800000000000800000000080000000010200000000028000100000000090000010000010000000001000000000000000000024000080014000010400a000400420001600802000000000000000000000000000100000000020000000100002000200000000000000000000000000000020000000000000000188010000000000201000000080040000800000000080000400000000000000000000001010808000080000000000000000000000008000010000800000000000108401000000000020000000000004000000001000000000000800000000001000010020004000002000000000000000000000000400000000000002000001004800000000020000060002001000002002000000000000000000010000004000800003002000200000400000000040000000080018000000000002000000000000008200000200001000000000800000000000100000000004000000080000000800020000000880000000000000000002400004000000000000800000000000000000c00000000000000000000100000000020000000002040010008400080000000000000000008000010000000200000000000100000000000000000000008008020000000040000000000124000008000010000000000001018000000000000008000000080000010000400022100840000000000808000c0000000201000020010040000000100200000000000000000001000000000801000801000000000002000000000100400040000200008000400002002000000020000000000000000000000000000000000000002002000000000010000000400000080080000000008200000000002000000004000080000000000000000104020000001040000200200002404000000000000800000001000000000044000000000004010000400600400000000000000000000001000080004000800000000010000000400000020100000000400000000000000000800400000000000809000000000000208000020000008000000010000000020000000000000001000000008020100100000000001000002000000040000000000000000200000020000000102000000080000000000000000000000000000000080000010000000000000040000000110408000200000000000000002002040800000010001020020000000000000020000000000000801805000000000080004000000200000800000000000000000030000011000080000002002001080000000100000000000200001004000010000000000000000000000000004000000000000002000000000000800000000020000004000100010000080000003020010000000000000000800000000404000040000000000104008000008000001010000010000010000000000000000000000000002000000040000018000000000001042000000000000000002000000020008009001001000020001000000000000002800600100000010000000000000020000008100040020000000844000000204000000000000804000000000100000400000000000000020000080040000080000000002010000008000048000001000001000008200000000100020000080080000880800010200008000001000080004000000000000010000010000802001001004100100000100000400000000002081000002000008000000000000820020000000006010400000000400000000000004000000000004002100010000080000080040100080000009000000001000040400000000000000000000004200000020280000000000000000000000210000000000000800000000000100000104000000000000400800080000080000000000000020000008000000080000080000010000040000002000000002000000000000200000000000020a000000010402402000000000010400000400000080000000000000000000000000000000002000000000000020002000000001120000000010000000510000000000000000000000040800401000000004010800802008000000001000100000000000000000000280004108100000000000004000000000800002000008008002000000000900080280000800000200200000000040040000400000000000000000008008000800400000000000001000000000800300000000000201804080000000100000000000100001000020000008002000000000000000000000000000000000000000000000010000000220021040000000010008180000004200000000800000000000000002000000002400000010004000002002000220002001800000000100000000000000000400000000408800000000000080000400000400000801440000000000000000000200000020000000800000000000500000000000000000000020002400000000100000400020000400000800000000005020000000000000000080000040000000002020000000000040000010000001020000000004000000010000c000000000040000000000000000400020000004000004001000000000000000000000000000000200400800800080000004000000800010000000002000208000001400000000000000000000008002000000000000040100400000000000000000102000000000000000000000040000000020000000000800180120004000012000022000080000000400000000010040000020010000000040000000000000000084000000000800000100400024010000010000400040200000188008000000000000001002000200000008000000000000010004006001000000480200000000000000200000201000000001c001090000000004000200009020080040000004000000000000a004000000000000000050000000000040010400020001000001000001400000000000004100018000000800000820000200000004484000000000000000000000000000000200100000000410000000000040000080000010110000000002020000240000000100000000000000000000000000000000084004009000000040800000080000000001000010000000000000000202000004000000008000011000001000002000120000080000000000100000000008020400000080000080024c00000000000208000000000120000000080020000000200000000002000084000000008048000000009000002000200000000000080000000020000000000000000000800401000000100000000020000000000010000000010000000800000000200000000800200800000002000100000040000002000000000000000000002020910000000000201000000100000004040000200222800420020020040200000100000000000004090000008000000000000000200010100000000800050e0000010000c000000000000000400000000100000000000000000000000000000000000000000a000000000800080000000040000000000040000000002000000000024100000000000010000000200082000000000000000000000800800000080002000000000200400000000040000008000108000000000000000000005000000000000200040000000000800000000003000000001000100000400080000008000020000008000000000000000000000100080000000040000004000000200000400000080008080000000000000040000000000000100000000008020000001002000000000000800200200010014000000000000020092400000000010000000000000002400000100000000000002801010090000000000008001800000000003000000000400014002002000000800200a0004000040080000000000000000200000000000000100000000008408402000000000080000000010000100000800001000400000000008084000000040000010000020002402020410002000000010000000000000004000000000000600000000000020000002000000400000000000000000100040000000220000400800000800000000200100000000080000000000000400000000020000080000000000000008000000000010000a000200000000000800000000001400000000800400000000000000406000000000000010000000000002400000100000010000002800000010001006000080000000400000820000000010000100040010000000400000001008008008401201400000000001800000000000000010000001000000000000200000800000a2001000440100000000000020000000000000000000010013400000180040200000008008000000000003000000000000400000000200000040000004804000100000b00400020000000000000000000049002000200000400000000100000100000000000002400000800000080000000000100400420004000004200000400000000000080040000000000000000000800002000100000000010300000000000000800000800000100000000400000020000001020000000800200010100002000001000000000204000080000000000000000000000000000080000004000000201000000000042000000000000000000000000010000800000000400000000020001000000000000080000004000000002084800400000000000000000000040000000000820000000008000080000000000000022000000000000000000000000441000000000001040000000000200100c0000000002000000000100000088000020000000201000000000048000001000000040000000000000002000002000000000001000000000000000000000000000000000000000000000000000008000a0000000000400202000010000040000000004000220000000008000000000000000000000000002000300002002000000000080000010008000000000001080000000000000000000000109000000200200000000008040000200020040000400000000200000080240000000040000000000000800008401000100401100000100400000020000420000000080480200120010000000000000000000000400000000000000000000000000008000000000000000100080000000000000000100000004400401000000000000000000200000042000000000000100c4002000082000000000400000a0000080002000000000601000800000440100000800000000000000000000800000000000080100800020100020002000000000080400000000010000080401080000000000010000000200400040000000000008000240000800000000020080000000000000008000800010400800002020000002640000000400000000080000000000400000001000000080100400000000000000000010100008000000000000000002020000000000000000000000021001086000000000001000000080000012000000000000040000000010008200010200000000000000000000000000000000000020020000000000000000100000000004000440020400008081000000144000000000000000008010000000000000001000004000020080000040020000000000004100000000004000040001100000000010404080000000040000200000c08000000000000000001000008004400002800002000000008000200000401800000000001000000420000000300002001000000040112001000002000000000000800000080080002000020000000400000010004000000000000000000000000000000200040000800020000000000200000000000040000000000004020009000000000000000000000010000008000000000000800000200000400000000000000500100400000020004000100081000410000001000013000000100010200000420020000000002000000002a000008020000000000002004000000100000000000008104088000001008000200000004000000240000800004001000000100002000200000000008000000000001000000000202040000000000000003000000000004040000010000000000008000100000000000000400004000080080000180000200000000004005200100000000010000002000002002008000010000000000001000100400020000000000002000400000120000000000000000000000000000001000008100000000005200000000000000800000000200100000000000000000000040000002001002840000048040000000001000000000000000a0000022000000000000008400000802001000000000008000040804041200000000000100000000000020000000000400000000808000002000020020010008000004000001000010000b0000000001000000000000000001008000000008200000000000000800000000000000000000000040000000010000020000000008000000000000000004000040000000000001000400000210000080000000000000000001800000000000002000800000000000080000000000080000000000000000004000000000000000000000000420000002800000000000000000000000000000001000000000402000004000800021000000900010000001040000000000200000000000000000201000000000600000200000000000000000000044020000001020004100004000000000c001000400000800184040000080000800000000001004000000000000010080800008000054000000000000100000010008020000000020000000020000004000408400080010000020000002000404000210000100000080200000040000004004000000108000020000020000000004000000200009000080000000000008000400000000000000040000000000040000000000000004004000000200000000008000000000000000000000000008004000000000000000001000000004000000008000010002000000002020000040000001000000000000000000000000000000000000000000000000000002001100800000000002000000010000000c000000001000001000080000000100000000000000000000000000000008020c0000000000000004000000400000000120010040000000000080000000a100000000000004000040001000a0000000200000000004000100000400100002000000000000000000000000000080002020000000000400000000004400000000000000000001000004000000000000000020100800000400001000000000400000000000080000000000000101000008000000000000080000040000004000000000000000000000080000000000000200000040000848000000100010000400020000404000900000000000a00000000000400020000000001002080000000220000000000000000000000000000000000000400000000400000000000000004000000004002200008000000000000200000000080080800005000000100800000010000000000000000010000000001000000000080080000204400000000000000020000000000000020000400003000020000000000000000000000100000000800000008000000008008140000020000004000000000000000000000000000000080040000400000800000000000000000000000000004000000012000080000000000040000000010000410000000000000000400000000400040000008000600100000000000020000800000000000200001000000000800000000600920008000000000000100000000000000800000000000002020000201010000000000000000000000000000000019000004000000004000000080000800000020000000000000040000000002002000000000000008000000020001000000000000000000000200000000002000000000000000040000000000000000000000000010008000000000000900100000000000000000000000060000001800002480000000006000800000000000022200040000000000002040800000000002002000008000000400000000000000020000000000000000000000000000000000000000010000000000001000000000000000004001000010210000000000000400040a0000200040400021880040000200000000020010000000024000000010040000000800040040000000008000100800800001020000000000000040000000000000000500800020000010400000000000000002000000000080000000000001440000010020200000800000000000000010000000100000800000000800000400000100000000000002000000008000000000200224000005000004000000000400020000000000200000100000000001000000200001000000000000000000000000000000000020000400000000200a00008040000000000448000010000120000000004000000000000100000000000000400000000000080000000000000004004000000000001000020000000000000002200000000808000800200000000000000000000000000000000000080000000000000004000000045000000000000000400000000000020000000000810000000020000000000040000000402010000008000020004000000400000000000001000000000102a000000000200000000000002000040080224000000000000300000001800000100000010000010000000000000000008000000000420000000000000040000008000000040001020000000000004000000000405000000001000005000000044000000000020a10000000080400000000000000800050004000000002000040000800c00000040140081000000000100000000008120080008000120000000000000080000400200010100000000190000000000010200080080000004000210200000000040000001000000200000020000000000000000000000000000c00000000000000000300000002000001400200800400200000080040000020c000000000000000000810000040000200000060010000040000002000000800000000000000000000000010000008000000000020000000000000080000000004010000000001000000000001000004000000000000000000804000080000000000000840000100000002000000000004400082000400000100008001000000100000200000000000020080000000000000000000000800001000000000001000000008000000000000200000000000000000000000000000000000000000000000000000000000000000008004000000000000000000000040020080010800040000020000200000000400000000000040000080002000000000000010040024000000000000000001800000000000000400000000000000000000000010000000000000000080040000000000000004000002000020000000000040000010008000000000000000080000000400004000000000000001000400808004008000000020010002200206012000008040600000100000000000000c00000000000000000600000080000000000100200000000000400000000004080000000000008000000000000804000600010000001001000080000000000000000080040100000000002000000800000000000a0280000000000000010000000048000001011180028000100000404000000000084000000000000000000000000008000000000000020000000000004000000800000000000000000000400020000400000200080004000000000000400000000000002000000080000000000000000000100000000000000000404000040000000c0004000000008000410000000000002001000020001000000008000000000400000100480000000000000000000000000000000000400000000004024030000000004000000008000008240000000000000000000004c000000000000000000000010000000800000000000000001800000020000000000000080000000008010000004000120004000000c04000004000003400200000000600004000001000410100000040000001000000000001004000001000000000000000001444000000000000100010000000000200000000000000801000000000800000080000002021000044000400100000000000020400100000000082000400000000088081000000000000000000000000000000c0000000000020102000000005400800400000010000400100000000020000000000000880200000000010200000000000140000000080002000000110080000000100080000000000400000000020080000000000400000080000000000000240200010008040000000000000000000000000400020000000080000008008000840800000000200000000000000000200000200100000800000000000100080000000000000000042000000000000100000000000020000000002000000000040012000100000024000000080000000200010000100000000040000000024004000000100000000000000002004000000008000000000000000000008000000000000000000000000000000000000400000000004200000010000000000000000102000000000000000000008000000000000000080400000000000000000100000000001000004000200000000080000000000000000400000000000040000000808000010000002000000004000400000020011c0000000000100000200000008000000010000010000800000000100000100000a0008000000000000020000000040004000000000000010001000000000200000000000800000000000000000080000200020000000040000010000010000000000102008000000000080001000900000000020000000000000080000008000010008000000000000002000200000000000000000000000100000000000000000000000000000000080000800000100001011000800008000000080000000000040000040000008100008000000000008003000000004000000000000000002000000000000010000000000000004080000000400000000040000000800000010020000800000010000000080000000080041000000000000000000000000000000008200400000000000000000000000000000210100000080000080100000000010800000000000001200008000020012000004020000000000000000000000000200000001020000000040000000000010000000004020040004000008108000000000000400000840100080000000000000000000000000010000000000000001000008000000400000040000400200002000000000000000000000000000180010000080004080000000a0000100000020000000400000000000080000000000000840000200000001000000800000000000000081000000040000000002040000000000000000000000010410000000000040000400000000000000004000000000000000048000008400000000000020100000000104000000c02000800000008000008000000004000000080000000000000000040000000000400500108000000800010000000020100010000020000001000000000400001100000000000048004000010000220000000000004002000000000000080000000020000200000000440040000004000100000004804000100000000000000400000000000000000180400000000000040000000080040000000000400200000000084000000000008100000010000000000000080080042020000000000010000000000000000000008000010000000060000000000004100200000084020000000000000000000000200000000000400000000800040010000000000000000020000000000000000000220001000040000000000000000481000000000000020028000801000800000000000000000000020000080000010000010000000000000400000040100c0020000000004080000000000800000000000200000000000000000140000a002004000000020010000000400000000000000200820401000000004000000000041010000000000382000020000000800141000004900000000a0002000000000000010000000000000080000000005000000000000000000000000000400000000000000000100000000000040001000040400000000000000002000000000000000800000000002000000000000040001000010020000000000000002000000008240000040000000000000000000000000000000400000000000000000000000000000000000002000000000000000000200001000000000802000000400100200200000000000000200004000000000200000000810000000000000000200000000000000040000000004000000000808000000000000000000000800000000000000010000004000000000000000200000000000011000004002000000100800000000000000100000010440000000000000010080000000000000400000000000401080000000000200000040000400000000000000080000000000000c00040002000020000100000000204c20000000000000000022000000802000000008000500000000000004010000000000000000000080000000000000000080011080000008000000040000000800000004002000000204000000400000000000000000020100000000800000000000000000000000000000000000000000000210080900080400000208000001028040020000200000000000000c000000000000000040004040010800000000000102000000000000000000000000000000000200020800000000000082000000000010000800000000001000000008000000800001000000000000000200001000004100000000400000040000000000080000000100000000000000000000000001000000020000000000000000000000000000000000000000000010000002000008240000020000100041000001000800004000001000400000400000000000000000040000000000000000000000400102000000008000000000000000000000000000080001000000000000000000004800000000000000000000084000000100000000000000000000000000040100080000100000000002301000000800000000000000000080080000000000000000000000000000008000400000000000002040022100000000400000020000000000000000000000800000000000000100001000000000210040100000000000010008000010800000000000000000040000000000000000020000040000408000040000001000000020000020081080400000180000010200018000000000102001800000060001100000000000000000004000000004000400000000010140000000002140000401080000021000000c0000000020800000000000080000000000010000010010011000000020000000880080300000000080000000000000820000000004000010060000008000000000000000004000900000000000000000802040021000000408000000080001000000000080000400001000201040000000840000000000002000000000000408000000000000000040000002000000000001000000000000000000000000000000000000000000000000000000000008000000000000000480000000000000000000000000002000000000000000400000008040000000000004000040018000000000000000000000001004000000000008800000000080000000000010200000000000000100000000000000001400080000000003808000000000208000080000000008000100080000000420000800201022004800000004200100000000c0100000010000000000000000000400000000000800000020000100282002020000000120000040208008000000090008000000040000004401000020000081004000000000000c00000000000400000020000002001008094000000000010040202000000208000000000050000000000180000000100000000000000010040000000000000000000004088000800000000010820802000000000200001000004001000000004000000000000000000000001014040200000004000000000000800000000400000000000000000000000000000000002000000000000000000800000000000180000000000020008000000042000004000000000000000004000000100000001000000001300800000000000000040000080000000200200000000088800000180000002020000000000400001000440200000040000040000000604014008000000000400100000000000008000000000400001000000000000000100000004008004000000000024000000a00008050020052000802002000000000800400000040000000000008300028002000000400000000100080000000000000000000000204000008004000000000000110008080060002000000200101000004042020000000000408011000000001000000000000000000008001000000000080000000100000800020000000002000000000000400000080000000040000000001000100004400000020000008020000000100000000200000000000000000000000000001000400001000000140000000100000004000000000000012000000000800000100000002080000000042400220004020200040002040000000002002010000000000000040000000000028400002000024800000000000000040000000000020020100000000004004000000000010010000000018000002008000000408040000c00000400000000044000004000040000000002000000000400000001000010000800040020000000040000010040000000000000000000000000000008500400012000001080400000000200000000000000000000008004000040000000100000000000008001000000100000000000000000000000000000010000000000040000000000000018200000000000000000000000008000010000000000000000082008000000000000000001008400000001000000040000202000000000000200000000000000000000800000002080000800004080000082000000808024004000000000000000000002000000000000000828000000000000000000812080000001000080002000000000000000000000008000000000000004000000000000000800000000000000000000010002000000000000000000000000200000000000000080080000400801000000020002000020004200000000000000000000008000208000000000400088000802000000000800020001000000000000000100000000000200400000400000884000081000522000000200000000000010024000000200000000080000020004020000000000000000000020400000000000010000000002000010000000000000040006000010008000000000000000500000004800000000000000000100100000800000000000020008000a08000040100002800000000020108000000010010080024011088000400000040100001000108100000200001000000000000010100800000000000002020010000001400000000000000000000800000000010000008000000000800000000000000000000000000000000000000000400000000080020000000008004000000000000000000014040000000000000000004000000000000000010000020000020048001000000000100000041000000000020010061000040000000000000000020000040000000000040004000000000000000000000000000000008010000000400000040000000800048000000000000000000000100044000000080000010000008000802009010000000400050000000000000000000000001000000004000100000000010000002028002000000000080000000000010004000000000010010004100402000080010000040000002000000000000000000000000000000000900000800048061000000001000000000000044000000000000120000000000000000000400020000200000000000008800000000000000c11000000000000001000000000000000000190000000000009000004000000200200000000000000000000008000000000200000080000200000000040100000202000006000000010040022800100080000000200400000010000480000000010000200000008004001000000000400000000000000000000000001000000000080008000048000000000080000080000000000000000120000000000004000000000040000000000004000001000800000000000000100000000000000000040002000000000000000000000000000008000000000400000000000024000000000000800000000000000040022000800000000000004400000002000000040032000000000000208002000000000000000000400000000000800000900000004000000000000020000000000000008200000100000000c00000000000900000000200100800200000000000010000000000102000000000000000000900000000440010040002000000000200400001100000000000000004280000400000000200000000000040000000000000000200000000400000000080008000000000010000000000000000200000080000c00040000000000000010000020010800080000000000000100040000000000000100000000200020080010004800000000000000080000000020002200040000000140000040002800800000001a01001000000000000000000040000080040000000000000100000000000000000000000000000000000000000028810000400000080000084004000200004000000040000000000800000002000000000000000000000000400200000000000200000008000004000000500000000000400040200000000000000001000000400080000000140000009200000000000440000800200000000001040000010040000000000000000400000010000008400100000000000000402000000800080080000000002000000000000000001000100000000000010000000000040000000400060100000000000022000000008010001000001048002000000200002000000000000001110400000010000800020000000000000800000000000000000000000000800000000080000004000000000000000040000004000000000000800000000010000000220800000000000000a00000400000000000001080040000100000801000000000000000000400000400000a010080000000002008002000001000800000000000000010000001001000040000000404010100000000800020000200000000000000000000000080000000000001000000000000000080000010000000000000008010040000000000008100000000000020010000000000000002100001000000001000000000000000800000000000000000000100001000000000000004000000000000800020000000000020000008000000004400400000040000000824000000000000000104010020000000000040000000000008000400002000002000000018000840002001000000000000000000000000808000000000000000002000000a000000000001000000000000401000080002084000000001000000800000040000000008000000004000400100000082400000000800020000000003008000400000c00000000200000000010000800000012000100000020840000000080002000000001e0040000480000000000000000000000000102000000000020000000000000020008009000000000000002000000000001000800000000100000000100000020000000000000000000000000800080000000000000000400000800002204000000000000000010000000400000000000000000000000000080000000010000000000008000040080000020000000000004800000000401001800000400000000000020202000800c000000004000400000000001000000080000000000200000800000000000800000000000000000004000100000000000000802000000200080000000000000000000000000002000000100010000010000080000000000000000082000000000000000002000000000003001000000000000000000000100008000800000000001100000200004004000010800000800004000022000010000000000020010000100000010000002c0000000008009000000000000400001040000000000000080004800221000000000000100000000000200000000000000800000400200100000400000000000000000000000000080000000200000000020080000000010000400001100000000000000080000800000020000000040000000080401100000000080120000000800000000000800000000001000000000000000000000000000000000000000000000000000000000000200000000000000000000000000040000000000000000000040000000000000000400010000000040000000008000200000000c10020000000000000080000000000011000000001000400100020200000004000020000000020000000020000000000000000800000000000000004000000800000000000000000004000000000004000000002413000001002000010082000000000004000000040400000000000000008000040000001000000100000020000080000000000000002000000000000000120080001008000001000000040000200000000100000011000130000000000000000000080000002000000000000000000026000000000400001000010080000000000000000004000000000004011000000000000044000008000008800000020000000000004000000000000000000000000100004080004000000000008105002001000000010000000000000800010000002000000000000400012000000000002009000000000019400000000000001000000400000200000001002408000000600000000040000000000040000000000000000040400804001000000100000000000000400000040000000040080000000000000001000400000048000040040000000000000800200890000000040010002002000000000100002000800800000100040008000000000001000400000000000000002090000004000008080000010100000201000020000040200000001200000000000100400400800000000000000000004000000011000002000100000000000000000000000000000100001000004000000000000000000800000000100000000000000000000000000000000002000080000000000000100100000000000000000a000020400000000008000200020008000000002046000020000080000000000000000000000000000000000000400100000000000100000000008000000000000800000000000000000200000008004000800000000000100400000c100000000020800800000000000040000000000000800400024000080400101002200040000000000000000000000000002400000000000001400080000000210000200000002011c40800000400000000208200001200000000000000800000000000100000000010000008082000800000000000800c00022000000000000000000000060400000000002000000000000000000000002000000000000000000000200000000200000808000000000100000000000000000000000000000000800108000000000000000000000010000000002000000000002000000000008000000400004402800000000020000000004000000014000000000000000800000000000c080000000000000000020000000100800010000000004000200000000010040001000002400001000100000004000000000000010004001000000000000080000020000000011009080024000000000000020040000080000900000000010000200000000040000000080008000080000000800000000000000000000500840000000040400080000000180000000400008000004000000000000000080000040000010280009180001000000000600005000001040080000000200000008000200020800000000000400200000000000000880000000000100000000000800000000040000200000000100800040008020000000020040000000000000000200000021000000080000000000010c022010000000400008000100000010000100000840008000c022000000000800000100000000000000000000000010000000000004000000000000010000000000002000000000000000000004080000000010000001000000000000008002000000000100000000100008000000000200000001000004000000008020000000000080100000000040200110000200000008008000000200012000080000008040000000020008000000000080004008000018004000000000000000000000000002000010000200000200009000001000000000000000000080412210000000040000000800004000000000000008040000000080000200000000000000802800080000100000000000000000000000000000000401000000000000402000000000001800000000400204000080000000001000008400000000000000000000000000000000000000040200001040000100300010000022100c00000000004120008020000000180004800000000400002040000080000400008008000400000000002000000000000001000004080000000000000400000200000300001000000010002000200008000000000000000100000000000000000008000000000000000000481000800000000800000100000004010000000000000000000400000000000100000000200002000000000084000000400000000020002200080000080200400000000200000000000040000080000001000000000000000000200008008000100020000010080000400000000000000080000001002000020201000000002010808000000000000020008002000005001820080400000002000020000000400000008000000000000040000100000080002038000000000000000000000000200000000000000402004000010004010000000000000040000004000008010480c0000000000010200000000000080a000400800001000080000100040200000020000140802000801030106020000400000810000001000006000008200000000000000200400004020000004000000000000000002000000000201008000000080001000000000000000010000000000000000200000000000040000000000000000400c000020008000004800000001000000000000004020440000000800001010400000080120000000000004200040000000000000000000000000050000000000003004002000000000000000000000040010000000000100000000000000020020000000000000000000080200000001400060000000000000000001000020000000000000800000000008000004000000004000000040000000080000000000000001000000004000000840000010000000000003200000000400000000000010000000000000400002000040001000000480000200000080000000000400000000010008100400000000000000040000000000000100000000408020000004004002000000000010000000000002000000000040002000000000480000000000400000004800020000000000000000000000000000004200001000000001800000000000b0000004009010000800000000800000000200000000000000012000000000000000000000000010004006000000000000000000c00000000000004000040000000000000101000000000000000400000001000000000000000010000000040000000000000000000000000000001000000000000000100000000000000000000000820000000240000000001000000000000010000800010000100010000000000000020280000000000040000020000001020002000080000000000000203002000800048000000000000000000100001000008020000004040000000000800000000000000000100080008000000000000c21000000020000200020000000040005000000401000000180080200000000008000000080000000000800102000010200000008040000000001000100800000000020000414002000000001000000000008600000000000000000020000000040000011020080000884204400480100000800000000400a0200040000000000000000800000100200000000008000400010000802002000080100080000000100000000000000008001000000004080020210002000000000004000000000400000000010000000000000000000000000010000000000000000001000002020000000100000000a40200000000000000200000000000402000000008000000440000000020000000000000000000000c00000201000000000000804020010000501004880000010008010000200000002a00000840000002040100000000504000008000a400000000400080000000000002000000000800000000000000000004010000004201010080080000802000000400900000000000800000000040002010100000000401000800000000040000000020800008000008000001008008210000200020020081000a040000100000000040000180200000100000000041020000000000200400000000000000000100000000000000800000800000100000000000000000040000000000002200000000000001000800200200000000000004000000000c40000020000002000000080005c0000012080000000000008000000002000004000000008008400420001000000000100000000000000004000008100000200001004001080000000011000000000002002000000000080000010000100000082000010004000000000000000000000541000000000040000000000000400000004000000000000000000220000000060001000900000000011000000000004000004004000000000000080000000400000000000000000000000000000000800000000000013000000000000000000000000001000000000000000808000200000000000000000800000100001000800200000080000400000000100000000004000400000000000480a300000008800200000000000000004000000000000000440000001000000000000005000003000000000020000000880000010448000000000008000040002000000000020008040020002001000000108001000000000504000000008001000000000000300001000200000001004800000002001c0a000000000804400080000190000000000000480000600000000000840000840001202010008020000400800000080000000200008080000000800101000004108000000000500022000000000004000004004000200180010000000000002000000000000000000400000000004020020000000000000000004000200000011000000000000002000008210000000200000040004000000008000000000800000000008000000000000000000000000000008000000800000000000000000000000000000000000000000000000101000000000000800000000000000020800000000820000000000000080000000000000200000000000040000000000040000000000400000000080000001000400000000000000000000000000010000024000204000000202000000051000000000000000019800200000000104000200000000008004000000000000001000c0000000000000010000000000020010000400000000000021000080000000200000200000000800040000000000000000000001000000000000000000000000002000000008000000802000280000000500100000000400000000000000000010000001020000200100002000400880c0000000004008000000000800000001002000008002000008000004000001000000010000000000002000000000200000000000004020100000000800000000000002008000000000000100014000000000000000000000010000000800000000000000000040002808000000000202020000000000005001000000400000008001008000000040004000010000000804021000080000200000000000100010000000000002210000800001400400008040001000000000100000000400020200000000000400000000400001000000002c00200080000000000000000000000000000100000020000000000000002000040000000000000300000080000020000000000800400000000500000100000040000010000080000002000800000004000000000000000004000a040000000000000001008000000000000000020000000000020020004000040000020018000000000013000000000004008800000800040000080002000000000000400000020000080000000004020000000000000000001008000000001200000000000000800000000000000000000100104040040002000000000000000000001484800000000005000000000000a0a00100000000000420000000000000000000040000201000000000040000200020000120001000000800000000040200001000008000000200000020100040000000a000400020090000041000004000020004000000000100800000000000004001000000000000000000000000010000000002000000002000000800000020000000800020000002200008a0000000400000000000000020080480000010000001080010000000080000800000000000000000000000008020000000000000008202000240001020020000100004000000020800000004400000000000000000000001000040000000000000000040000000000000000000000800000400000000000000000000010000000000010000000800000000000000000400020000000000000000000000010030000000802000000000000040200000008040000008000000000000000800000010000400000000000004010000000000200000000003020000000008000000000008000000000000000000100000000000200000010000000000000000000000000000000000000000000004180200000000000000000000020000000100000000000000000000000010000020000000004000000000000000060000000000000000020000000200000010000002000000000000208013000000001800080000000000000040000000000008000020040100000202010000200000002800000000000000000200000002000008000000000000000000240000000100000008000000000000044002001000000000000000081080100000000000040048000000000200010000000000081010000000000008080008000000000000000800100000000200022400008000000080000421406000000404400030000008000002100200000000000400000000080180000000000000000000000000000000000000000000000002000100000000000000000100200000000060000400008000000000200200000000000010000000000000000000000800000000000100000000210002008000000000000000000000000000000000000000000008000000001000000800000004000000001006800008000400020000008000000000080000000002000004080000000200800000000000000000000000000080000000000400300040000000000000000004000002000000840000000000000000080000020000100000000080002000206010000000000000000001000000000000000000004000000000000000000200000000000040000000002000000000000008000000000000002000000000000d0080000000008000002060000000840040a0000100000000000000000000000000400000000010800000800000000000000000000400200020000000000080000000008000000020000020000000000004000000008000080000000000000000000200040000000000000200000000000400000000000000400040000100000200000000018001100000004000000000000000000100220000200000008080000000000010000000400010000000400010000002308000000000000004000000040000000020000009000000000000000000000042000000000000100400040000044000040000000000000000000001000000000100000000080080200000020004002400041500040100004004000000001000201002000000c00011000000000000000004000000010000900000410000080020000c0002001000000300c00000000020000000000609020004000001200188400040000010000000000000000000000001800800004001010002000000020000c000000000800000200100100044420000000008010000000000022000000000044000000000000000000000000000000000000000000004000100000000000000090a000080000000200000000000040800000000000000000000000000000000080000000002000000200000000080200000000000000000004004000100000100000000000000000000000000002400010100000000000000000008000000000000000000200000000020000010000000004000000000000000000000400000000800000200011000080000000040000000020008280000000000004003000102000000000000000000002000000800000000001800000000200080200004000000000000000400000040004000100000640000000000001200080000000200000000180008010000000000000008002080400100000000200010020010004000004000000000040010000000000000000000800200000012000000000040060000000000008000000000000000080000000000000000400010008000000000800000000000000000008000808000000000000040004000000000000000008000000000001000000000000001000000000800000000000002000040000000400000800000000000002210000000000408000000000000000000000000000800000020200000480000000000800040002400000000000001000000000000000000000000000000000000208000000000000000000000000000040800440000200000000000000800800000000000000000000009000000000000008000000000000010000000082000000000000000002000000100010000100000000000090080000000000000002002000000000000000002000a000000000000000102000000000000200020000000004000000000000001401000400024000000010000120000000000000000000000000000000000000000000000000800000000000080040000000000000000800000001000200004000000020000018011200000020000020000000000800100004000000001000800002024000000000000012000008000002000000000000008000400100000000001000000800004001000420000000080080080000000000060000000000024080000080000000044000080204000400002040400800002100000000004000040000000000000100001000000020400001000000008000000020000000000000000000200200000020000000001100000000000000000000000000000000000000000000000020000000800000000010002000000050000420000000000000000000010000800801004040000000000008000400000000000000040000000010000000000010000000000090000000000000000000000008000088000000000000000080000000040000400000000102000401001020000040000210000000000000000000008008000000200200000800000000000000008000000000000420000000000004000100100000000000400400040000080080000000088000802000001000000000000008000000000000000000000000000400000080008880020000000800000002000004000000800000000000200000000000000000000000000000000000000000000000000000000000000000000000400000008000000406000200000060000000000040200010000000000040000800000401000001080010002002080800000000000000000100000000200000001000000002000100000000000480040000000000000000000100000800040000480000000820080040000001080000010000000000000000000004000000000000000080204000000200400000000004400000200102000000000800000040800000000020000010000000000000000000000100000000000000000800400200000000000000000000000000000000080000000000000200270000000040000000000000000000000000000002000000000802000000000000101000040000400000000000000000200000000000020000002000000008000000000000000080000800000000000400000000000000800000000000000000000004000010000004000000000000100000000000000002000000800000000000800080000800000000000000000000000000000100020400010000000401000000000003200000800000200120004000000020000000000000200000100200800000000000000000010010020000000040000000000008000000000480001400000040040000000000000000000040000004000000000000000000008000000048000000000005100400800000000040000000000000020004000082000040010000400020002400000000012001000000000000200000000000004000800000020000000400000000000000000000000000000000000000000000100000000020200008800100000800000000020100000100000000044000000000000000000000000000000000000004000a00000000080000000000000000100000000000000010000000000000000084000500000000000001000100080000000000480020000008000000410000800001000000000040000000000000020401020000000000010000000020000000002000000000000080001000080000000000000400800001000000200080000080000000044080002000000100000000008020000000000000020000001000000000006000000000000000000000000000000000000000000200200000000000000000100002008000190000000000000000080000000000002001020000440000000000400000000800000000000000000000000020000000000200010000000020800000000000100080000020800000000000010004000440000000080000104400001000000000800002000000000000000000041004000001000000000200000040004020000000000882000240100000000000004000000000000004000000000002000008000000182000020000800400000000000080010000000000000000004000000002000010000000000002000028000000000000000044000000400000000080000000000008000000101000000000010000000000000200080000000001800000000000100200000000100000000c000084000000000000000008000010000000c200000804000840000000000000000000800000000000000000000000000000000000000000000004060000008000000000000804000000000204000000000000004000001000804000000000002400240809000000000008000000000000000000800000000008082001000800000400000000002000000120000000000000200000000000000c00000000004002108000002100400000000408000000001080000004000000801000000000081041020000000080004000000000040801000000000100800000200020002000000800000400000100000000000000000000040040002220000000808000400000000000080001000002000200180002000080100000000000001000000000240000c000000200000800480000000000000000000000000002000001000000000000914000020000200c000002000000800000000000000000001010000000000000000002400000008000000000800004060001000200800000000000012018160000000400060000000400002000000000000000000000000000000000008800000100000000000000000000000008000000000200000000400004000000000000010000000080002004000000000000000001001000000000000000000000000020000000200000000000000018000404000800000000000000000030000000000000800000000000000000000000010000000003000100000000000000000000010000000000000020000000000000001000040000000004800020000c008004000000000000c00000000000002000000000040001000004000000000000000000000000000080000000000001000030000804000006080006010000010000400000000000000000020000000400200010000000020010040000000000000000000041200000000000000028000000000000000000010000000800000000000040004000000001002002004001000000000020040000008000000000400000000000000000000000000400000004000000000000000001000000800000000000000000000004000000000000010000000000000000800200008400000100020000000000000400004000000000000800001008000000000000400000000000000000000000010000000000000000800000000000002000180000000400002000000000000000000000000000000020008080400000000002000000080000000000134000100000000000000000000000000000001000000000000100008000000000000000010100000000000000000000000000000000410000000040000000000000020000000000000000000004020000000100000000100000000000020000000000000000005000000400004000000000000200002000000002000000000100000002000042000004008040000000001000088000100000000000100400020008000040000840020000200000000080020000000011000000000004000000000400000000000000000000000410000003000000000000000000000000000020000100100010600400000040000000000000000000040000040040010000000000020000002080202000900000000004010000140000000000100000000000000000000000000000000000000202000000000400808000040000000000000000024000000080000000000010000000000000000000000200000000400000000000200000000008020001000000000000100000020000000000000000000000000d0000000000008210000000000000080000038400000000000000000104000000800000000800000000003080008000000000000000084000000000000040000000000000010011000000100000004000000000000880000000000000000000000008020400000000000000000004000201000100000008000100000000000000000000000000400c000000000000000000200000000000000000000000040000000000404000000000080000010100000008000000400010000000880020000080000000000002000001000000000800000000200000000000000000050000000000000000000800100000000202000000000002400000000000000800000000001000000000000000000000000000480000000000000000100001000000000080000000008000000080000000000000040200080000008000000000000040000000040004000000108000000000002000080100b000006000000000000000000000000000000000000890000000000000008150000001000180000000001000000000000000000100800020000020000000000420020004000400010000000040000004040001010000000000000040000000200008000000040000000000000000400000800000000200000000000000000000000000000000040020000000000000008000000800000000000000000000200000a000000010000000000001000004000010000000000000080000260000002000000000000100000800000000000002000000004002404000000000100000000000200000002000000000000000000008100800000000000000000000000000000000000200010008400000000000000000000400000200000020100000008001080400000000080000000000000800000000400800000000000000000040010020000000500000000000020200000400000000000008000000000000100000004800800020080000000000000004004000000800000001000100000040000000000008004000000000000000000100000000280000084000000c00200a000080000800400000000010240002100088000000d0000100022000000008000000000000000000000000000008000080058804080001000100080201000030000040000080008000004000000000000050800800004002000002000000001000480800000000008000000000000000002000000000400200880000810000000000002000000010000400000000000000000000402000000000000000000020020020000000080000000440000001000000000010000000000040800000000000020000000101400004000000008000000000010000042000000008000000000000000004000200000000000010100080400000000004000000000000000000010000000000000002000000020000080010010000100000020010020010000000020000004000000000000000008000000000000200000900204000000000004000400000800000001020000000000000000040000002000000000800008000000210001000010000000000000000000000440000000000000000010010000000000400000000000000000000008000000800000800200000000280000000001800000010001000001000000400800000020000000000040200000000000104000280a088300000400020000400040004000000000000000000002060001000000020460004000000000000d00020008000000000000000000000020000000000000000000005008800000000000000000000200000400000010000000000000004002002002000006008040040000001000080040000001000000000010000000000005002000020000000080400080000020000012040800000008000002000000000900080000000000010000000000001000000008000014000100004000800000014000020000040000000100000100010000001000080000000004000300002000040040010010000000000000000000000100040000001008000000008002000100000020000040010200000002000000010000100000000009001000000000000084000300008000801200000000000008000000800000000000000000080000000000020000000400800000000000000000000800000008048008000000000000040080000020000000000000000904100000000010000000000000000000080008402000000820000000000000000000000000000000000008401000000000010000010004000000000048000000000008000000000000000000000002000000000080000000000020000000090000000010081000000200000000000000000001004004000000000000020a00008008000000000200000000040000000100000010000000000000100000000000400400800004000280000000004000004100000000000001200080000000000002000000000000000200040040000000000000400000000000400000000000000000000000000014080008000001840000000200000200000040009000800100001004100010100000424040000000000000001000000000100000000000000000000080008000000900a0000000000084000400000080200100000000240000030010000000000000000000000000000400000000000000000000000000080000200000010004000001000c000000000000800000000000000000000100020000000000000802000000000000080000000c0000000000020440000000000040000100200000000400042000000000000000080420000000000000020050000000000080000000002010000000000000000000044000000000000000001000000002000000000000000000000000001000000000000800800000000080000000000048400000045000200000400800000000008000204000000000000000001004000040008040020000000000000200000000000000000000000000000000010000000001000000000000000000000004000000008000010200000000200000100000000000400000000402001000000800000400000000000182000800000000410200000101080040c0000000000000202000000000040000000000000800000000c000000000000000000000000000000020000001000000000000010140000010000000000008000000000000020000000800080000000002000800000000604100000000014000000000000100000000000000000001040000000000000000000002000000100010008000000000009000000000040000000000000480000000000040000000080000000000000000000000020000000000000000040001000820020000000000000014004002000000000000000220000040021000200000000010000000000802040000008200008000000000801000000000000000040000000000000000000000020400010000040000020200000000000000000000000000000100400000008000000204001000000000004101001200000000000000002000000004000000000000814000400080002000000000000000002004200000000000090042000000008000800020020000802000000000000200000000000480000000004000400010188080400000000000000200000100000040000800000000000000000080000000000000200041000040040000100000000000200000004000000040000004000000080000000000000000000000000880000000000000000021000000000000000000000000001000040000400200000000001000980000000200010002000001001004000000000080000200200000008000400000000000000000000080000010000040820002000000002000000000000048002000000200000000008050400001000020000000000004000400000040000000000000000000000200000000020100804000000000300000000000001800800001000100000000440800004000080000080000410000000000000002000000000000000000000800000000000000000000010000400900000800000000200000000000040000000020000000000100000200000000000000840000000040100000000008000000000080000000000010000000000000020000000020000000000000000000000000000000000000100000100010000000000000040000200080008000000080000010024020000000000000000000000000010000000000000000004002000010000000200000040000000000008042000100800002008000001000000000000000000000000008000200000000000000040000000044001000000000000010000000000000000000000000010020040400000100080000000c0001400200080100000000000400000000000001000800000000200000000000000000000004000004040000000000000800000000000100000000000000400010000000000000000008000002000000000000000100010000000000024000880000000000000000000000000000000000020000000000080000000100000040010000000000000000000040000000000000000100400008002000000000000000000000000000000000800000000000000000000000000400000000000000000000040001100000000800000000000000000000200000000040000000020000000002000000400000000000200100021100000000000000000010000000000000040008040800008001000000000000008000000000000000000000040200a00000400000000000000000100000004800000010000000000400080000000000000040010008000000001000000000000000000800000040000000800000100000000000020000000000002111004000000000200020000a40a000000000000030000004002000008820000000800000400400000000002000000040800200000001080001000000004000000000208800020000000800001000008100000000000000000000000000000020004010040040020208000000000000000080020000000010800000004800060002000000000208000000000004000000000000200000800002100000000000000020000000000810000800000000000020000000c0000200080200002080000004000000004000000400100000000000000000200000000000400000000000000000020000200001010000000800000000020100000800000040000000000018000000000002040000000000408000000000000000800000100000000200000000000000000000000400000000040020000000000002000002000000000000000000800010000000800000000000420401100000000000000080020000000000000000000801200400800200000000000018808000000000100000080000000000000001000400006400000018000200000002010004000000000008000800200000000000000000040000000000000008000000100d00060000000200004000009000000000040100000000000080000008080024008800000200080004000044010000010000000000002000001000000000000000000001a000000000000000000000000401000000008000000100000020000004000804000008010080000040002000000000010000001000000000000000000008000000040400000000000100000000000020000000208000000000000000000000080000000000000000000000000000000000000080000040000000000020010000000002000200000000000000000000000000000004000018000000400000000002200000000000000001000000000000000000408000000000008000400000000000000000800000200000000000000000000000000000000000000000000900000100400000000000180000000000000010000000000000000000000000001010000000002000000000810000000002000080008080002820001000800000000100100000000000000000401208000008000001000080000000000000000080000800001244200800000000040000040000000000010000800000000000000100120040000000040480000000200090020000000000000020000000004000001000000000000000000000000020000000100004010000000400000440000200008008040400002000000000200000000000008000000000004400200000000000800004400000000080000020000000002000000000000020000000000000000000000000010000000000000000008010001000000400080000000000200000001000008004000000000800880000000000040000000000000000000000000008088000040000000000000000000008000000002200000000000000800000080840000000000400000000011002000000410000000001000000000000000000800000000000000800000000000a00000000000000000100500008008000000000000000000000000020000000000000000240008000000000000008000000000000000000000000102000000000800000000000080001010000000000000000002040000000000000010000000c00000000000008000040000000004000000000800080000800000000000000000200010000000000000000000020000020000000000002000001000000040000000000008010000000000000800800400000000000000000001000000000000008100000000100000480000208000000220401800080000000100000000000000000080000000000400200000000000040800020210000000000000000000000000000000000000000008004000000004000000000000000000000000000400001000000000000002000800000101018000000010001081000202120000011000010000040000000000000000001008000000040004000000000100000000000020000000400000000002000100000000000400000000000000000000000c00000000000000000000000204000000000002000001000000000000410000080000000000000000000000000000000000000000000000008000000000480000000000000000000000008020000000080000100000000000000000000040000040000040000000000000040000000000400002010000000000001100000420080000200000000000001000400400000000000040000004010011000000020000000800000000000000001000000000000000002000001000000008000000000001000000000000000000000400000000040000004000000030000000a00000200200000408002022000000000010001002000000003000010000000008004004004000000001000210000100000002000008000100000100400800002000000002000008100000400041004440000000000080000000000080004000001400000400000380000000000008888020010000800000200000000000000000080000000000001080000000000000002000000000000800000000000000000000000000800022080080002000000000100400000008002080000000000000000000080000000000000000000000010000000000000000000000010022104002000810000000000000000000000080004000000000000000000000004000000000300000000000000000000000000000000000000000000001000000000200000000000000000000000000100200000a20000000000000200000000020008008001000000000000004000000000000000000401400010000000000000000000000041800082010000000000008000210000001000024000000000600204000000000000000000004000020000000000200000080000000000000000000000000000004020000000200010000000000440000000000100100000008044020000000000000000082000000000002000000000020000000000002000040120000008000020000011000000000100000000000120800000000000000080000000000102000000000000100020000000800000400200000000000000001048000400000000400040000000000000000400000020000000000100000000000000020000000000000000000000000000000008284000030000040000000000000000000000280040000000010000026c000000000000002000020002000000000001400000000001000080000000000000200080040100000100080000400200d00000000a00000000004042000000000000400010400040002000000000100000000c010a00000080002000000000000000000400000020000002000002000400000800080000000000000000000000000000000002000000000000000000000000200000000000000000000000000040000000011100000000140000000000000040000002004000000100000030001000001040080020010000000001080002804000410000001200010000000000000040000008000008080008000000000001880800100000000000000400000000000080000001000020400002000000000000100000000000080000000000000000a200400000000000000200000040000008000000000009001000000000000000000000000000100004000000010400000000000080800000000000002008000000000408000000000004000000000000000000000002001080000800400010000000000002000000080200000000010000101010000022000008000000400008000000000000000000000200000000000200801000000000000204000000000000806000000000100000000008040000000000010000000000000000000000002000001020000000000000000020010000000040000000100440200000400010000000008000000000000000000001000000000004300000000000001800000000000100010000001000000000000000000000002040200000400000000000000000001008000000000000000022100000000000010000c0000400000000000000000000000500000100000000000000000200000000000000000000400000000400300000000000000882000000000100000100000100000000000000000000000000000000800008000008000001021000000000000000000000000000000200000000040000040000001000000000000000000000000200000002080000800000000800000004000008000000004000000000000080000000000000008000000000000000400002000800080080002000000000000000010000000000000000000042000400004000400000000000000000080200000040100000080080000000000000000000000006100400000400010010020000000000040000004001000100000000000030400402000000000080000000000028000008000c8000000010080000004020001000808000000000000800000020004002000020000000000000400000800001000000003000400080000400001000220000008024c00000000000880200000004000000000000000000000200000000000100100000000000100000002800000000000000010000000040000000000000002000000200000000801000000100000009800000000800000500000001000020040000020000000000000000400008010000802000000040000000000000100000000400020000000020000000000000000080000000000000000000400000000000000000000000000010000000020000000400000400000001000000000000084000000000000000000000000000200000000000000001c0080000040000040100000800004200000401100000000000000401000048000000000000100000000000020000000200000008000000000002000000004200000000040000000044200000010000000000000000080204022000010000000000000000020000000000000080110040002010000820000102000000008000031010000020000000000008020c00000008020080000000004410000000000000000002000080220000000000000000004000000000000000000000000000000000240000000200030102000040000020004000008000000000080000020000000000018004000800040000000000000104000000000000000000000000000100000000000000040040a080000004000000000000200400002000000800000000000002000004000004401008410080000000002000010008080000000000000000000000000000000000040000000000100102010000000020000000080000000000000001000000500000400000000000000000000000000000000000204100020000000000040800000000000000000130000000000100000020000000000000020000000200100000100010004002000000000000400000804000000000000208000000000000000000000010000000100040020002800200200000008000000000005000000100000000000082040100200008200000000000040000800000000000000000000000000000004008000000000000004020010000000000000000080002000200000101000002020080000020000208000000000100000000080000000000800010000000000050008000000000000000000000000000000001800040008000000000020000030008800080012200000010040000001000000010000000200000040000000000040000000000000000000010c000000000001020002000000004080080080008000000000000014000108000000000010040000000040000a00000000000000000000000000000000002000000900000800040000000100000000000000800200000040000000000000008000000020000000a4010000820000000002000000000000000000000000010000002020004001084000000000a04400000000000000000080000000000000000002000000000000008040000000001100000000000000200000000000000008010010000000000000000000200000008040000001200000000200000000600000000000000000000000800002000000012000200010000001000000008002000000200000000400002000000000001000000000000100000000100800000000000000000400200000000000000000000000000010000000800000000000000000000000008020000000200000000200000000028000000000000000000000002088000082080000100010040100000000000000410000800000000100800000000000001000000001080000080008000000040000000000000000000000000000000000000000000044000000000000100000080000130000280000000000000000000000000000000008000000200410410000001000000000000110100040000000000000040000000000000008000000000002820020000020004010008000140000000000010000000402010820001000103000002204022040000208800000000000000000000000200010000040000204000010000001004800040000400000048000080000000000000000400040000000000000000000000800800421000084200100080002000000010000000031000000400000010220010000100000000000000000000001000000800000000024000810000000000000000020200080000000100000000000000004102004000080000008002004000001000400100080100000200000200000000000040800040000000000000000000000000000009000000000001000000000000000000200010000000000000600000000000100000000000000000000000000000000000000000000300220000000002400082400800080000000000040000800400020000080010800010000000040000006003108000000008000000200000000000000000408000000000000020000000000004100000400080080000008004000000000000000000000000000000080000010800040000000200008000040010000000002002000000000440000000000000100000000000021000000000000000000020400100000000000000000000400000040000000000008000000020800040000000000000000040000000000000000000400000000404030000008004000040004040002008100000100000100400004000000000000400000000800200044000000004000002000000010000000000000000100000040000010000100000000004000000100004000000000000000080005000042080200000000000040002000010001000000000000000008080040000000000a0000800000010000000000000000004100000000200002000000000008008001000004001100000000000000080000020000000200010000001040400000000008000000020000804000002000000000200001080000200000000000000000300000000000000000000000000000000000002400000100000001000800000000000000000000000000000000000000008000000000000000000000000000400020000000200000000040000000000000024200000080080100000800200000000010000000000020008000200082000000000040001000000000100000000000060000000000008000000000000000080200000800000000000000020000040000030000002000000004000000000000000000000000008000020000000800000000000000000404400000400000000001000004000000800000030000100000102000002000000020000000000000020020000000000000000000040000000000000000080080000000000000040400000002000000020080000000008000000000000000800000000000000040000000011000400000000000000000000040000000000000000800003000000000002000000000000088000800000000000000400200000000000084000000000000000000004040140000000010000080008802000000000800000000000000040000000000008410001000000000000080000040000000000000002000000000000000000082000000000000000000001001000000044200000000020000000800904000000000400000000000000008000000000002022800000000200000040000000000888800000000000000080420000000000006000000000400000000000000000000000001000000200000200400000800040000000300000000000000000000080000000000000000004400000100000004000a8020000000000000000000000000001000400400000420000000100000002002010000000080400000000400200000004000000002000000000000010000000000000003100000000008000000000000002208000000000008000000000000000000020000040000000008000000001004000000000000000000000000000000800200304000200000000010010000000000000000000100000000082000000000000000901010000010000000000000000008080000000000100000200002000000100100040000000010000000000080000010410001000000001002801000000004000200100000800000080000000000000000004000000100002140000000000001000000000c42400000000000100200000000020000031000002600400080080000004410000000002000000000008800000080000000000000000060000004800400110000c00040020000210000010400000000000000000002040010200000000000080800000000000100000000001000000000002000000000200001800000000040000000030000000010100000000000a0010000010040010000800000000000000000008008003010000000000008800100000000000100080000000001000402000000008000010000004020000000004014200200000002400800222000000002000c000200014001000000002000000000000000010000000000000200002001000200000000020000000000000000000000000000004000000001000c0000000000c0000000000008000840000000100000000000040000000102044000000000000000400000000000000000020000000000001000000400000000000000000000000080000002000800001100080000000008010000000000000000100c080000000000000000000004000000000000000000000200000040004000000080200000000000000002000002008220000000000000000000000002000000000001000100010000000000002000000000000000400000000000004000000000020000002200000000000000100000000320002001010000800000000400100000000002010000008000000000000080244000000080000000000088001110000000040020000000000000000000020000040200880200200100800000002020000000000000000000000000800000000114400000040000000000000100000000080000000002000000000001002000020000000028000000200200000110000005000004100000000000800000000000010000010800024041200000000008000000080000040000000400001000000000200004000100000202000000401000010004080200000400000000000100000000000000400000000000080001000080001000100000000000000400000100004040010000400000010080040000004000000100400400000021040000000010044200040000000000000000000080001100002240000000000000000000400000080000000000010000040000004000000100800000000120000000000010000400400000000000000000800860008020040000000000008000000000004000012000000000401001000000010000000000000040100020000008008000000040000000d00000010000202000000000820400081000000001000000080000000002000040000010100420080020400000a300000000004030000024000804000000304000d000000000800020010000000006000040000000000008000800000480000000400001000000002200220000000000040000000010400000000000001000002082400200880000000000010002001000000000000000000000000004010000040000000a00000000001000000000802004080000800000800008000000000000020000400000004000000000000080000400000800028003000000000000a0800000000000000000000000001000000000000000000000000000000800800000080000000000000000000000000040000200000000000000000080010002000000000000000001000000000100000000400000000000000000000008000200000008000020000000020010008000000400000000000000000002000100000000010000400000000044030204000008008000000000000002000000080000120010004000000000000000041000a000100000000000000000400000080000023000000000400280020080810050000000000002080008002080000000300100000000000010000000201000040000000000008000002000000800403000000000000140000040802000000000002000800000000400000000000000000000100800000000000400000000800080000041000000000000000008000000000000000020200000000001940000800c00000100000000408020000100000000000000100000000000000004000000000008000000100000000000110800000080000000000080200040000020040080000000000000000000000200000024008a0002010000000000000080000000000000000000000000000001000800800040030000080000020000000000000000000800000000000000004002008000000c000000000000000000100088300000040018200000001000080000000000000001000010100000000004100020004000400000000010004000000002000004004000100000000000080102000000010000001008000000000008000000284040000022000408000000000000000001000000000000010000004000000000090000400000000040080000010008000000000008000000100402020000000000004004400000000010000000000000020100000000000004000200400000020012000000000010000000000010000100000001040000000000008040041000020000000084010000080404c000008000000004008000000000800020080000080000000000000000000000010400000200000000200000020000000000000020004800000080000100008000040000000001000000000100888000000000000004040200000008200520000200000020091100000000010000000800000400000000000000000000000000800008800000000000022088000200004400000000002000000000000020000000000000000200044000040000000100000000000020000000000000000000000001000000000080040000000000000420000000080000000000000000010000000000000000900000000000108000004000000000000000000000010080000000000000020000000000600100000800000002000240000000000000400000000000000000210000000010000000002880000000000100000000000000008030000080000000002804000000000000000040000000003400000000000000001000000482000000000100000000400000200000800810800081002090000000500c010000001000401000000000200100000000000000400480002000000001200000100080240000000000000000000000000000000000084000000000800000000020080002000000080080002000012000002000000000000000000000000800000000000000000000000500000002000000000010000000020000000800000000000008008010a001000000000008100000000001000000000001000000000020000001000000000000000000000200000000002000000000000000000800000000000000200000000000000000080000000080001000001800000102000000001000000804000000000010000000000000000040002000000400000000000800006100000000800000000100000004000000040002022002000800000000000100000000000000040004000410000001000000000000480020000000021000000000c00200c0000020080000000400100000000801000000800026004000041000000c00010380800000000060000000000008000018810101000080000000000000000000000000104000000000000200000000000040040010000010400300000004000020000000000000401000200080020000000000000081000000000010000000400000000001004100008000810010000000000002000000a0000000000004000000000000000000000020810000000820140000000000000400000040000000000000000000000000822000004000000020010000000000000000000000000000002000000000000000000000000001000000004200010000000400000840000002000000000000040000000000000100001800000000000500000000000000000040804000004003000000000400020000000000000020000000000000000300800010000004008000010400000000100400000010400000002002008802000000000043001800000000000000c8000110000020000000102000000000000000000002000000000028000000000000008000000001000000000000400021000080000200010004110000020440200000000008000080080000000000000000010000000080000000080100400000000000401000000000080040004000000000040000000000000100000000000020000000000009204000000004000000000000010000020001000000000001040000080000104000000000000001020000000000a0000004400004883000020000000a484000000000410100000040008040001010000000800001300000020000000000020000000100000000000040800000000000002800440000100404000100400000000010000000000011000000000002008000090000000000000020000420020401000000000200020000000040004000000208001004400000000000000001000000820000000010000050204900200000002000000002000008102000000081000000000200420000022000042080500600080010000080000000000000208000000022240000200000000200000000002000800000000000120000c0000000000020000000040000200200004000400000000000002002000000002000000000000000000080200800000001000000000000000000000020000000000002400080800000200002000080000000804000000000010400080000100000002000000110000000000000400000020000080000010840201000000110100000008000020040000020000082000c040001000020800000000400000000100000000000800000020200200000000040000800080000000000000000018000000000000000001108020060001000c0400000000008000012000104000000001004000040400080000000001080020000000228000000000000000001040010000000000000400000200080200000010000000000000040000000000008080000000000200000008009001000300000000000000000000800000000000004080000000000048000000000000000004004000000000800000040000008000000000002000000000002000000001010000000000000000001003400001000000800000000001000000200000000000000000000000800000000014000000280008000041000040000000010000000000080000100400060000000100220100008200402000404004080000000000000000000040000000000100002000000801c000800010004840000000000088000000000000000000000008000004020000080000010000000000002000080040040040008000000040000001001000000000000000002000000080400000000008000000000004020000000000000000001000000000100000080008000000000000004000000000040000008000000000000000000002000080000001000800000000000800000004002000004040000000002040000000000008000800000000040000000010000000000000000400000000000000002000000000000000080040000002000000000400100000c000c00000040002000040000000824000000000100000000004400000000000000008400100304000000000100000000000020204000000002000010000044000000080800010084000200002008000040000000100000010000020000000000000082000001004010040000000000080000400000000000000000000000000040020820800008000002000800000c804010000000000000080000010008000000000000001200000000000884000000000002000040000800002020180040080040020000000010000000000000004140010000000000002000220008400001000080800000000010000010080002082000100a0101000000004800000000200000040000001008000080000000000040080100002000000210200060000040004000000004000040000000000400088000048020000200008000200040000128000002000000000000200020500800400808000000000100000000004000004000008110080000000002000800000000002800000000000000000000000000000140000000000800100400000401020000000000000000000000000000000000000000008000000000000000100200000000000028000100000000200080000000000100000000000000000000000020000000000002000800000000000080000000000000002000000000000000400300000000002000000002004410000000000000000102080000000000080000000000000280000000000040000000540000000200000001100000120000000080440000000000000100000200400220000400804000000004100000000008000040000000000000010008000000000002b00000200000028000000000a09100410010000000000000000001000640000000000001040400000400200400000801028000000010200a020000000000000000a000008001010028000000000405020000800001020040008000200000000004040008010090012000022200202000014008040040010000000000000000000800c000000000000051080000000000200800000000000900000000008000000000000000000000000000000000000020000000000000000000000000000400030000000000000000004000000012000800000000000080080000100400008000000000000200000000010400000000000000000000001000000000200000a00400002000000000080000040000080000000000000040080000000000000001400000000000004000000000010800040013000000000001000800000000008000020010012000040000000000200008004108000000000000200000000000c00401000880000000004020000002080800200000008200000000001050020000008000200000404000208000001000020010000200140000008008000010000020000004000004000000810100800804100100008046000400040000000000000800000000100104000000000001000000011080000000400004000004000002800080080000001000202200000000040040000010000000000000000000120200080008000000008000000020000000800000000080000000000001000400000000080000000810000000030008000000000101002800000800000000000222000004000030400000000000000024010000040008000000c0000100000100000000000100020000000800080000000000200010000020002082000001000000000000010000008000000000004000220000452000000100000048001002004008000000000000020000000000024200000000040000c0004002000010000000000100000000000040000088000000100000020000000000200080000000000018010000000100000100400100000028000002000040000021008000000000000040000000000000000000000000001000000000000c0000000000000204100080008040000000000000000000004320000400000000000000000000000002000004000400040040000000000000008020000000000000000001000800000030101000000000011000000000010001000002000000000000000040000002000000000000880000100000002000000008000420000000000800000000040000000008000800400200001140800000000000002000040000000000000280000600080a000000000008000080000000010000000000000020000000000000481000040000100004000000000010800100000000018008400000800000000080000000000200000000000000000000001000100800000012080000000000008000000001000800000280000000000082000000000000280000000010040000000008000000100004000000001d001000000000840000020010008040040100000a000100002000401001400000000002000000000004100000000000000000000001000040000000004200000000000820000900020000000010000000000000000000000003004000020140000000080004000004000000000000200000600000800000040001000000000400000100080000000802000000000a88008000001200000000000000000010000000000000000000000200420040040000000000000000000000000000000004c0020200004000010002000000000008008000004000001410000000100000000000000000000000000001002000000080000040008040008000000120000080000406008000000000000000240000000000000104000004800020020000000208008000000000000008000000000000000000400000000002021000000000000080000080008000000000010000000000000002000000c0001000000001200000000000040004000004000000d00004000000000000800200000000002000100000800402000004000000000000040000020000000002000000000201010400880200000001000004000000200040000000000000000000000000a004000000000000010000200004002000000000040000001420000020000000000000000020408008002000000000000000000000e0000000004400284000000080050000000000800000000000000000000000020060000810000040202000000000000004000000100400000000000000804000008020000000000020200000000004200040000008002800080000200180200000000000000000002000000000000000000000404000008000001008000800000200404000000000200000000004000000000000000000000000180000008000000000000000048000040000401000000020000000000000004000000000040000000000080110000000400000080000100000040000000000000010000800000240c0000200000010000000000002000000200000000000200000000900000000000000080000000800000000004000000000020000000000020000000001000800000000000801000000004000000000000000000000400000000000100000000100020800040002000000004002008020000000081000000000000000000000000000000000000000000024000000000800000002000000000000000100000000000400008000002000000000600800000000000004000000800000000000020000000000000000000200400000000000900000000400900040000000000800000012000000000000000000000000000008000004204000000000013800000000004000100000000020000000006000000000000010000000a00002001004000000001120080000000004010008000120100000040000100000000000000000004000000000000004020000000880080000000000200000100000840000000400004000002000000000000008000000000001020000100000000000000003000000000000008402000000001040000000000000800000000000100080000000008000000000000080000000000000000000000000080000000000000000040000000000000000011000000000000200020000020000000000000080000000000000800000000080000000000000000000000010040000080000000000000140000000000000000000100000400000008000000000000020080002000004008040000000000020001000000000000200000002000000000080000000000000000200001000200000000002000000008000200000001000000000000000180008020000001400000000000080000008020000004001000000000002020000010040000000800004000020000018000401000000008400000000000000100004000000000020000010040000300000000010000800080000000100080000000110008000060004c400000001000000000000200000080008000020000000000000100000000000000c030000100101800200200000004000000000001000200000000010000000000000880000008000000200000900000040000000008000008000000000200201000000000110000000000000000001000001000000000000100000000000000000880000000000000600000000100040000002000000000000000100000000000000000040001000000000000010000000000000000000002100000040000000000000000001000004040000000000000000000000400080000000000000000000820200000000000000100000008000002000000090008000000000200000000000008000400000010000000000000000000000000000000000000000000000000010000500000000000000020010000000000000200000000040000000000000100000100000200000000000000000010000000000000000000000000000000000000000000020002001000000000000000800000000080008000000002008000000000001010040100100004000000000000810000000000000000000000000000802008000282000008000000220000100000040000008000000020000000000000000000010020100004811000000200000000020040000000000100002000004000000000000400000000002000008000000400000000003001000000100080024000000000000800002080000000000000000000101000000000000001000000000810800002040000010000002940000000004020010000080000000000000000020401000000000108000100000000000800000000200000000001008800000000000010000000870000000c040202000000000600000000400000000000000000000200000000000001000000000000200000000200000000000020000000400000000008400000400000000000000000000000200000000800000000040000002040004000000002000002400100000020000000001000040004002000000000000000000000000000000002000000000004808200020000000200000020080000000000000008020800000000c00000000000000000010400000080800000000000200102000000000000001004080000000100000004000800000000000011000000800200000060000002000000000000000011010000200000a00000000410040000000810000000000002000000000200800100000000000044c000002002020800000210000810000000040000040020000c004080004000000000020000024010000000000000000082008004000010000002040100210110008000400000041000000000008000000000000000002004000000000010000000000000000110048000000000001000800000000000000000000000000002001200000000000800000000020400000000000009000002080008200000800000000000006000000010000501000000080000200000000000020000000000000002000c00000000208000000000001000000000009000000000000800000000000000000000010000000001002200800000000001000c0042020000810000000000000000400000000010400240000000044000000000008000000040000000000000000000400000000040000002000000000020008000000000001000082000810000080080220000000420200000000010000000000800100000000000000000020000000040000000000000000100010040000010002000000000000000400000000000000000000480000000400000000100410000800000000010000000000400001000000040000020088001000400000040000000100400010000400000000020008800010458000000000040100000009008020008008004800000200001020000000000000000000000004c0000000010000008200014000002000a000000000001100000000000000000002481218000000000a00480000000040c800000000000018008402800000000000400000000400000000000088000000004000000000000000080000000000000000000000200000000000000000000020000000000040000000004000100000000000020000020005080000000000000000000820000000080418000000800200800000002000000000008908002000000001000200020000800000000100000000020000010000080000000000000201000000001040000000200000000000000200000000104000020003000c000000000008000000000100000080200008001000006020a000080008000000000000200002100000408000000040000000010004000000000040010000400108002000000001c00044000000080008400000000000000000000200000000000020800008000000d0000000000000000400000000001000000400000004040000000900200104000000000030000000000000000000200000800000001800000000000100000000000000000000000000000000000000000000000000000000001000000000000000000000000800020000200000000000000000400088000000300000000400000181000000000000000000400000000000000000008000000020000000002000100000000208000000000000004010200000001000000000000000010000000000001000000000000020000000000000000080114400000008000000000000200000000200000050002002000000200100c00400000040010000000000000000000000000000000200010484000000000000000000000000000000000002000002000800400001040000000000000100000000000020000200010000000000000000000848400000000000000000000000000002040000000100080000002000100000000000001001020000008000000080040000000000000000101000000000001000000000400000000004000000000080000040000000000000000000004000000000000000000010000004000000000000020201040002200000000000000010000800008000000000110068008000000004020000000000000000010800000020000000000800000004000004001040110004000000002000200000080000040200120010040000100010000020000140000000000a00028000000000000000400000100004140000000800000000084000007206102000300002030000000000002000000000000008000202004001000000408000000008001000000000000002001000018004100000000000800402200000000180200080000200000000000000001000900000400000000000000010000000000000100000010000010410000080000080000000240000000000040000000000000000010000002000000204000000000000000000000000000000000000800001000000000000002020001000000000800000000004000000000000000404000404000000000080000000000000000000000000000000000400000000203020000000001808000000000101000000000000000000000000002008100000000000000000000000100000000000000800000c0000000000002000000000000000000400400008000000000040000020000008300020080020020000010020000000000008000000000020061008800000004000000000000000040000000000002000080020000030001000010002080c00000000018000000000000000400000008000000600010100000000000000000000018000000000000102000000040180104000080220800100000200010000000040000000000000000000000000000000400080000000404808000200000000000000000000000020800000000000000000000000400000000000000000004080000000300000000000000000000000000000000000000000000020040000000080000040100800002000000000d0000080000000000100000000400000000100000000000000000000400000800020202040000080000000080000000408000000000080100008000000010000004000000040000100000008008000000000000080000201000000200000000000064000800000000000000080284040060000000000400004100000000000000000000000002000000000030040000000020080000000000010000060000000000000010200040000800002004010040000000001840400000000108000000000020200000000208000020200000802000000020000800200000000000002001000000004000000004080010000004010002000000040040000000120008000001013000000000100000000080000000000004100000000000000600004488080000001060020000000004004000000000000000000000380010000200000e02000000020180281010000000000023000000000000000004100000001000000604000000000480c00008100000000000000000004082000008000000000000000801000042000000020000000000002000000004000010000000000006100000000c00000000400000000080010000000000000000c0000900000002010000000000000000800000400000000000000000068400000000000180488010200030080000000000000000010080800020000000004000000000040081040040002000000000300400040040020100000104000000000020002000000000000000000400004001000000400000000000100000000000008000000000400100000002000000010000008000000080001000000000200000002000040000000000000000000010082000000000040040000000008000000300000004000000000000000000000000c00020000400000004004000000000010800000200008000000000000000040000010000000020000000000000000008880000020401000000000000000000000220000000000000014008000000400000000000000000000000000000810002080000000000000000040000080000000008000000000000000000000000000000040800010040200000000000000020000000000000000000009140204000000108008001000000020901020800004001200040000004080000000000010200000020006240000000200200000000001000000004800000000000002040000002004000000000008000000200001000000010000008000100080004000000000c0000000000000000000000200000040000409000400000001008008000004240000000080080000000002000000000000000000000000000000010000000403000000000042000000000000000000000000000000000004400000000020008000000000000200018000002000000000000000084200008000000000800801000000180000208000000020000800000000000000000000000000000008000000400000000100000000000000000008000000000000000000008000a001000000200800000000000102000800a000034000000006000080108400000000000000000002000080000000400000000000102000800000000008060000005009008400000001000000000000080000004000000000000200000000000000001000000008000300000800000040000000000000100000010000000442000020184088000000408010080000001002000000080a0000080020080001000000000201104000000042000800000000008000000000040000000000000000100800000000020002000000000080408000000000000000000040000000080100000000200800000400001004000002000e08010000010000002000004000000100000000000000010000000800008000000000004000000000000000000040000080000000000000000000a000000400000000000800000000000000000800012000000000000000100000000000000000010010004000020000080000000020000008c0000018000010000000000000200010000000800000240000000000028000000000000000000004000080000000000000020000000001000000000000000000400810008800000008000040000880000000000000080000000000000000000008000000000010000000100000000002000000200000200800010000000100000000018000001000810020000000000004000000000000001000200000000000102000080100000800800000000008000400000100002000200000000020000000000000000008020000000000000010060000030000000000000000000000000000400000000000000008000020000000000000090000000000010000000000000000000000080000040000000000000000000000040002000000000000040000000000086000000000000040000000884002000000008001000080000000200010020000200001100000000010008004010005000000008000034008000000003000000088000000000800200000000000040000400002000080000000008000000002001040000000000008000000000010000095000000000000000000000000000000080000000000001000008000000010000020000000000004000000000000000000000000000002100000000000000080000000000100008100000000000000400000001000000810000004000000000000800000000000000000020000044000801000028000000000000020000000040004000000008000080000800000800200000000000000000040004000000000800000000000000000200000000000000000000000000000800000008000100000002000000000000000000000000000018000001000000001000000000810000000000000000100010000800000000000b02000100000002000080000800400000000400000000021000000120100000000000000d00022080000080000000002400000000000000000000000000000002080000002800000200000000008040000000000000000000000000000004000000000000000000000000000000000050000200010002000000040020000020000000200000000000201000400002100000000040000400000000200080000880000000000004020002000000000080000000000010000000000000008000000000000000000400800000040600000000008000900000401020000000000000020000000001000000000000000001010000000000044100000000000001005800000000010140000000010000000000000000001000080000000000000200000000240000001000120000000000000004021000000000000000100000000000001000000000010000000002000000000200000008000000002000000000100040010000000202000400000020000000400001204000000400100000040000000000000000400200800040000100400000000000000010000000000000000400000000000000404000000004000000c20000000000000008000000200000001800000000080000004001000000000809040000000000020800000000410080200000001002800000000200009200000000001000010000000400000000000000000000000000010000000000002000000000000000080000000000001000000000000000000408001000000100000000001000000308000000000000000000004004200020100000000800000200001100100000000000000440004008000080010001002108000040001000000008400000000000000004010000000000080040000000000000000008100000000000000000200000000000002000000000108000000020000000080000040000000000080000000200000000800804001000000000000001000020200000004000080000200000210000000080880400000000002000000000000000080000220440400000000000100000004080000000004000000000040000001c0000000002000400000008000000000000000000022040020000000010000040001000000100000004010000000000800000001014401200008000040040004000008000000000000000004000000000000000000020000080000800810000000000040020000000000000402000002000000100000000000000008000004000000010000000000c0000000000000000002000100000008490000000004001000000000022200100080000080000000000010000000800800000000000000000000000020000000004000000000000040000000000000000100800020000000000100000000000000000000000000000000000000000001001000080000000000010000100000000000000000000000400040000000002000000801000080040800009000040000000008800000000008001080100090000100000088000000002202000000005000100014000010000000008002200000000020001020080004021010010000000000000000000000000000000040000001000000000010000000200800042000000000408004000000000000000000040020040000000000080000000100010201000000080000000004000000000020000000000020080001400030010000000000210000002240000000080008a00000000001000000000000000000000000000001000000104000000000400400000000000000000000000000000000000020000000000080000000082000000000000808000000000000004100000081000000840000000000000100800000000020000000000000000000000000000000000000010000000000000000000000000000000000000000000000800000000000020200000000080000000000000000000000000000000001000002004100000008000000000000000000000000040040000000000000000100000000400000001000004002000000000000400800040000000808000000002000000000000008080000000000008000000000010021010001020000000000004000000000000800004004000008000800010000020000002004000000000000000000000000000000000000042000000000800200000800000000000000008000000200000080000004000000000600c0000000008900000200000022000000000000200000000000000000000000000000000000088004000002000000000000000000000000000800000001000000000001202000000801000000000002000204000006800000000000000000500000000000000000000000000000800080020000000080000002108000080020000000000000000000000000000000000000430010000000800008000000004000000400400000004180080000200000000000000040004000040000000000001000001000001041000000002000100000008000020000000000000000000000000000000080000000000010009000010000000000008200000020000001000000000000009004000004000000000020002008000000001000040000100000000000800000000040002400000200000400000000000002000000000000000000000000100000200000800000000800000100080100080000008800000000000801000000000000800000000000000000060000000000440000000000000000000000000000000800001000000000000000000010220000000000100000000000000000000080010000000000000000020000000010000000000000000040002000000000001000000000040000400802000000040000000080800001000000010000044400000000000a0010080000000000014000000010200000000000000000400000000000002000002000008800000000000000080200000800100000000000000000000011000000000040004000080200021800000000000080000810000000004000400000010000000420000010000000000000040010208000088000040002010008000000020010020000000000004004000000000040800000000440100000000000024080000401002001000800110000020400000001000040000000000804000000000000000020008000000000040000000000100000010000002000000000000000000000000002001000010000000000000000001000000000000000000000000000000000000000000000000001001000000020000008000040000000001002200000800000000000000000000000000000000000000000000008300000000010000000024000000000500000001000a000000048000000080000000000000000000000000500000000000000081000008000000000000000000000000000010004000000000000000600000000000000000000000000000000018000010600080000000200200000000000000000000000080008002000000000020000000000000000000000012108000000000000000001000080200008004000000000040800000400000000200000000000000000008010001000000000004002000100000010000000000200200000000000802060000000000000000082000000004000000000000008200000000000000000010000000002001000100000000004000084000020c80000000002000200000000000040000100040000000000000000000000000260000020000800000004000000000000000000000080000000080200020000000002400080000000000010000040000000000000010a0000000000002000808400000000800000200000000000040001004800000010001000080000000000001000002000000000800000004080000000800040000000000000000010000020000011000100000202000200080000000000000000400010001000220002000000000021000840000000100000400400000000000020400001200000000020000002000000000008002001500000020000000200000000000404800000000000100080000000000000000000008000000080000000000040000000008000010000000000000000000000000000040000000002018100000000000020000200000030000000800000000000000000000200000000040000000020010000000002000000000001000000000000000080000000082000000200000020000000000400000000000000000006000000400000000000000800000000000000000400000000000102000000008000000020000000010000000480000000000801000000102080004000000000000000000000000000240420000002000100000800800120100008000000020200000020048060000004000100014000005040000000000000000000001000000000800002202200001808000000000004000010000042000008000010040400200001000001004000004400208010000800000002000000010020005000000000080000000000090008004040100001000000000000011040000000080008004020000000000000000000000000000200000000210001000404800000000000140000200000000000800820100000000000800c000020000080820000080000804000010004000080000000020000000000000000000000008020000000800000400000000000000000000000000000800004000000000000400000000000020000000200000000000000000000000000080000000020004000000000024000000000000000000000440000000040000010000000100000000000820005000000000000000440002002000000000000400090040088200000000040004010000000000000008000000000000040000000000100000800000400400000081000080000000002000000000000000000000000410080000005101000c00100100200082010000200000481001810000000800000000100000000000002040000080010001800000800008000000400000020000001001004001000200020009104800000000020802000a00004000400000400010000001008142000880004000400000200000080000140080000000000000400001000000400000000200000000100050000000010000100000080200000000010000800000002000100000008000000000001020008000008004000000000000000000000000000000080000000000000000000200040000000400020002000000000000400000001000000000010001000000000000000000000400200000000004000005008000000000100000000000000000000001001000400400000100000000000000000054000000008000000000000010400000010010200000000400180000100000000008000010000000000000000000000000080000000000000000000008000400000000200000000400000080002000000010200000003000000120000000000000000000200000100000001200010040000004001000020000000020000000020080000100000000000010000000002000200000000028000000008011000000000a00040000000000218000000000000000000000000000040000000800000000008000000000000001000000080200010008000010000000000000004000a000000800001000000000000000000010000001001000004100000080000000000000008000000000000000000000000000008100000000000000001000006000000000000000080000000001014001000002001200100000000100004004001040800100002800008100000000000004190000000000800400000080000080000021400000008006007000000000000b2000002000200000000200004001000200000400004100002000004800400200020040080000024004000000000800800400000000000000004000000080020000000000000580000400001010000020000100000002000000000000008000000000081040000000000200200018000040000000000008000000000002040800000100000000000000000000a00000000000400000000100001000000000000000000000000002000000000000008000000004082000310000002200000000000040010008000000000000000000000000100000000010800000000000000000010000000880000020000200000420000020000080000000000000010100000000000000000200000000020040040000000000002001002000000000000200001000000428000020000000000000002101000000000000004020000404000840004080000000400210000000000002000004000400800008002000100000110008024000800201004000000080000000000010084042000000000090400000000002000020400000040000000008008100000800000420000080000004000040000000000000001000205000000004800010000000800002000000000000000020042020000000000000002000000000000400000000000001000088000020200000000000080200000000210000000000000000000000000000000000000000008000000000000000010000000000000000000000000000000180000000000004400040000000002010000040000008000000000000000008000000000801000002280000200800020002000000000000200100000000000000000020003000000000400004000000000000800008000400000000000000008010020000004000300000000001000100001100000000000008001020800000000400000000000100000b000000000000024000000001004000000000000000000400200800001002000000000204100000010000801004000000000020000000000002000020000000410000000200000000000002100000040000000000000000000000400001000000008000400000000000000080000080004000000000000000000001000008000220000080004040800002200000100000000000000000200000810200000000000000000000000010000000000020000204000000000000000000000000000000000000000000000000000000000000100004000000100000000000000004000041000000000800000002008002010040000000000000000420000000000000000002000800900000000001000000000401000000000008000002000010010000000000000000000000000000000000000000800000020100000010000400000000000000000000000100000800402000000000000040000000000000000002000000000000080000002000000000020000000000000800408004200000000000000000000100000000008000000010000000002200010000000000800000000000901000000000000000000000042004200001200000000000000040000000010000000000100000000200000000000010100000000800000108000030000000000000000000200000000000080000800000000004000020000004080c00c1000000000000000800000000002000000800200080000208000800000000800100000001000080000000000100010000000820004020004000000030000000008082000000400000008000102000000040010000000000000008000010000000060000020000008000000005000000000002000000040000000000020000008012000008000000040000001001008000000000804000000000000000000000200000000000000000080000000000000002400000080204008000002010001000000000000000000000000080001000000010000000000000000020000800020200000001800040000040004000000000000000000000000000000000000010080000004000000000000000000000000000000000001000000000000000000000000400001000008040000000000001000000000080000200000010004002002008000100000000000800021050000000000000000004010000000000004101000000050010004000608002000000000022000002000004000000000000000000400000000000080000000000004000004000000000000004000000000000000000000000000800000000000000000000040000000200000000000000000002000040580c00002010001000000000000a000000000000100001004000800000000000000000010000020004040000000000000000020000400000000200000000000000000008100000000000000000000002004400000000000000800000000080000003000002000000000000000000000000000000000000000000000000000000000000000080400000020000400100010000000020000000002020102000000000000000000000040000000000000001000000022000000008000010400000000000000000400000000400000000000000000000000800800000000004021000000021000000040022000000400000200000000002000000048000040200080000004080000000000040002001000000000000020001020000000800200000000000000000000000005000000000000002081000000000400000820000001000200000000211000000400000000000000000100001020000000000000000000000040004000220000020010000800080000000100010600001008000040800000000100000000000000000000000000008000000000044000001000240010000000000002000000020000002000000400008000000000000200020840010000000000000000002000841000000000000000000000000000000010008104000400000000002004800000000200002000000000000600054000000000a0000000000000080000000220010000010000800000000000000800000000000000100000000080420000000000000c0000000000000140800001002420010000800000000200010000004000000000000040020000400000024000000000000400000008000000000000020000000000004800000002000001000000000000000000001000400000000000010220c000001000000010000000000402000200000000002006000004000000000008080000000000080000000001000084040020120000000001000000000000000000000400000000002000000000010000000001000800000000100002000050000080400000a0020040000000000008900000000000000000100200110008000000000000000000000000000000040000000000002001008001000000000000000000000040000400000000000004000001000c000400000440020000000008004000000000002000000200000000000000080000000000018000800000000c000000000000000002008000008000001000000000000000002000002002002000000008000000000001000000000200000010000000000000080000000000000040000040000000000000010084000000000000080400010000010000000000000000000000004020000100000040002000010000000000000008080000000800000000000800000000000001000000000000104000000020000800400100040000001000000000010200000000000000000000000000800004000180800010000010000001010000000000000000040000002010000000000000000000080004000000000000000000002401000000208008000010000028004000000004000010000040000000000000000000000100000000000000010000000040030001006000000008010000000000000010000400000000000808400800000100000000000001000000000000000000010100100100000000000001000c00000000006500000004000080000000080220080000000200
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1285029887 4 lowWeights highWeights (1284505600+i) || R86RankSplit.branch 1285029887 5 lowWeights highWeights (1284505600+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
