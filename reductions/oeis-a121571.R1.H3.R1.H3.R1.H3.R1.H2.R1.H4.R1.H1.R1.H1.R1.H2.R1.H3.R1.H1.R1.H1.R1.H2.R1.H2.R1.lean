import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x200000001410000000000001100002000400a000000000000000400008000800000200000000000090000001080000040000001020000000000020800000000000100000300000000400000000000000000000002000000120820000044008004100000200000000c0000000000008000000002080803000000000000004000110200400800004001000000002000008000400020000000001040000008008a0000000002000000000050400000000008000000004002000002000000008000000020001000000000000000010000400000000000080000000000000000001000000000090400000002004001000000008000000000020080000000000000000000000008200000000800000000020000000014000000008000000000a04000200100000000000000400000002002080000000000000040000000000400002200000000900400000000000000008000002800010000000000000080000000000023200000000002000800800000000100000000000000000004100000000000000000002800000008000020800000000000000000002000104000000008000000002001200000020000000000000006000000020000000000000000000000000000020001000000801002000000000400000000000000100008000c0000200000000040040020000000000100000000000021000000002000000004800004000000000000108000000000000000000080010000000800008010002000001000080008001001000101000100000000001080002000000000000000100040000000000400000000008010000000000000000000060114400000000000000000002000000000008000800080002420000000841004400000000000040800000000000000000400100004000000000044000000000000000008002000004002000400240000080000000800000000000100000000000000008000008000080240001000000000000000000000000010000000000002a000040800400000000100000000000020000000000008000400000010000000000000400000000000020024000000800000000000210000000000000800000000000101000000002000002001000000000000000000000002000000000000000000000000000000020000000000000840000000004000200004000001000000040011000010000002000000004002000000002000200000002200200000001000080000000000000000020020040000000100000200000000c0000000000008000000000440004000000000002000000000000000000400000000000008000018611004000000040800000200000100000200080040020000184000000000000410000000000002000100000000000080000800080040400000000000100000000000028000000000400000008000400400000001801000000000000200000800080000000000080000000001000a0000402010004000020000000000000000000810400800001000008010010000004002000000000000028002020000000040000000000010000000000006000000000004008001001800009000080404000000000004800000000000000000080001000000002000000000000400000000040000008000000000040000000000100000600200000000000000002008020000000000000000000000000020020408080000000e0000000040001004002004000000000000000000000000000000000000000000000000010400200000400080000000001004000000000000000000000000010000000010000000080000000000000000008008040000000000000002000800018000000000000020000400000004000000000020000000880000000008000000000000120000802000004000000000104000008000001000000200000000810040180000000800000008000080000100000008200000002000050000001000000000000000000000000100200804000010000025084008008000244000020000000808104000000408040000000800000200008000000000040000000000000080000000000000000000402000000080001000000000004300000000040000080000004510000000000020000010005804000000100400000000000400000000200000000001000800000020020100000000000010000000000000008000000000000000000000000000000000000000000000918000001000000040000000000000000000080a0000000000000000200000020000000000040000011004000200000000000000000040000020000000001000210000000001000500000000000000000000802000000001020000000000000000000000000000000000000400000000000000000000000000000001000000000000004010000004200000400800000800100002100140000000000000000000000010000000000000000000400020000000000800080100000c000000000000000000080000080002000000000000008000000000405001008000004011000000800002000000000000000008000900005000000002000000000000440210080001200002008000000000100000800000101080002000210200020401408000800000000200000080000004000000000200000000010000000204000000000000800000000000100400000000000000020000000200000000200000000000482000008000020000040000000010000040040000040000000000000000004010000000000000000000000000000020000800000000080000000002010000400000108000008001009804800400200000058000000000200800280000000400000000000000000000002000400000810000100000200000800000000080002000000000000001000000000000004100090004000c000000000000000000000000000000010000000000000000000000800000000000000800008040002000040000000000202000000000000000000000005000000000000a00000104000000080004000001000000000000084000820000020000002000211800000400000000400000100000000000000000000000000000000008000000000000060000000000004000000000000000000000000000000000020043000100800000041000000008000008000000000000020000008000300020008000000000000800000000000000001010000080000000000000000004000000000000010400400028002000010000000200000040000000002000000000000000020000000100000040001000000000800000000000200040800000000000000000000000020000000000000080000008000010000000080000000000000000000000200001010080020000000000002401000200000100000040000000000008008000010000080000480240000000000000000000000000000000000000080000000000000020020000000000040080000004000010040000010000000001000000000000000000000040000000008000000508020000000000000008000000000040024000000000000084100000000000010000010040002041000000008000000000020000000000002000000000800440000000040000001000000000000010000080480020040000000001008000000000000000400000020000001000020000000000020180000000200000000400000000001004000202000000000020000000080200000008004000000000000040000200000000045002010000000000000000005000400000080000010000000000000024000008000000020000020000000000004000000000000002000008000000000010000000000000000001200000000000000000001000000000000084022002000000010000000400800800000200000000000000000400002000004000000000800001000000000010000004000000000800200000000000040850000000000102001000000002001000000006000000000000000020000000000100011010000000182004800004000000800000200000000000000000000400000000000000000c00840000000001000000000000212028000000000000000000800200000000001000000000000400000000400080000000080000000008000800000022080000000000200008010000100c000000000001800000000060040040000000000000200040800000001000800000000010000000000000000000000000100200080100000000001004000040000000400000000000000201000004000000000001000000000000000000220000000040000000800040000000200000000010000000000000000000000000022040040000020080000100020010000000400100000000080000000000000000000020002000000080000000800480000001000400000000000000000000000000000002004002000000400000010020000000000000000000000010080000000000000000000000020001000800000000000000000000000000010000040000000000000000001000000000000081000000000008000000020000000000000000000800000000000008004020000040100000000000000002000008000000000000000000000000000000088040100003400800000000000020000000008000004010010000000040200008000220000000000000a00000100002120000000008000000000000020000000000804000000000000000001020000002000004000000000000800400801000000040000000008001004102000000000040001000000100000010000000000000000000080008040008800000000000004000000100000000000000000002000000000000004001000000000010008004000002080040000000000000800040800080000000000000000402000100000000000000000010000000000008000000040800000000000800000200000000000000000000000000000000000000400000010080000002000000400000000000401004008000800020000010080000000000400800000000000080002200101008000000000000408010000000000420080010002004000000008000800002000000800000000000000000000000008000000080108000500000000000000000000008000000000000000201200000100080000210000000200000808000040040100000060000000000000000000000804000000000802000000100010000000020000000800000188000000000090000080000000000000000000800000000000400048000010001080800000000200000200000000000000080000000000000200000000400040000000001010004004000000000000000800000000100000012000020000000000000081000000000000004000000000008080200000000000020000000000000000000000000000000000204002000400200000000000000400000000010000210000000000000004000480001000000000080000000000002000001000000000000000000000280000000000000000000900000000000000000002000000000000000000400a200000000800000201000000000008000440000000012001000001000000000040000022040000000000000000004100000400000800000000040002060400000000400080000a0001001004000010000003000000000000080000001000042000000140000404000400100000004000020000002000000000000000000000800020000000000000000000000000000000020000000000040000c01000000000000500080004010400000000000000000102000000200080000000000000000008800000000000000000000000800020000000100080200000000080020000060000800012000000000000002000000400000000000000100088000000010208000000000000008018000000000000022000000000000040000000000000000000200004000000040008000000000000000000820000000000040080020000000010000000000010000000000800000210001000000024008000000001080003000c00090000000100000000880000000000000000000040000000001002020000000004000000000008808800000000080002002000180000001000000000000008030410000020100000000002000000000000010000081000000000400800000000000000400000000000000020002000000000000101020808000000000000000280000020000000800000200100100000000000000040000020000000000400030444102000000001000000001001000000000010010080004042000008000000000000000004000000220008801000000008000002000000000000808000000002001000000000000000000000004000044000000010000200000102080000000000000000000000000800000000000100000004000000000101000000000000000000200000600000000000001000000000200200000000020000000001008000000000000000000000004080000100000000200000401000000400080200000000100004001040000000000004000840800000000140000000000000000024000090080000040000002000000000000000020004001100000080000001008010000000000000800002040000004000000000200000000000400004000000000000010000001000002000000000000000000008000001004008004100000000001009000000000000020000000400000000000040000000040001000000000000000000003008000000100008000400000000000000000800000000020002008000080040400010008000000000400000000000000000080000000000000012001000000000000000000000080000000003000000000000000400001000a00100010004002000401020800400000000000000000008040440040000000002000000000000004000108000200020000012000040000000080200001000000000000000000000000000000000000000000008000000400000000000008000400000000010000000000000400000000000000002000000000000000003040000000002204100000000000000010000000000000004800000041000001000020004000001000040800000000000000000000000000000000010000000000000000007500000008404000000004000080000000600400400020000800200012008000000000000000001000050000800000800008000200400000000000001000000000000200000020040000240120480400002000010000000008100000000000000000000000000008000020001800000001000000002000000882000000000000000004400008000000000000000c000000000000020000000000004000000060000400020000082000006000010000000008000000004009014080000000000000000000000100000000000000000000000000004000800400800010000000000002000020000080000000000200000400200000000002000100008000000000000000040000000000000000000000000000002000000800000800008000000800000000000000000000000000000002010020000002000000000000000000000000000000000200000400000000200002000100000000040000000100000250100000800000000000000000200000000000000040000000000000120000000000400080008008400010000000000001000000000000000000000000000000000000020000403000000000800001000000100000000000000000000020000000000000200000000020000000080020008000000000400000000000000200100000000001000200000000000000008821010000000000002010000000480000000000000000000400000010000000000010000001000000000010000000100000040001000000400020008020000000000000000000000000000000080000000000020080020001004800000000000000000080000000404000000000000000000200000044000000010000000200000020000008000040000000000000000000000000420080000000000000080008001220000808001200000000000001000040000000001000008000004000000400000014000080000002400010000004000000000000000200800000000000000000000500000000000208000000000000000000000000000000000020000000000000000000000000009040808800000000100000000000810040800000000040001000000109000004000000000000000000020000100000000000400020800000180000002040008200000400000040000000000000000000000010000000000100400000000000000000000000000020000000000000000000000040000001020040002000004000000000000000080000010000000100400000008000000000000000840400020020c000000800000080000000021000008000000000000000040000020000004080000000220000800000000000000000000000000020000802000000084000100000010004000080280000000400000001001000002000000002010080002000008000200080001000840000008000000002000000000000001000000200010000040000021000000100000000000020000400000100000000002800004000000000800000210000002000004020000400010100000000000000002000000c00002001020800000000010000000000080040000000000208000600000040000100400044000020901008000000000200100000000000000000000000000000000010240008000000000000000020000000008000000008000000000040000000000000000400000021000100000840000000000000000000000002000000000000000000000000000000000000021000100000000000000080000000010010200002000000000000000000001000000020000000000200000000000c0000000000000011040000008000000000000002000000000200002000000000000020000000000000000000000000000000000040004000000004002202020000000000100012000000010000000000000000010400082000000000000048040008000001000c020000000000000000600000000000200400000002000000000000000000000000000000000000080000000000000000000000800000020001000008110000000090000000000000200000228000000002001804080000000000000800080000000000004000040000000000004000000000000000000000000100200000000082600080000180008100000000001000000000100000000300100000002001202008000000800000000000000080000000100810000000200001000400200200001001000000081004000028000000000400000000000c000004008000020000000040004001000200000080000000200000000000000000000800000800000200000000000000000000000000000400000000000000002000100000000040000000000000100004000000000000000000020040000400008080000000000000000000000000402000800000000090000018000000040840004000008000000100000000400000000000040000000000000102000000000020800000000000000090000000000000008000400010020080000000401000000010000030000000800000000000000001000000000280000000000000008010004001000020000000000014010040000000008000000000400000000000004040200040000010010000020000000000000480000001020010000000200000001010000040000000040000041200200000080000000000000200000000000400000010410000200800000100000080000800400800000000080000000440000000000000000018000000020000000040010000200600000000000000044000400201208800000012000020000800000004c00000801000040000008000400000000001000100000000000880000000000000000018000001040001008000000040280030040000000204000002000040008006000000004008000050008000008000103000200020001800000004000004002000010000800000103402000020000020000080022000000010000200000000000000000000200800000000000a000800000001000000200000000000200000000080000000000020008000000040040000000000800000000004000000000000800040020000a00000000030000100040000088000000000010008000400040000000100200000000008000000000000000000000000004000000020004010000000080002000000014000000000000000400000000000001000000200100000090000000000000000000800000100000500010040000000002000004000088000000100000000000000000000100000020000000201000480100000204010080000004800000200000000040042000000600000090000000000000000000200000000000003000008004000002000000041000000000440000000000000040002000000000000210021000004000004006200420000400844200080000000040010000000000000000200000000000000000002010000000000404020000140000000080000000000010000480000000000000200000002004000000000408000000000011000000200000000000000ca00000080001010008004000022000000081000080000100240000000024040000000008008100000001000000080000004000000200040000000001000010000000000002002000000000000000000000020001000000200200200000800021002000040000010000000000000000000000000040000000000000000002004042000000001000220012000000000000800000000008002000000000012000000008400000600000000000000040000000000800000000000000000000800200000000100008802000000004100000800200000000000000000000040001000000004000800020000010001000000002000000000000001000000000000000010400240000000001008000000000200000102000004810000000000000004000000000100002000042400000000800000000080000000000002000000010010000002000000000240000400000000000001412040000001200000000000000000000000000000000000400000000200000000000040800000000000100000000100000000000000000000000000006000400000000080001020000000000000005000000000040000000000000000000000080004010000000a000000402000800000880000220000000000000000000000200000004000200100000010800006008002000020000000000000000000000000000000000000000040000000000000000000000000008000080000000000000000000000000000400020040000040000000000400000000000000080000080000000200000000000000000000000002008000002100100000004000000000000080000000100008000000801000000004000000000000000000001000200000080201000000000000000000000400000000000080000000002000000000008000002800000000000001001040400080000000000000000000040000000000002800000000000000002100000000000008000000020000000000000000000000000420000000000010000000000120000001040000400000800800040100200000000000000802000000448140000080208001000040020000000100800000000000000000000000000000000000002000400200400001000000088000000010008000800020002000000000000000000204000000000400000000100000000000000000004000200000000000000000000000000100c00080000000000000a0000000080004000000000201202000000000080000000000000000001000000000000000000008001400000040000000900000000010000000200000000000000011000000000000008000000800001000000000000000000400020000000000000200010000000080000000004000000088000000000000000004000000000000000000001008000010000040040002000000000100000000003024000000000800000000000000000024080100000000001200020000000000100000000010000000018001000000000008000000120080080000000402000004020084000000408000000000000000080018000000021000001000802000004004022000000000800000000000000001000000040000100400000000400001000080000000a08000000000000000000000000000000000000004000000100000000000000000400800001000000000000000000000022000000000000000000040082000002080000004000080100000000011000000000000050000000000008000010000000000000010200000000000000000000408000000000000220000000000004000008100000000000080400000001000080000401000000000000000000000000010802000000000000001000020000200000000020090000000000000008040000000000020000000080004000000000400100000000000000000200000000000000008004000020020000080000000010000200000000000040700000000000000000000800084000200000800000000400002000800500000000004400800080000000000008020010040800000020000000a000000000000800000000002004000000800000000040000100000000000000408800010000880000000000000000000000000040000000000000000000000000100400000010001043000008008000600020000400000000000004100102080000802000100004004400010000000010000000000022200000041000000000002004000000000000800000008000000200000000020000000014100000001800000000000100000008008810010000400000000000008900000000020024000010000004000000000000000000001040004014200004000000000000a000000000100000000100000004200200000000000032101000000014000000448000010000000000100000000600400000000000000000001000000000000000000090000000000000000200000000010000800000800000100010202000000040000400000000100000000000000000000000000000008100000000080020000000004004000008000000008000012240000000000000000000000000200000800010000000000000004008000000000000000000400000000020000000002000011800000000004004010000000000020000000000000002200000400000400000040000001008000000000200000000003000000044000002000000002000000000000008008000000040004002000040000000000000000000040000040000000000000800100400000400000100000004000010008001002002400000000100400000000002001000004002000200000024010000000000811000000000002000000800000000001000042000000004004000000000800000000080000000420000000000001001000000000204024000000004000800000c000004000000c00020020000100000000040000000000000000000008000021000001000040000000000000004000000000040000000000000000000000000000000020000000002020000000000000000000410400000000004000000000000012100080000000000000000000000080000842400100000000000000081000040000000000000000000000000000000000200000000010000001002000000000020000080000000000000000040000000000080202000000020011000000000000100008010000000800002080200000000015000000020000000000108000040000001420001000000800000000000001000000000000000000000004000004204000000000000800000000000100000010020000000000002000000400120088000000100001000200004200000000020000002000000020010000000000000000000000001002000000000400018000000040001000000000004000000000000a0100000000000020800000000000080000000200010000000000000004000000000000000000080000401040000000000000000000810000010000080000000040000000000040820000000400800080000408000010000001008000200000308000000000000000008000000000000000800000000000000040080080800000000000200000100000042000000080000000000000000000001100000502000000800040000110000000400000010000810000000000200000000000200400000000088000003800100020400010000004000200000080000000000000804040000001820000100010004000028101000804000000000000000000000000040200000000000000200004000000000400240000001000000000002008000400000000008100000000000000408000000000080000040200000000000000000004000000001000000200400000000000000000000000000000004000000000080000800000080000002000000000400400000000000000000000020000001000000000000000000000000000008200000000000000080000000000010020000002000000000000000000000202000000040000100010050000000048800000004000000000000000040002000000000020000004080000000000800000000000400200080200000000a20440800000000080004000000020040000000001100000004008010020000000000000800200000000000000004000000000004802024000000400008a10008000001002000000000001040000400000100000004000090010400040000000000000400000090000000800000000002100000000400000040000000000100000000040000000000000100000000000020000000081000000000000002000000000048000000000000400000000000000200020000000000000001800000200100000000000000000000000002040000000000000000040900000000000002000000000000400400000100000000000000000828001000000280080000400000010000000002101000000400002200000c04000000024000000000000004000000004000000040000080001000000008004000000000010000002202000000000010020080000000000080000801000010000000000002000002000000000000000000801020000000100000000000000000000000001081000000000014000000000800800000404000010000000000000000000000108000000001010000000800000004000000800080000080000000800000002000000800000000c0010000000000100020000000060000000000000100200400000000460000000008080100000000040430000000000000000000001000000000000200000000002001000000400000000802000000000000000000000000000000000800080200000200000040000000800000000040100000020000100000100040000000000400100000000800020000020000000000000000410200008402008000000080000000000010000006100000540000000001040000002010000000000000000000020000000000000000000000002000100100000008020400000000000000020000200000000800000000000010008000000000000000000000000010000100400202000000000000000000000000000100008000000000000002080000000000200600010000000040010000000400000000000000000900008000002000000000000000000000000400000000004000004020000000000000804000100000000000000000000020080100001100000400002000005000100400240020000000000000000000000000020002000200080000000000000000000008000048000000000000004000082000000000008000000001000100000000000000001000002000000100008800000000001000000100008000000020028000800400180100100000000002000000000000000000480000000000020010000000090000000002000200400000001060012000000000000010002000002001042000100400008000000400000005000200000000000001000000000080004000000000000800200000000000000800000040004100000000000000000000000000200100000000000000400004008000180000000000000000000000000004400018000800000000000010004000000004000210010000000000200000000000000000100000002000000800080000000000000000080000000002000000040000004000000004000040100020800002000000000200000010028000000000000000000000100000000000000000000000001000000000100000000000000000000080000000000000200000800000848000000000002400208800000400001200000000000008001000000000004000040000002001000000000000000000001000000000800000000000002420000040000410080400000000010010040000400020000020000000000200000000000004030000000000000000000080000400000004000000000000000000000000000002000000000000000800000042000400000000200000000000000000804000000100002000000000020000000000000000400000100000000010000020080000008200000280000000100040000000000080000200000000200008000000040000000020000000000000008000100000000000000008000000001000000000000000000000000400000800000000000000400000000000001008000020000000000000100000000008018000000800002000000000000208004000000000000000004000020000000000000000000004000000000000000000000000000000000040000000000000000000b00000002000100090000000000000000004200000080010401000000000000100000000000200005408000000000001000000000001000001200000008000000800000080024000000000800000200000000001008008000000002008000000000000000000040000080000004000000000000000000000400100000002000400000020000040000040890400000000010000000000400010400000000490000000002000000000000000200000000000000220000000000000800000000001920000000000004000000000000a00000800000200000010000040000000040004002000000000000000000a002000000000000000000000008080043000000000000401000000080200000000000000000000000800000100000400000000000800000000000002000000000820480000101000000000000005000000000000000801000110000080000000000800000000000000000000000000200000000000081000222000000600000000000040100000000000000000000600000000002104004000000800020000001000400000000000010000110000000000000400000000000080100000000000002000800002040000000800020010000004000000000000004000020000008000008104000a000000100000000001000000800400000000002600040040000800000100000002000020000000400080080000000004001000400400000000000000080000000000000000200040000040100080000000080000040012000000400000008004000000000000000040040000000000410100000000000020000000000004000000000001000000004080020200000000000000800000000200100000042000000040080200000100800000000000000000200000000120000000010002000180104000000000008000000220000000000000000020002008020000000180020000000000304000000000040000004000000000100000800200008000000000000000000002000000001001002000000000000000044000000400000000000001000000000002010000000840000000010080000010800040000000000000000000000000000000000008000008040080000000000100000000080020000000000000080000000000000000100000000000100200100000000001000000000000000010000080000080000000000000000000000008000000200000000001000002000088000418000400000000000200100000000000001000040000004000100000000002080000020010000000800020000100000000000000000600000000000010000010000005000040040000000000008800000020000042008000000000000000002800000040000108080004000001000000001000000000000404000100000000800000080010002000000701000008000060000001200004000000000800000000000100000400000000020000001000004000000000020008000000000000000000400000000200000000000000000000040000014000000001000011000120000002100400000000000400000900000080000002000000000000400000000001010000004000100100000000000001001880000000000200000100000000800000000000000020000000000044400000010000000090002000880000002000800010000008000000000004000000000000000400a00000000000000000002000004000000000000010000020000002000001000000000080000001200000800000000002000020000000000000401000000000401000010048000020080000000000000000000001000000000000200000000000000000000006000080000800000042000400000000000008040000000000000080008000000000000000080810142000000000004001000000002008200180000000000000000c0000000001000000020000000002040000080000000000000000000020001000000200080000000040013000000000000000100010000200000200004000000401600000000000000001028000000000000000108000018208a004000400001800800000004000100000010000000402000000000080800000040080000000100000000100000000002000080800108000000000000000000200000800880000000000001600011020001080000000000400380000010081040000000020000000000000802000200000002000400000000c8000000002000018000000000002010000000000000000001000100000000002010000004000000088000400010000000010000000000000000000001800000000000004000000002800880000000000000000000000000080400000000000001000000c000002002000000040000000040200000002000000000000000000001400200000000000401008000000000000000000000000002400100400200000604000000800002000000100005000000008000080000080000080000100000c02000000000000400001000000000000040010004004800180000000000020000060000000000800000100000102008000800000440020000000000104000000000120000100002000000000100000000200000000800000000020000020080000000000010200000000000240000000000000000000010000010000000040000040000108000008000040000000002000000000000200000000020000000000004000003400000010000000000000000000000001000000000000000000001000000000000000000000000000000000000000000000000000000080004000012400000000000000000040204200000000040200000800004000000000200000000000002080001800000000002000040010400008000800001400000000000200000080004800000000000000000014080000000000080000000000000000000400000000000000000008000210000000000000200000800188600000080000000000000000000000000004100010000000020000050001000000000120000000000020000000400000000000000002000208000004000000020000000000006400000001000080000000000000000000002000000000000008000000000001000000000000008000008000000000000000000040000200010000000000000808000000000040080000000001000040000000000000000200000000001000000000000040000000000000000000000020000000000020000000100000000000000000000400000000000001080020000000000080000100020008000080000000080000000000000000000012000000000082000000020000040002000000000100400000000020128090000000000020006000002004002000000000400100054000000010008000000000000020804100000004020000000000000000000400000000040000000000800000000008008000000008000000400000088000000000000000000000000000000200000080000120000010000025000800880000010000000040002000000000040000000080000000000000000000000800400000020000000001000080000004800010040010000010000000000000000000000000000020000000000000001040000000000004000000000000400004000000000000000010000010110008000000000000000020000000002000000000008808000000000005800200000000000000000000000000000808000000000000000000002000000000040000000000041020000000000000000000000400000000000000000000000000000000001000000000000000000000200080000000000820000000000300000000000000000210000000000400000400600000000020200000100042000080000c00000000000080000000180000000000000024401000000000000000c0004000000000100000000000020100098008000000000008002000000000028000090080044000080000000000000000000000000000000002000110000004000002000100000001008000000000000000000040000000800000000000004000000001000000008000020002000800100000000000000004000080000000000020008180000000020000800000001004200400040000000000004000000000000000000210000000010000040000003000008000010000080000000100002000000000000000400000000000002000000000020000004004000000000000400800200060400000000011000000000000004000000080010900000000004080000000200000000880000000000000000000000000090a0000000000020000004000006000000808000001008004000000000048000000801000110020000100020000000004000000000000008000000000000080200000000020080000000000000200408000000040000000008068000000000810000020100000000000000002008000000000040001000002000000000001000080000000000000000044000080080000000000001240000000000004000000000000800000000042000000000000008000000020000000000002200000800008000000008000000000000000000000002001000082801000000000024000020818000010000000000002000000000040000000001004000000000000040000000000000000008008020000000000880020000020000800000020100000000000000000004000080000008410000000024243000000000000200000000000000000000001000000000000002000080000001200000012000000200000080000000000000000000000000000000000000000008000001000000020000000040004000000010000000000001080000000000004000400200840800000010000000000010000000000280000100000042000000004000d00000000000001000000000000120008000000000000020000000000000800000040044000002000000010000c1804000004000000000000800010000080000000000000000002000001000810000000040100080000000000000004000000000100000100080000000000002100000000200010000000020100000000000000080001000000000200000000000040000004000200000000804000001000000100000000000040200100000008004000008000000102200000000000000000400000000200000000000000010004000000000008000000020000000000004000000002000000004000002000800000000000000000000000000000000000000400000000000100000000020000800800002000000000100000000000000000000000040004020000080000008000000000000000105000008001000000200000000000021080000000000000000a00040000200000000000000000400020000000800000000000002000000000000500000010400000400000000000080000004000004000000200100000000000000000000020002000004000000000002000000000000000000000000000000000000000400000000000000000000000a8102000000000000002000000000000000002200000000002000400000808000800800040000000000000004404000000000000000000320400000000000840000000000100200000000000000006000100080000800000000000000002000000000000000000000000108000000800000000040008000000010008000000000006000100001000000000080000000000008001000002000000000004000000020001000000000000000000200008000800000002000002000000200008c0000000000008000000000020000000100001100000000002410000000000000040010004000008000000000000800000000000300000100000004080000000040000000c00000002000004008040000000000000000000000200000000000000080000800000000000001008004000020000000000000800040002010000020000000000000040004800000200000000110000022000000000000000020000000200000c020000840000000088000000000010000000200000000040000000400120000000000000600000000202200080010000000000000000002000000008000000000001000802000000000080000010000000000000005000800000001000000200021800000002000000000000000180000000000000000100008000000000a00010001000000000000005000004000002800200000000000101000000000000010100000000000001000004000000000020000000000008000000000500000040000000000000400000000020410000000000000060000000000008200000000000060000080000000000000008000000011000000000400040000000002008000040000010000000110000000000060008000000000100000000002002008000010000000000000000200000000002080100000200000000011000000000000004000000000000c10000100000000000000010008100008000400000000000810400810008000000000400020000020010004100000000000000000000000000000500000000040000000000000000000000800000000001000080020000000000004000000001000001000000000000000001000000044100000000000300880000000020000000000000000000000000000040000000040020008108000030000000000000000000000020040020400000400000000000000100000000000801000000000101000000000000000000000000000000000001000000000000000000040000000000000200000000000000120000000000000000000000800000000040000800420200000000001000000000001400100000000000000000020040000001000280000000000010000000000080004000000004200000020000040200100080000000001c1000000000008000000000000000000000001000000000001000000000040000000000002004000000000040020000000000000080000000200000000002000010000000000012000800000000000000400000000000000000000000000000400800020000000000000000200000000000000002000400000000000000000000000900000400000000040000000010000000000004001000000020000000800400000c10000000000008000202800000008000000000011000000000000042000000002008000000000400000000200001000000000080200082000000004000000040008000000100000002010000000000000000000000000004002000208000000000002000002002001000000402000000000000000108000000000400000000000000000000400000008004800000000000000000000000200000000000000800001000000100000000000000200000000020040004082000003000000200800040000000002000000000000400800408000000000000000000000000008000000000001000100000000400200400000001000800000000200100000000000040000020000008000000200000000000000800000000040008000000000000000000010200000000000000012000000000008000004000000000000c102000000001020010000000000000200000000000000001010000000000200000000000000000000000110080000000000000808a00000800000102800002000000400000000000080000000048000100000000000000000000000020c000000020000000010400002200004000030040c00000124c0010000000000000000000000810010000000202000008000000c00044024000100000100000000000020040000000040000100001400000020000000000000000000000000000110000000000200080000000000050000000010000040080000000000801000000000100800000000000400000000020080000000000000008001000000000000000200000000000810000000000000080000100000010000000000010000000000000000040000200000000040002000008080000000000000000000000008000000008008000000000001000800000000004008000000000800204000004000000000020000000000401000000004000000000000000200000000004000000200100800000000200000020800000000c0000000000000000200000002000000800080000000100800000380000000100040000800000000100000000000020180000820000000000000000000800000000000000080000000000011004000000080040000000000000000000000008002010010080000001000400000000000000000000040000000102000000000040000000000000000000000000000000000050000204000000000000000000000010040000000000001002080100800000000000000000000000020200000000020000000000000480200000800080000400000000000800440000080020000080000000000010080000400100000000010000000000002010000010000000000800008000000000000020000000000404000000008880000000000020000108000004000000001000040000200000000000000800000000000300000000000000000000000000500000001000800000000040000000000000000000000000000000000000300000000000000000020000008010000880000000000010000000000040090000001400000000000400004000000000000000020085000000000000000010000000000000000100000004000000000000002000000010080000000080000000980000000008000800000008000000000000040000000000100000000804000000001200000080000200000000000000000000100000000000000000000010000080040000000000000000000000000000000000000100002000800000000000020000000000000000000000000000008000000000000000000020004000000000000820000000800000010000008008002000000000104000000000800000000000000000000000000200000000040000000000000000000000040000000000000000000000008000000008000000000000000000000008000000010000004000000004000001000000010000000000002000900000080400000000200004008000000000000002000000000000000080040000000200000000000000000800001000800000000200002040040000000000000100000800000020004000080004000000000000000000c00000000000001000000000800000000000000000400002080080000000200010000002402040008000600000400000000020000040000021000000100000000000020000018000000000002000010000000000000000000000000000000000000000000000100800000000000000000000000200000000010000000000000000000000002000000100000000000000200000200010000000000000000000000200000000000000000004020000000002002000000004000000000000000000000010000000100800000200000000008204000000000000400400000000000000c00000000000020008010400800000004000000000000014081000000000040000001000000000000000000000000000000000008041000000002000100400000000020000000000000000400800000080000000000080400002000020020000800000000008000000000004000000000a0004000000001000010000000110102000000208001000800002900000000001000410000000008000084440000000400200000000000040000000000000000000000000000000020000000000000081000000000210000002000000000004000000000002001000000010000000400000040000080040002000000008002000000000000000000000000002000000000000000200000000000000200000000000000000008001010000010000000000040004000000000880000001000000000000000082400400000000800000000000000000000400000000000210000000002000c0008000040000004000000100000000000022000000800000000000002400000400000404002000000000400000100400208008000000000000000000000000201200000000080280141200000008810000030000100004020000004400002002000000040000002008000100000000060020000000000000000000000000000000000001000000000020004001000400000800020001000080004000004020002000004040000000000000000020081000000000000000000200800000000000000000000000000000000000000000000000000000000000000200000000000000000002000000000008000000000000000000000000042000000000400000000000000000000000000000000000000020050000000000000200000000000000800000001008100000300000000000001000000002000010080002000000004000000200010000000000000000003002000000000000000000000000000000004000000400000040000000001000040102000004000800001000800000002000000200010000000000002000000000000000000004020400040000006000000000010000000000000000000000000000400000200c000010800048000000101081010008000002800000000004000004006000000000000018000000004003000000002020000800800020000010000000001000000000000004000000400100000000000400000080020101080000000000200008000800000000080000000102000200000000000040000000000000000000200000002404000000000000000000000000000100000000000001000000008200000100000000080040000000000000000001000000000000000020000000004000000000010000000040000000000080000200800000010001080000000060010000000008000000000000000000000001004000000000080000000000000000000000000000000300804040000000000000000000000000020000000080000000000000000000000004000008400000000000000004000000000000800000000000020000002000000000100000000000000400000000000040000000000004000820080000000200000000008000000000000000010000000000000000000000000000000000004000300000000000000000000000000002200002000100000001000000000000100000000000000040040000000000005000000009000080000000000000000008000020000020002000000000080000000000010000000040080000004008000000000010000810000082000000000000000001000000400000000300000000000002100008004000800000001400000000800000000001001000400000010080000000000800040000000000000000000401080400000200000000000000800000000000100000100040000000000000000010008000000000000000000000080040000000000000000000000000001000001000000200000000000000000000800000200000400002000200040000000000010004000040000080000000000000000004002000100000000200800400000000000080200000000000400020000000000000000000000000400000000000210000000000000000000000000000000800000200000000000020000000000c00000a00000000000000000020000000000000002000000020800000800000000000000000000002020000200000008000100000081000000000000002000000000000000100008000000000002080000000000000280000800000042000080088004000000000100000200080100000000000000000100010000800020000000008000000000000000000000000080000000000408000400000000024001000000004400200000008000020008200000000001000000400004008000000000002080000001020000000000000000000000100000000200000000000400420000000010000000000000041000000000408000000200080000008002000040000000008000000000201000000000000000000000000800000000000000000004008000000000c020000000000c2000000000020000000800002000000000000000000000008000000010000000000200000400400010000000000000000000000004000080110000010000000000a0200008000000080020000208011000200000018000000040090500080008000000000000000000200800000000000000000000000000000000000200000000000000000000001020820000000000000200000000200000040000020400000200008000000000000000002000000000000000000000000000002220800000000000000000000000000000040000001000080000200001080020000000000100080000000100004000000000000000000001000000000000000000040000000000900800000000000000000010000000020000000000800000000000000000000000000000000000000000000200000000000090008002000800000000000000000002000002000000000000001014000000000808002000020000000000000000000001001000000000800000004010082001000000000400000000200200000000000204000000000000000001100000000000000010000100000000840000408000000000080000000000000800000002000000000000008400c0200000000100000000000020000000000001008000080010080000000000000000000000800000200000001000000080000000100000400100080000000000000000010100000000000000000000000000000000000000020010000000000000100008000000000080000000000000020000000000000000000000800100000000000000000000001000000004000000800000000021000000004000000000000000000040044000080000000000002000012000000000000040080000000048002000000000000001000000000000000008020002000000000000000000000000000001044000000000000000000000000000000000000000000020000000000000040000000000000002000100000000008000c800000000000012400004000000000000000000000000400000400000000000000000000000000000010000000000000004020000000020000010000800000000000001000000000000020020000000000000800101000400000000000020000000000002000000000000000000000000080040040000008200000000080040000000020000000030000008000000000000000040000000000000000000010004000080080000000000000020008000800000000000000200100000082000000080000018008000200001600000000001000002000000000010000000000000000000000020010000000000002001000040000000028000000018004021000000010004000000000080000000020000004000000000000000000420000000000000000000000000000040020008a0080000011000800000000200002000000000080004000000000008000010000000000000000000000000000000800000080000000000001080000008000080000008000080200000000400000000000041002080000000200000000000000000000000000300000000000002000000000000000000000001002008000804000000000000001004000000040200000000000000000008000000000020000020000000004000000000000800000000000400020000000000000080000000000000000800008002000000000000000000000000080000000000000000000000410000000000000000040000000000000000044000100000000000000200400000002000c00004000000100000000100020000000044000004000000000000000040000000000010000010040002200000000100000000000000000000000000008000000020000000000000000000000000000000000000001004000000000000040000000000000000000000000000c000000000448000084000080420000020800004000200810000000000000000000000000000000000000000800000000808000400000000000000000200000000000020080000140020000000000000000100000040000000000040100000000020000000000000001000000010010002000200000800000000000000000000000000000008006000000010000800000000108000000000400020000000000000400000000000008000080000000000100000010000000040004000200000000000000000000000000000000000080000000010000000000000000000200000000000000000000040000000000000000400000010044202000000004000000008000000000040800000000020010004080000002000800200000000004000800000000010000000000002000000000000000000000800000000000000008001000020088004000004000000000000100000010010000000020014000000000000000800000000000000000000110000001000001800082000000000000088000001000001004000000080020000808000000900002000200000000000200000000000000000080000004000000000000000080000040000000000000010000001001000000000080000040000004000000020000200100100080000000200011000000000400000000000000000808000400000000000000600000000000c0000000000010004000000100000000000000800000014024000000000040000001000048020008000000000000000000000000000402000000000088004000000000000010000800000000000000000000000000880000084003000000000010808010000002001000000000040000000080000000000000008000000000000000000000000000000010000000000000000000000000000000000080408000000080000000008000000000010020000000000004000000000000000000000000000100002000000000000080000000001000000000000000000000010222000800000000000000010000008201000000000000800800200080000000000010000000000000000010000040100000200000004000000000000000000000000800000000000000000000000804040040000000000000020000080800000000000000004000c80000400000000000001000000000002202000000008000380000000400000001000001000000000000202100080000000000000040000000004000100000000100021000000000000020000000000082000000000c000004000000000001000000000000000000000020400000880000000000000000000800000000000000000000020000000008000001000000000000000000000000000000400200400000000000000000010000000020000000000820000000400000200100000000100010000000800000000000040001000040000000000800000000000100000002000000000000000000000000900000000000000000000080000000000001000000000000000800002000000000000020000000000000002000000000000000002000030001040000000040000000000000000000000010000000004000000010400000030100010000000000000024401000020000000408000000040020000800000c02000000000000000000000000000008000000000080810001020008100040000001010008004000000480000040000080000000000000000010000000800000000000800000000000480000002000000000000040000000000000000000000000000000000000040100000000000000000004000000200410000081600000028000000000000000000000000000000000000010000001004000000004009800240000010000080000002000001004808000000000000020080000000004080004000080000000000000000080000000000800008000000000004000000000000000000000000100000008001000000100000010040000000000044000000000000020000a00000004020000000000000020000000002040080100000000000000100000000000204400000000000080000020000000000200000000800000000000008000000000000100000000010000000008004040000000000008000000200000000000000008000020000000000000000000000000000000000000002000002008000c0000000010000000000000000000000000010000000000000000000100000000400002100000002000000000000004002000000080000000000000400800000800000000000000410000000080000000000000000000000000006000000400080000000020000000000001000010600000000000080000000000000044020004000000100004800020020100001000000000000000000000000000020000000000020000000200000000000000000000000000000008000000200000000000080000100100000000000400000000284280000000800000000000008000020000000020000000000000400000000000000800000000000000020000000002200008004000000080080006000008000000000204010000000000080000000000800004800200200000000040000000000400000000020000000020000000001004000000020000020000000000000088000400000090800200000000000000200000000000100000000000000000000000020200100000000040000500000000000084100000040000880000024000008000002000000000000000000000000000000000000000008000000000010000000008048000010000000000000000000001000000000800000002000000010000000c0000080000080000000001400000000000080000000000000000004000000000600001200100000002000400008800001000000000000000000000000000800004400000010000000000040000000000000100000000000002000000000200000000000000880004000100100000080020000000000000000400000000000000804000000204000000000090000000000000000000010006000000000000010000000000000000004000000000200080000002000000200000100000000000000020000000000000000002001000040000000410010000000000010002000000000001000021000000000080020004000000000080000000000000000000410000000000004400041000000000000100000000000820500002000100000400200822000800000000008000000010001000000000001000000000000000800020000400800010000000000002020001000000000010000100000000000000010001000000004008002000000000000000000004004000000001080410200000000002000000000000808000000800201004000000000000008040000002000000000008000000000000100000040000000000004000400000000000000000000024000000000000000400000000008000000a80000000000000800000000010100080040000080000000000008000200000000000001000000000000000000000000000000400000004000000080001000000000000000001000000000000000040400000010002000000000000000000280020008000000000080000000000000000000000000000000000000008000010000000000040000000000040000000000000000000000200400000010000000000002000000000000040000002000002000400000000200800048000000000000000000000000000000010000000000000000004000000080040000000000140020000000001000000820020000000000000000000000000000400000800108000004001000004000000004000f000000008000800002000000200000000020000004000000080000000000010800000000040000800001000080000000000000000000000100008c000000000000004000000000000000000000000000000010000820040000000002000000000000400000000008000000401000008000000000000020000010008004000001000080200000010000000014000000010000018200000004002000080000000000000010020000000800000400000000000000000000000000011000002000000000001000000000008000000006210000100000000000004000000000000000000800000000000000000100000000000000041100000000100000000000010000000000000000000000088000000000040400000000000000200000000000000000000040000004000000000201010000000000002000000210000000000000010000010000000000000001000004000040000001000000040000000000000000000000000000c000000000000200180000400000802000000000100000000800400008004000000000000080000000000100000000000100400000400102000000001000008000000200800000000000080000020003004000000000000000000000004000000100000000000000001000080000000000000000000800004000000200000800040000001000000100000800000000000000400000400000481000000004000200080400000800002000000000000000000080004000802000100000200000000000000100000000400000000000001400020400020000800001000004000001a0000000000010444000000100001040040001100024000008000000802000000400800001000010000000020000000800000000000100080800000000000000000044400000000010400000000000040000000000808000000050000000000000000000000000000000000000100000001000000000000000080000000000000000100000000000000080000000000000201000008000840000000000008000400000000000000800000000000020100000001000000001000000000000000000000000004010000000000080000000000000200000000000040200000000000000000000000400000040000002a20400000000000000400800000000020000000000000000100002400000000000000000088000000000c00000800000000800200080000000000000200000000000440000001000000401000424000800040000000000800000000000010000000000000010800000000000000008120088000000000004001000000000001080400c000000000000090080800000002000202000000000100c00000000000000000000000000020800000000000000000000400000400000001000001000000000000200010000000022001000000000000008000000000000022000000000004000800000000000000000000040000000000000000000000000000000420000000000000400000200000000000800000000000080000000000000000c000000000000000000000600100000400001040000040000000000048000000000000080000000000000000000000000000400000000000004000100000000440000000000002100080000040020000000800000000000000000000000000200002020000000101001000000000480000000000001000000000000200000080000000020000020000004001020000000000000000020000000000000000400004000400000000005000000000400000014000000000000000000000000000000008000000000800000000000000000004000000000004000000000000000000101000000000000000000000000100000000000000000000000000060000000000000000000200200000000000000000200000010001000000000000000010100010000000008000000000400000000800200100000000000000000004000000008000400000100000000000001008000000410041000010202000100400000000001000004000000000401020000004080004000000000000000000000000000000000800000000000000000010000020000000000800000000000408004000010001000000000000000200000000002004000200000000402000000000000008000000020000000400000000200000118400000010000000003000000000080040020000200000000000000880200000000100004800000000000100000000000000000100000000000000000000000400000000000000800000000000104000020000000800006410000000000000200000000200000000000000000040000600401000000000000001800000000000000008040002000000000000208000008000001800100000040100000400000000000000000000000200002000000000080200000000008001000000000000288010004000000003000000000000000000001000002000800440010000001000600001000004000000000089040010000000000000001000000000000300000a00000000c0000000000018000040002800004000004000000080000000000030200800008008000402000000000000000000000000000008040000010008000000404000300000000110000800000002800100000020000000018040080200000000410000800000002000104000000000000080000000000000000000000000080004000000000000400000000000208000100000000000000080000000000000000080860008004000000000004000000000000000000000000000000001000004000200000000000000001000004000080000000000000800000808000000000002000000000000400400000000800000000000000000000000000000102000100000000000000000000102c00000000000200000000024000800000000000000001000400240001000000000020004000180000000804000200000020002000200080000002000a0002000000010000000002000000200000000000000040000000088040200000000009100000000000020000000040020000000000000400400800000000008000100021001000000000000000000400000000000000000000000000100000000000000000000000000000000010000000000000000000000000000000010020000000000010000000000000000000000840010400000080000000000000000000000000000500000008000000000040000000000000000040000000000a00002000008000004000000000000010000000000002000000000000200000400000000000000000000000000000000000000000000002080040000000000000000000000000000000010000000000000000000000400000000040000000000000000001000800400000204100000000000008000400040000040000000040000000400004000000000000001200000000010000200000000000804000800000000000000000000010000000000800000010000000000000000400000000000001002000008000200000000000000000000000010008004000000800000000000410000000000000000004000004040000000000000040000000000000000000000004000000000000000004024000000000400000000000000000000000100000000000000000000000000000020100000000000000000000000000100000010100000000000400000000000000000000200000080000000000100000000204901000000000040000000400000000020001000000200080000000000000600000000000008000010200000000000000108000000000000000000000008000280001000000100020000000000000002000000000000000000240000000002000000000000000000000000000000000000000020010000200004000200124008000000000000020400000088000000000000000000008000000000040002000100000000300000880000000100000000000000000080000080000000000002000000000101002000000000000000000000000010001000000000000000440000002000100000000100000000000800100000000080240000000000200000000000800000200002000000010000000000000000000000000000000000902044000000800000000008000000040000000000000000000000000000208000840008000000000000006000200000800400800000000000000000000010000000004000008000000000000000000008000000008000000108000000000000000400000000000001002000000000000080000000002000040000000000000000000000000800000000000062000000001000400000000000000000000120000000000004400080000008000000000080000000000004000000040000000000002000000000000048040000000001000000000000800000000400000002000000001000004001080000040000002000000000800000800010000000010000000001000000000000000000800002000802000000000000000800000000000000040000000000000000080040001000000000000004000008020010800000000010000000000c0000000000100000000400100000000000000008902001000000000000000000000000000000010000000000000000001000400000000800800000000000001001000080000000000000000000000000000000004100010a000200000810000000000000000000000020000000000003000010001000000000000044000000088000820010000000100000800800000000010003000000000000400002000000080000200000001000040000000000400000000000400000003000000400000004000000000011800000020000100000001000000000000000000000000020000000000000020000020000000000000000000011000000000080004000000000000018000800005000050000000000008000001000004008000000000000002a01000040000000000010000040000000024000000040001400001010500000400002801008200000080200000000000000000000200010000000400801000000204100000080000010008900000002100800000000000280100000001000c000000000009000201000018000000000080000000040000001000000000000000400020000000000000000001800000000000900000000000000000000000200000000100000000040020000000000000000008000000012040000000000000000024000400000000100000000000020000000000020000000000008000000100000000008000000000000000010200000000010000800000000008000000100010000000000080000000000000000108020802000000000002000000000010000100002000000001000100000208100000000008001000000000008004000002000020d008400800140400060002020412044000440000008000200000000000020a00000000000000900004000000100000000000000400002000000010000000000000040040000000008000000000009000000000000000000004000080000080090040000000001000000000040000500000000000000040000400000000000000010000c08000000000002000002000400440000008000000020000008000000000000000000001000200000000000000000000000810010000000000000000000000000000000000000400000000000040040000000000200010000002000200000000000000812001002000012000012000000000000000000000000000000000000000080000000000000000200100000800008000000000000000082000000000000008000000000002002000000000000000006000000002000000004000000000000000000000000000001802000000000100000800000000004008002000000000000000000000400000028000001004400000000300001000000000000200000004080000400100000000000000280000024000000000008001000000000000040000000000000000000000200000000000000000100000040000000400000000000000000000100000000000002000108000010000800001000010000000000000000000000004020204000004000000000000010000000000802000800000000002000010000000000020040000000000008000000000080000000010004000000000000000000020000000000000000800000000000800480000110000040004001000200000010010000000000000000420020000100000004000002100200000000008000000000001000000000200000000000000080000000000000004000000000000800200000000000200000000000010000000000000000000100200000000008000000000000000400000000000000000000000000090000400002010300000180000040010000000000000000800001080000000000000020000000040000000080000100000800000022000040000020001000910000000000020040000000005008000000000080000000000000000002000000028000400200000000000000000080000200800000040001000000004000000000500000000000000400010000000080002000000000020000800008000000000000000000020000002000000000000000000400080000000000000000000000000000024001000000400000000000200020000000008810000000000140000200000000000000050000000040000100000000000c2041000800400008000400000000000000800000000008800000000001000050020440004000000000000020040000000004000000000000200000000000000000000240800000000000100000000000000000000001000000000000000020000001000000000000000800000020000000000000000000000000000000010000000008010004000008000000000002040000020000000000000000000000000000082000000000000008000000010041004000000200000000000000000000000010000000000000200000000000004000000000800000800000000000000000000000000010000000000000000000000000000008000800000000000000000000000a0008000000000081000000000400004800000000000000000000001000000000000000000000000000080004000000040000000000000001000000000000000008040000200001000100400000008000000000008000001000000200000000000000000040020000000002000000000000000402010100040000000000000002000000000000000000000000001010000000000000000000004000000000000300000000000000002400000000000000400000000000000004000010808100080000002004000420008000000000080040000010000000000000000000000000040000000000000000000000020004020000000000000000080000000000000000000000000000000000000000400080000000c00000000000000000400080002000800020800000000000000004000000000000000018000000000800010000000000000008100020401000000000002000008000002000000060000000100004400040000000000000020000004400000000000000000000000028000000000000000400000900400020000010000000000040000000010000080010000000000000424080004000003000200020001200080000000000000000800800000100100000048000000000007000000000000000000000000004400000000000201020000000000200080000000220050000002000000201008000000080000028000000000000000000000000200000000000000000000000000000000000000008000000000000000000000000000800000440000000080008020000000000000100400502020000200100000000000100000000001000000004400000000020000001000000000000000400000000000020080000000000000000000008008000000000030210000000000000000040000020000000100000040000020000800000000400000000004100000000000010000000200000000000080200010000010000801000000000000000000000000020100c0100000080000000000000000000021000000008000048008000400008000010000000008001000000000001000000000000000004004006000000010000000000002000080000000800000001002002400000000000400000000000020000001000000001000000000100010200000000000000800204000000100000000001000000020000000000000000000000000080000000000000000000000000000000000000000000000000000000002000000200000004100600000000000014000000000000400000000000000000100040000000000000000000000000004000000000000000000000000000030000000000000080000000420010008000000000000000000000000000000200000000000000800000800000000200100000000000000400002010001000108000020000080000000000000000000040000004000000001000440080010000000000200000000400840000010000000000028820800002000000002000000000000480000008000000000000000004000002800000010000000000002000000000000100040000000000000000000000000000000000000000000020000000008000000000000000000000000000000001040080000000300000000000000020008010000000000020000002000000000060820000020000000040001010000100800000000000000000000000000000000000000000000100000000000000100000000004000000080001000000020020800000000010000000000000000000000800004000200000000000000000000000008000000020100000400000800000020080020200000002000010008000000400000000000002000000414260000000000000000000000000000000820000020018000000000000020000000010000080000000000010020000000000000800000044010000000000000004000000800000100401000000000000000000000000000000000001000000000004000000010000000000001000000000000000000000010000000100000000000010000020020000000000000000000003808000000000000000000000004008000000000000000800200000100000000000080400000000000002000000200000009000001100001000400000c00800000000080000000000000008000200000040000400040480000000000000000000000000800000000000000000000000008840000000000000000000000000202004000000006000000100000080000000000000000000480c000000800000040004000000000d000808204000020020000000004020000000000000080020400000010020000000000000000000000000000000000000000000000000000000008000000000000010400000000000000000010000000000000000000040080000000008000008000004000000000008000000000018000200000000000000000000000002200000000000000000000004104000000000080010000000000002000000004000000040000000000000000804010000000100000000000000000000000040000000101000000001000000000000100000008000002000000100000000100000000000000000000004000000000002000804100010000000000000000081008000000408020010000000000000044002000000000000000100040000000000000002000000005000000000800000420000080000000000010000000000000000000c0000000000000000000200000000000080000000000000000000000000000000000040000000000000000008000002000000c4024000000000000000000802000000100100008200042000001000000000000000400000000000000000012000000120000000000100000000000000000003004000000000000000001000001000040001000000010000000000001000000000200040004000000000010000200240000000000000200000401000000800000008000000000000820000000002000000000000000040000000400000000004001000000000400200000082000000000000000000000800000004000000000000000200000000002000880000841000100000000000000000000002000000000400800000000000000000001000009000000000000000000200000010240000000000000800000001004100000002000000000100000000001000000000018200000400000000000000000000000000000400000000008000200000000001004000000000000000000800080000000000008004000000000000100004000000000000000200002000000000010000000000000000000000000800200000040000000010080040040010000000000000000000000000020000000000000000000000000000000400000100040410000000004000000008000000400000000c00000000000000000000000000000001000000000008020000000100000000000000000000020000000000000000000020000000200000000400880000000000000000000000000800000000000000000000210000000002010200001000200000400000002000010008000000000048000200000000020000000000004000000000000000048004000000000000000000001000400000000000000000800030000000000000100000000000000020020400200000004008001820000002000000000100000000010000000800800000000040000000000000020000008040000040000080000000000000000210000000002000000204000000000000000000080000400800000000000000002001110008000004010080040000000000000400002000000000040010000000000002000000100000000000000200090000008000000000000000000000100100000000000000000000000000000006000010008020012000000402002000000820000004000000400020010000000000000000000000020000008000020000000000081202000010080000a00000200000100008004000000080000000040000000000000000104001000000002820008002080000000000008000000000001080000000000020200001200000000000801000000000000000000000220010000850040000000004000000080040000040000000000000000002000000000000000000014000000400000000000100000400000000401002000000000004000009000008808000020000000000085800000000000408000000000000000000000000000800010300040040000001090000100100000000020000201000000200000000100000000000042c0000000000008200000000000044000000000000000800800000002000000000000000000002000000000000000000080000000000000200000000400000010000200000420004000000000000000000000000000000100008000100000000a0400000000000000000500000800000000000000000000000020000000000000000400000000040000004000000000000000000020202000000100000000020084000000100000000000000000000000000000000000000000001000000000100000000000000001000000010200400000008800000040002160000000002000000000000480000020031000000000002000000000800000002040000000000020000000000001000000000080000000040000000000000201002000000000000000002000000400000000022000000000000100000000040000000000000000000000400000000000080000000001000400000000000004000000000010000000000008002020000020000000000000000000000000400000800000040000200000000000080408000200001000200000010080000040000000000012010004000000200000000000000000000000800000004000002000400008000000004000020000000000004000000800600000000000000000000000000000000040100000020000080000400000000000003000000000000a00000080000002000000000040000000000000100002200040420002000000000000000000000040020000000000000002004000000008080002000010100000000000000000404000000000000000000800000004020000000000000000000800000000002000000000000000008000008010000000000000040000400000008021001000900000000200000040010000000000000000001000000820020000000000000000000000008002000100000000004000800000000010002210000000040520800000008000000c000000000201010001000000800000000402000000000002004000004000002000000110000000000002000000000000000000000000000000800001000000000000004000000801000800000000040000000000000004000200400100400000000000000008000000000000000000000000000000000000040000800000204000001000040010000000000000000028040000180000000000000001100000001000000000000401000000000000000000000000000000040200000000000880400000000000000000040000000001000000800000100000000000040000000000002100002000000020000000000800001000800001000000000000000000000020000480800000000000000a000000000000000001000000000000030080000000000000002100000010010000004000000000008000000004000200010004000000002000000000000200100044000000000000000000000040000000001000c00000000010000000002808000000000000000004000000000000004000042000000000008000000000000000004002008000000000044000000000000200400000100000000000000000000801000000000000000060200001000000000100000000004000200000002000000008200810000000000000000000080000010000040100000000000000400040020000080800108009000000000000040080000000000000000000000000000000000000000000000000000000000000000000000100102000000000000000020001080000000004000000010000000000000102000000004000010000000000000000000000000002000000080201000c1000000200000c000000009000021002001000504020000000000001000000000200000008000000000000000000000080000000002000000000000000080008000000000000002000000400000020001000000004020000000000000001000000000080000100000000800000000000000000000000000000081000000000840000000002000100000000000020000000000080000000000000008000040000000000000002000000000000008000000000000000000108000008000000000000004080020000000400200100002000040000000000000400000100080000800000000002600000000080002080000000001000000800000000000000000110060000040022000000000000000200100000000000000000040000000004000000000400000100000000004001100000000000400000000000000020080040000004000000200000000000080041002080000000002000000000000000040000000100000001000060400000040000180000000240020000000000000000004002000000080004030020100040000001000000000000008000c0000004000008000000000000000002000008000800028000041000001110000c000000000000040400010080000000000801000800000a00000000001000000000000000000008000000000000020000000000004000000800000040000000000000200000000000004010400000000200000a0000000400000044000000000000400400020400000000080100000000400200000000000000002000000000000000003000000000000000000402000040000000004002000000000000040000000000000050008028000100000000800000000000008000000000800000800420000000004000110000000010080000040006000000100082010020000000002000000080200003008000208000000000040080040000000400a001000000000400200000000000000000000000000000400020000300000002000000000000000000000020012000000000000000000000004000004000000000101200100000400000000000000000200800000000000000000000000200000000040000000000000000000004400000000040001000000020000200000000000010000000c00000000000000000000000000000000000000000042000008400000400040000000001000000000200200000000002000008400000200040000000000000000008000400000000300000000000000000000000000000000000000000000000000000010000001800000000000000000000008000000000000000004080004500000000000000000000000000000000000000100000000000000400080000000000000200000000000840800000100000200000000000000000002000020000000000000000200000204000000000800020000002000000000000000020000001004000000200000001000000000000300400200000000000000000000000400000000000001800004000000000000000000000040000010000012000000000000800080000008002000000000000000020400000000000040100000000400200080800001400000000008200000000000080000080000000000000020000000010080000400002000400000040000000000020010000000800000000000000000000000080002000008200002020001000000000000000000000010400008000000000000000000205180000000000104000000000000800004000000010000200008008100000000000000400010000000080000000111000000000000000082000000000800000024010000000040400049800000000008000000000000000000022000000000000000400000000100000000000000008000040030000000000000080000022000000008000000000000000004000001000040000000000000000000000000000000600000000000002000040000090008010084000001000000000002810400000000000000000000100000000800000000000000002000000000000820000008024400000008000000100000000000000001000180000000004000400010000800020000040030000000008000080000000100100000401000a0000000008010000000000000000002000000000020080000001000000002001000000002000000000000002000020000000200408000200000000000000000000010000800000000000000000000100000000400020400000002000080100000000001000000000000000001000004000000000000401900000800000004080004000000c0004004000000080000000000000000002000000100000008000000002000000400000000000000000000000000000048000000104000000000000030000000000802000000000000000000000000000000000000000000001400000000000000000000000000200000000000000000000000000000000010000000000020001001000008000000000000000000000000000000000000200800064000000000010000001000000000000000000000000000000000000000000000000000000800000000000020000000000000000010400040000100000000000000000000000200000000800000000000000000040000010000004000800001000002000000000000000000000500804000000002000000020000000000000000000004000000000000000000000000000000000c0004000000000004000000000000000000800000000000008000000000000010000000000000000000000000000400000028000004001000021000010000000100202040000090000000000001000000104100000000000020010008000000010000a4000000081000010000000000182000220000000001000000000000001000000000600020080000000004000020000002000000000200080000000000000000000000000000000400000000000000000004300000080000000404000010200080000000002000000800400010800400000000000000800202000802000002000000040000000000000000000044000000000000000000400080010008000008500000904000000040000000010000000000000000000000000000020000000100000000000000401000000000000000000000000000000014000018000000040000400140008000000000400000001000000001008000000100000000000000000000000040000002020000000000000800000000088002000080080000400000000000000000004000000001000000010000000000080000000002000004000000000000000040020000240000000000200000040000000000000000000000002000000000000000080000000a000000000000000000004000000008000400000000000000020000000000004000000000000000c004000000000000000000000008004000000010000000041000800000000000000000000001000000000000000000800100000000800400008040002801000400000c00200000000002000000000000400000020000000084000000000400000000000008000000000000000000000000000000040000200000000900000100000020400200011000000000000004010000000200000000000000000000002000080000000000000000000000000000000000400000000000000001000000000000004000000020020810000000800000020010000000000000000000000282000000000000000800000020000000400000000000080000800020000000000000800000000000100000000020000008000000000020004300100000400a0000002000002200000000000000000000000004005000008000000010004020000000040004800000000000000004002000000000000000000000000400000000000080000000000000000001000000009004000000040000000000000000000000410000000000400000000000000001000040000000000000000000040000010000000000000000000080000000080000000200001000100000000000000000000000000000000000000004000000800001001800000004c0000000000080000000000000000094200000000000000028000000001000000000000000001040000000008020000020000020000080000004100020200000000001000000004000000000020800000000000000208000000400000040000004000000010900000000004000000000000008010000000000000400000002400100082000000100000220000000000040800000000400800000000000000000000000000000040000000000000100000000000000080022000000000040400010000000000000180000000001000000000008400000000002000000000004000000000080000040008000080000008000000001001000000000100004011000000080810000602400000400000400000080000000000000000004040000000000008000800000000000000000000200100004000000000080000000000401000000400000400000000000000000000000000000400000080000000044000008020040000000000000000000000010010000000000010000004000000800208a0000100000008004820000000008000000008000008011000000000000000000000000000000010000200000001008800002000004000000000800000000000000000000000200000000080000000000000000000000000000000000000000000000100020002080004400003000002081000000000400000010000004000000000010000000001801400000004000000000000000000000002120000000001008000000000001200000000000000400000000004000000000060201000002080000000400000010000000000d200000000000000000000002000000010000010020002000020002004000000000020010000000080002050400000000000000040000000000000004000000000000008000001000000080000000000000004000a00000200000000000020080000010000040001000000004000200010c00000000404001000000001402200000000000008004000080008010000000004002000000000000048000000000001000000000000000000000084100000000000000000000000000000000000000000000000080000000000000000000000090208000000000010002400000000000000000000000000000000000000000002800000080000000508000000002080002010006000000000000000801004000020000004000010000000800000000000c00000000000000020000000010000100020000041000010001008420001000001000000000020040000100000000200000001c0000060002000000001004000000000000000000000000004000180000000010000000020000040000004000408200000000010000000000000000000000000000000000001400000000020000000008000008000400028000010000004000000000081000000000000004000200000000000004000000808200010000002000000000000010000800000010000001008000000000040000000000000000000000000000000000000000000000000000000040100000000000000001000000000000000000000000000004200002000000000010000000000020000000000000000000004000000000090000100000000004000000000000008000000000000000008000000008000140000000002020000004000008000040000001000000000200000090000000000000020880000008000000200200000004000000001000000000000000110000000000040000000000000000000000040002000000002000000000080000002000020c00400000000100000000002010000009001000050108004000000000020822000008000400130000000000000000000010080101000060800000010000000000008040020000000008000000008000004000000000000002000010000000000000000000000000000000000000000000400200000000000040000100000020000000000000000000000000010000000008000000000000000000002020000040000000080000000000000000000000000080000000020400004000010000000000001000000000000020000000000000000000080000000000080000000080000000000000000401000000000080000000000800000000000000000000000100000000008010000000000001000000800040000000000028000000000010400000008000000000001020000000004004000000010002000000000040100000011008000000000000000000000000020011010000000800000200000001004000000000000800000000002000000000008000000000300000000000000400000000004081004001000000200000004000000100000800208800400000040030180000000000000000000000000000000000000040008004100080008400600000000000400000000000000000000002008004002000000000110088002000002001000000000000001080080000000200200400000102000000000000000000000000002000800008200000002000000000200608010000000000000000000088010000000080000080000200000020008020001000000000100000000000002000000000a000801000000000000000000600060000000000000000000000401000000000000000000000000000100000000000010400000000000080080000000000801000000001000000010000100000000001000000000000000000000002000104000000000020000000000000010080000208000000000040000400000000000400000000000000000000000000400000001000000000000000000000000000000000000014000000000001000000030000008001000000000010004000000000000000040000000000000000080000000800000000000000020000020000002000014000000000000000000000000000000000000000000500000880000040001000000000000000008100800001000800080000200000000004000840000080005120000040000100011002008000000000800000200000000000000001800000001000002008400100000c000208021000080040000000000040010000000202a00000100000000010000001000000008000000000000000040440000100000000010000e000001000001802000000000080000000000000100000000000000001000400000000004008000000041800020080080100000008000060000000000000000040000000040000000010100000000008040000000880008000000800000000000000000000000000000000000000080000000000800010000002000000004000000000110000000040008000000000020000248000000010000000800000400000000100000000000000000040000000000100a0000000000000008000008000000000000000200000100040000000000000002000400000000c10200000004000000000000810000000000400001000000000000000002000108000400000000080000110000000240000000420200800001000400900000002004000000000000000040000000000000000000008800000000420002800000800000400000000040000000000000008000006000000000004000000400000001d000012000000000002010000800020000000000800080001800042010000840000410000000008000000000000000000000000000800001100000002000201000000400000880000000000000000020000000000000400010000000a0011000000002200000000010040000008440140000000000000220000000800000000022002000011001000400001000100000000000900400000002000000004000000000800000028002002200000000000400401000000800000000000020000000000040000c100008000800000000000480004020000000000010000002800002800000000000400000041200003000000000010200040000000000000000000008001000002000000080020000008000004000000000000000000000000080040000000010020020000024000400000020811001000010002000000000000000003000000000000020000000000020000002004000000000000000000000000000010100000000020000000000000000000400000000000000000010000004000002000100080002000000000020000000000000180000000000010000002008000000000001200401004000000010000000000020000000000000040000040000000000000100000400000000000040000008000000020000001008000000004010000120100000020000008000000000000020000000000000000000000000020000000000400000020400880040000000000000000000000006000000000000000000010000040000100000000000000210000000000000000000000000000009000000020000020040000000004000008000002000000020000240000200000000800000020000000000000080020000000010004001000000000000000000000008000000000800000000000000000000000000000000000000000000004000800010000000000080000000000000000003000000000000000000000000008040000000000000100000000000100000000000202000020800010040000000000000000000000000000000040000000000000000000000100000000000000000002000010000000000000000000000000c0000100000100000000004000000802000100012000000000800040010048000000000040000000000000100000000000000000020001000000080000000000000024000002000000000000004040000000000000000000000000000000000000000000000000080002900080000002008000000000001001000000000000000000000010000000000000100000020040000000000000400000a0000000000000800000080000202000000000020400000000000800000010000000000000000000000000000000000000000000000004400200000000000000500000000000000000000040000000000000000080000800000000800000001008000800040000000000000000010000000000000000000001000008000000002000000800000000000000040002000000000008080000000000000010000020000000009000000000000000000000000000000000000000002000000a000000000000000000000000100000000000000000000010040000001000000008000006020000000000800240020000000000000040000140000000000000000010000480000000040400020110008802000000000400000000800000001000000008000100000000002000000080000400000400004000000000000000000000080000000000000000000000000000000000000000020000000000000000002000000200000000000000000000000004000000000004000080001000000000000000000000000000200200000000000000000000001000004000000000000000000000008000020000004000000000000200200300000000000000000000c00000080000000000000000000000000000020002000000010000000000000000008000000000002001000000080000002000010000000010000001000001000400040000000000000000000000400000000000080004000110000000000000004200100002000002000000000000000000000040000000000800000000000003000000000000000002000000000000000000000000200000000000000000000800000000000400000800000000000000000000000000080000000000008020001000000020000000080000010000080000100000000000010000000810000040000000000020000020000010010000000200200020000000000000000000000000000000000140000000000000000000402000004000000000000000000000009000000000000000000020002000000004000000000000000000000000800440000890000000000000000000000000000002008200008000000000088004000000200008000000020000000040000000001000000000000040400010000840000000000000000000020000000000001080000300020010000000000000004004200000000000000000002000400000200000000000000000850000001000000000000000100000008000400000000000100004000400000000000001000000000000210020000000108000000000000000010000402000003000000000400000100000080000000000000001000000000000100000000000000800040002000004008000001000000000000000000010028000000000000000000600000000000000000000000200000000000000000000000100000040010010001000000000000400000220000040000004000008020000000800000000000000000000000000008000800001000800000000010010000004000000020040000002000000140500000800000001000903000010204b4040000000000200000000000008000080200000028800000008004000000000000400000000000000001002000042000000c00000000000800000000000001000000080400000010000000000000021000080000020000000000000010000040200000000000000800400000000900040000000000000200000000000000000c000000000000008000008000010000000000000000000001000000002000000080100008000000000000000001400080000000000850000000000002000000110200400020000000080000000000000000000000000000200000000010000102000000004000000000000000000080000000000400000000000000000000010020000000000000000020000001000400000308000000000000000000000000000000000200a8008008000000000000800080000100080000000000000020002000000204000000000000010040002008002200400000000000000000000000000000000000004000000000008040000000000000000000000000000020000000000000000000000010000000000001000000040000000000000080004100840020040001080002080200000000000020000010000800000000400000000001000000000000000000001000000080008000400000000022001001000004400300000080000000000004000009002000000000020000000100000000000000010000000001301800000000000000040000008000000000011000000000000000000100010000000200400000000000480000100102010000200010440000000000000000001090001000000080000024000002000004000400000010000000000000010040002000000000000000001000000000000005001000000800800000200000004000000000000000002000000000000800100000000000000000400000000000000280000000000000000002000080000008000000200000000080050000000000000001010000200000000010008000040000802002000000010000000000002800000000001000000000800000002000024080001008000001000000000000000000a000200400000020000000000014000000000000080000080004400000880000800000000000000000000000000000000000080010000100010000000001000000000000000000000000000000800000000200101000200000008000000000002000008000010000020000000001000000000100200000000000400000000080080000001010200000000600000040000200000010022008000009000000400000000100000010000800400000000000082000000000000000000000004200000000020200000000000000240000002000020000000000040000000000000000000000000010000000000000000004000000000000000000000000004002000000000800000800000000000008001000000000000080040208001000001000000044100000000000900020000008020000000000000000000800000000000000000410000020000100000000000000000000010000000000800000001000001000000000020040020010000002000000000000000000000000000020000000000000000000002000000000000001400800000000000100000000000000004000000000000000000100000000002000008000000000000020080004000000000000001000088000000000000200000004001040800002000000000000000000000000000000000000000001082000000400000009000001000001000008200a0808000000400006000000000004000000000000000000020000000000000000000480000000024080004000400010020400000000000000000000000000000000000000000000000000080001000000010000000000800000000002000062000000000000000000000000000000400900000000010040102000000004022000001000000000000020020000000000000000800400008000a4000200008000000000000001000000000000004040000801400800400000400000100200000004100000000000040000000004000000010000000000000000000000000040500080000080800200000000010000000000000100000000000000200001040000803400000000000421022000002108200000020000000000000002080000000000000000000000000000400118b000201000000000000012000000000020000800080000001400020000100000020040008000000000000500004000040100000008a00400000008002800000000200580000000000000000042010020000040100000004008000000000010040000004002000100000000000020060000000000000004000220480020000200000400000000088000000080000000800040400000000040000000004014000000080004000000000000010020020000002000020080000002020091000000000010000000000040020000200000000000004000000000000000000000000088000000080000000000000000000000100000000010800040000800004000000000040010004000020002000000000000400800009400000000000040000000030001400010000000000000040100000003008010000000400000000100040600000000000820800000008000100000410000000000000000000000000000000002010002000000000040400800020008040000000200000000000000100004000000000004004002000000000010000000000080020000800008000000000040044002000000001000008000000000001000000400400010102001002000000100a000000000000000003000000080000000000001020000000000000000000000000000000010000200000020000000000000000000000000108000020001000000008000080000000020200080000004000000000000000000080000200020000000040000000002000004000000000000010028000000000000808002000008008080000810000000000000000000010000000000000044000080018048010000002004006000102000000000000088000020000001000000200100000000020000000000000000000800004000008000000a000080000400030002100200000000000460000000100180000000010040004020000081008800800200000000000000000000010008000020000000000000000000080400000000000000000004200000004410000020000010000000000002000000000000800004000020000000000000000000402000000002100080000000120400000400100001401202000000600002000800008000000000000000000000000000000008000000000000000000200400000000001000000000000000000000000000004000000000090000010000004c00000000010000010800800000000000000000000080000100040000000000000010100000000884000000000000000020001000080000000006000200000080000040000000200800000008040010000000000000201000000000000004010000000000800000080004000008004040000000000000200800000000020000102040000000000000020002000000010200000800000000000800000008000040000400002028100000000000000000020000000820000000000000008002000000000000000004000000400000080000000000000011800400001000000000000000000000000880000000000080000800020020008000002002000000008000000000000114000100000000000000000000200000000080000008000000020020008000080000200020400200028006080040001800000200100200000000000000000080004000000000400200000800000000000000000008000000008800400000040000000000100000000000000400000000000080080000400000040000021000200001000200000000400000000000012040000000800000100000000c40020080000000012001000003002000104000044000000000000100001000000000000011001000000000000084001000000004200000000050240000000000002000000000005000000000000000000020001004008800000000000000000000000040000000000000000000000000000000000040000010008004002880000200002000000000400000020000000000040000800400008000000000120180000008000008010000000000000000200001200000004002200801000008000100080000200020000000001010000008000042220000000808008000000006001004001000400000000000000000000000000002000000008000002000800400000049008000200001000000000000000020400000000000010000000001000004000000040000010040000004002808000000002040100000a00000000000042000000000800500000000000010000000400000000004001020001041000000000c082000000000010008000004102000000000000000000000004000000028000000c0042000000000000000000000080000110000800000200010200400000000000000000000400080000000000000001000000002008000000000000020000010100004000000000008004000000000000000000000802000020000108000000000010820000000000004000000000000000200020000000208000000002000004200000000000000004000200004000210000080000400040004004000008200040000000002802000000000000000020800202100000000000800000000002100000c000000000840000800000000000004000000000000000002200000080000000000060000000000000080000000000010000000000008000000000000000000000002000000000800000000002008000000800000000000000000000000000000011004000001000000000000000010000000000008000004000000000404000000000000000000000008000600200000000000000400000001000008000000000000000000060100000000208000000000000000000000000000020000000000000000000008000000000000000210000400800002010000000000000001200000020100004000004020000000000000000000002200000400000800000000004002010000800400400000004040000000000000000000000000004104100000000000000000000000420000600000000480000000000010000080800800100800000100080000020000000000001100000000000000008010000000000000000040020000000000100000000000060100080004000802000000000000000040008000000010000000002000001000000000000000002020000008400300000000000000000200002000010001000000040008000040000000000000000000400000100200000000000500000000000080034000000000000080048004c0081100000008000008000000000000040081004000000000000000001920000008000000040000000000080004400000000000040000001001200000000000880000000000000080000000008008000000024000000810000040000002000010000000400a20010024001040000000010000080000002000004000000000000080000208000400000000000801000000000100000000200020000000001800114000400000200410000000000082202000000000000200200000000000000000000100000000010000400000000004080000100000000001000400000000000080800040000800000000001000020000000000040001000000090000000000000002000600000000000021020084000010002000800000000000082000204010380000000000000c020000020009800010000000000801040400010000008001002000580000200000000204000000000000000000000000000000004c00000081000110000000001000400080201000000000002000080000000000000020000000100016000000000040000001000000a0010000000c0000100000004001000880000090000110201400000000040004000020000010400000080000000a00030200000000a0000000000000680000200000050000000400040000080000000000001000000000004000002000200000000000004000040000000000000040000000000000004000000000000000040100000020010000800010000000000400020008000000008000000000004002000000000000000800000000000000020400010004002000000000010000000000022000200002000200000000000100000000200000000400000000080000400000000000006000000000010000000000080008000000000040000000000000000800004000000010000000002001000000000000001000000000100000000000618000800000000080100000000000000000040000000800080800000040000000020000000000002000001000002200000000000240000000002000100010001000020000040000000008008000000010000000000000000000000000400000000000400200820040000004000000000000000810010180000000000000400000000400000000000002000008004000800000080000000000040080000000000000000000000000000080010000000000000000022000040004000000000140000000000020000008000100000000220000000000004000000010020000000000008000000090000000000100000000000802000000000000001040000200000000000000002000000000060010001000000000000004010000000000800002008000000020000000001000000000000000010000000000000000080000000400400000040000000000090000000000002012000800040000800020000100000000000000400000000000000000000000220004000000000000000000100020000080000020000000000000001000002000090000800008000000800001000000000000000001010100210000084100000000000000000000000000000200040000008000000008000420000000020040000000004000040080020100800000000000040008004000101000000000000000000000200000000000100000000c0000000000040400000000000002000000000000000210050000000000000000004000080002010000010000000000082000000000200400000000000020002000000a00002004000000008000840200000200000040020000000001000400000810004000000000000800100000009013000000000020040004000000000001000000400000000400000000000000000000000000000000000008080000000050040000000000080000000000800000001020080000000040040000000080100000000200020108000001000204000001008000000200000000000082000001000000000000000000000000000000080000000000000000020001000800004000000002000000010000500000000114000420001020000000000000000000000000000008800000100000022000000000004000010000000000000800000000000004040002000440020000000200000000000001003000000000000200020000000080000008008000000e000210000400020001400000200040000000020000008000800000000000000000000200010208000000000000800000000004102000020000004000000020200800004000000000200010000200004002000020000020000040000000100080040000000018000000000002000000000000008000000000009000000080000000400000000005000004000000000000000008000004100000100080010000000800002001000000000000000080400000000000000000001000000000000000000001010008201000000000080000040000000000000000200000000000400000000000000000000000020000000000004000008000000000000000800000000000000000002000000000240000018002000002100000000000000000040400000000009000010000800810808080010480000000010040200000200400040000000800100000000100000002000800000420000000000000080000000000001480030008204000200000000000040100000000020001000020000000000200000202400000000000000000004000200004082080000008000004000000000800100800000000000022000100002002008004400008001100080001000000400000000000000000000800280000020008000408080002000201000200000024000040000000000040002002000000101000000000020008800040806000000000000040000000100200000008000000000000000802000000000000000000040000000100100000002000000400800040400080000030005000000000000200000800020000000200004010000000000800000000080200000900000000000000000800020000000400000800410000000000801000080004000200000000c000008000000010010000080002000000000200000800000040120000000000000000000000000000004000000000000010000000012000000000000200000200000000000400011000000004000200080008200000000001100000000000000401020040000080080100000000000000020000040084000080001400000014000000002000400000000000400000000000200000040000000000008010000200000020000080000000010000000000041201000000000000800008000000000000000000000000208000000080004008000800020020000000000000000000000000800004000000000000810000000041012000000080000000024080000000000110420000020000010000004000100000000000448000001000000000000000000000000004002040020000882020000000000000000000204000000100004000000040000000000040010200000000100000000000020000000000000001000088000000000000004000000000000000008000000000000000000000000200000000001000000044010000010020000020800000040000000000c08001200000000010000000000800002000000800001010000000000000008000000000000000000000000000040000000000000010000000000100000020000000000000000000080400000000000800000000000000002010400000000000010000002000000400000000008000004000000100000000000000080608000000010200020000000000004204020000200002011000000002200880000000000800004040404100800000000005000008002000000400020000204008004801000200040800200000000000000000000c06000000000800200008400010000000081000100000000284800000000000200000800000000000000400000800400000000900040000000000140500000000000020000000800000000100000000000008004000000080000000000001304000000000040200080000000000000200001000000068020400000000400000020008008000000000010001000000000000000010000000000000048001000000008000020000000000000000000000000000000000000000000000000000000102040040000000010000000100004010000000001000000000000008000000000000200400012002000000000210000000000000000000004000000000000014440000001202000000400804000000000010800000020040002000000040000010000800040001000000000000044000000042020008000200000000080020000000000000000004000002004080000000008000020000001000020000000000200000040002005002000040000000008000004000209000000040008000000c00008000040000002000004000000000000000000000048020000400400000000020001000004000004200000000000040000000000280000080004000000002002011000000000000401000000000000100000000002000002000000000100000000000000000000000000000000000000400000000000000000002000000000000000000000000000000000000100000200000000080020000000000000000010000405000800000020000001000000001000000000020000000004000001004400000000800000001000000000000100080000008000000000000000000000480000000000000080002000000000000000000008000000000100000000000000000000200000000100200200000000000008000000000400000000000000000000000400000000008002000000808010000000000000048000000040000000000010000000100010000000000000000000400000200000080100100000000000000080804000040000380001000048040000800000000000000000000000000000080012000041000000000000100880000000860000000000000000000004020000000000000280020000000000000000000000000000000400000000020040000000000400000000000080000000000000000002080000000000020100000400000080808000000010000022400000000000000120200800000000000000000000000001000000028200000020000010810000200000110040000000000008000000000000000002010e00000100001040080200000028000000002000080000000000001000000000000000000000080000000040002000000600000200000020000000000002000000080000000000000000000000000000100000200000000400000000000080400000000000000200000000000000000000000000000000000000000000208004002000080240000000000000000414000000000082004810000810000000000000000000850000000000000000000000000040000200880000000000100800000800040000800000000000000008000000000000000000000000000000000000000000000001000000040000000000000000000000904000000082001004000000000800080000004002008000000000400011000020000000000000004000400000000010000000000002200000008100000000410020000000000004000000000040010000001100000000001000400100000408080010000001010000000020000002000000080000000000000000000000000000000000000000010000000000000040100000000028010000000000000001002000000000040008000200002001000000000000000000000000000004000100000000006008100000000800000401200002000000800000010000000000008000000000000000000000001000000800000400000400000001004000000081200000000000000100000000000010000000000800000020000000000000110000000400000000000000000000010000000002000000000000002000004000000000000100002000000008000022000000000000000000000000020000000000100001804000400000004000000000040800000005000000000000000000040000000200000000000080a000000000001020400000400000002000000000000000000008000010020000000000000100100000000000000000000800000200000000000000000000002000000000000003000002020100000000000000000000000000200000000000040000000000204000008000010000000000000200000000010000004000000000001020000008000000000040100000000600000020000000000020000000004000000000082004020000000400000080002000020010000000020000000400000000000020000000000000000000000800014200000002000000c2040002000000600000000000400000088000800200000000000000a000420000101000080000000000001000000000000000000200000040000001000000000002010821000000a0000000000000200804400000040000004001000040000000000000000800000001000000400008000000001800000000018200080000000020001000a000008000081000000000000080000040000004004000002008000200000000000000000000000000004000200001000000020000000000000000008040000000040020001200000000004200100000000000000000100000000800000240000100000000000002008000004000008000000000041000000000100000000000000c001000000000c00000010020000010000000000800000010000802000000000000002000000000040000000000000100040100000800000000020404000000000008020000200000000404008000000800000000000000200000000008040800081000000102000000440000000000010000020000000001000200000000008200c000000000000000000000000008000000000200001000000000000004010000000200804001008800000000000000000000000000000810000000000000000101000088000800001000001002000100000000000000000000000000002010000000000000000000000000080001000040000200000000000041000000040000010400000000000000100000010008080080040000000000000010000000000000000000080044020000000000400000000a002000200000000000000000000000000000400000000004000000008000000000000000000004000000041000000400000000000000100000001000000200002080000200000000408001000000000002000000000000000000000000401000101000000100000401000000020480200000008002000000080000000000800000000100002000000040880400000200010000000000000000000000000004800480000400000080000000000008000000000000028000800000004040000000000000000000000000800000000000040000000400080000000001400000400000200000000000000000000002000000000000000000000000000000000000000000100008000000068000004000000000008000000000000002000000000000001000000048000008800000800000100000000000000008000000000000800000000000102002000000000400000000000000000080000000000000001208020080000800000000200000000010061000000000008000400000000100010000000010400004000000800000000008000000000000000000000000000000000000020010000000044000000000000542000000000000100000000020000000000000000000000200000000000000004000000008000000000000000000000000000000800000000000000001000000000000014000000000010008000000000400080000000810000804000000000002800000000000400000000000010080000000010000008000c00200000000000040000000000000200000020000008000002000000010000000000000000184000100000000000100002000000400020000000000000000100020000000000000000000000000000800000000040000000004000000000000040000081000000000000000000004000000000010000040020000000000000000400020000001000000000000000000000000000040002000000220000000040000000000000000004000020040000000000000400000000108000000000000000008800020000002000000800080020010000000000000080000002000040100000000004000000000000000000000048000010000080000001000040008010000000000000000000000000c10100080000000000000000080200000000000000000000000000100880040000200010000000000000000000000004100000010000000000800000000204000200000400000000000001000402000000000040000000000000240000000000000000000000000000000000080000000000000000010000000000000000000000000000000080000400000000400410000000008000000002000c080000000020000000000000a00200800000881000004000002002010000000000000000000000020608008000000001600002000008200000008000000000001000000000840000001000080010110000010010102200100000010000000000000000020000000002000000000402000000000000000008010000010001000000000040000000000000000008000000002000040800000000000000000120000000000000001000000000000801000000000000104020000000000801000000010000000010000000000800000000000080000000000000000000000022610000800001000000000008000040800000000080000000010100001000000000000104000008000000880000000000001000000000004000000000008000000000024000000000000010004010000002000002000100800018200010000000000100400004000200000004400000000008000000000402080020000000000048000002001000002200200830000080800000000200110000008000020040020000000088020000020010000000004000001000000401000000000000000010000000000000000002000100000040800004000004002002000000100400010000400000020000040000800000000000020000000000080000000000000000000000001002100400080004020001000000000000200010200000000000400000080000000000000800000000020000000000000010000004000200000000400000a0008000400410000040100000000040040000000000000000000000000000000220000000000008800000100008500080100000104000000010002840000100000000000000000000000000020000000000000000010000000000000080001000000200000000000810000001000000450000000010008000000000140000000000100200000000000000000000000000008040000001004020000080000214000000800000000100000000000000080000000100001000000000000804000000000400000200000000000040000200000000000020000880006000000000000000000000000000000000100020800001a00400000000000080000010000800000000201000000000200000000008010002008000002000000000100000000000000000020104000000005000400000000080080000000000000080000000000000041400000000800000010200002800000000500602100000000000000000000000110000000000000000000000000000000000000200002000000000000000000000000008000000000000004000000040004011002000000004805001000000000810100010000400000002200000080000000a004002000001000000000000000004000000000000010000000000005400000000000804000080800002c0000000000000000000800000000000000000101000020000040000000000000900000000000020000000000000010000800000000000002006000000000400000040000000000001100000000000000000400000000040000000008000000000004090000000000000000000800201000000001040800080000000101000000000100100004000000000000000000000000000800100280000000000000000000000000000800000000000004000000000040000000000000000000008000c000000000000100000000000020000000000000008000000000000000000000000010002000000000000000000000000000000000000020000202002400000000000000000100000000000408004000000000800000001000200000000004000820000000811900080080000000000000400400000000010000820000010010000000020000000000000600001004000001000000000020010000000000000000000000a000008000000000001000400008000002001000000040000400220000010800000010080000000000400200000000000010000800000000000000000000000040000000000080100002000004020400000000000481002000000000000400000000000000200200040000008400000004010004000008114000000000004000000000000000000000020400000000408100000000080000000000000000000800400000000040000000000000000000000080000040080008040000000000020002008000000000000000000014200000000100000020004000000000000100000004000000000000000000040000000400000003008000009001008020000000001000400010000000000040000000000000000000004000000004000002000000000400000000000000000000000000000000000100000008001004000040800014010000002000800000080000220000220000000000040000000000400400000000000000000000000000000000080000000000000000000000200040000000000a0010000000010000000020000020800001000004c0020000484000004000000110000000000000000100000000000000400800000a000000000000888000050000003000800000000000000000004000004000000010000010000002000002000000000000000100080000010008000000000000000002000000000400000000002200002000100100000000800000400000100000000000000000000000004100400000000002000001000200000200000000800000000008100000008800000000000000000000001000000000000000000002200040080000000000040000000000800000000000000000000001000000000000000000000000000800000000000200000000110000000004000000140000000200000000000000000000004000001000000000000000000000010000001000001102000010401000002080000000000000000010000000080000200000000100401000000000000000000000000100008008000000000080000000000000400040000000000020800000000000000000100020000000000080024000000000000000000000000000100200000000000000000000000000000000000200450000000000080001100010000100020000000000000140003000000000002400000000000000000200080000400000000000020001000000000080404008100010000800002100000000080010000000208000000002000000004000200000100000020000800000000000000000000c00000001000000004000000000000000000000000004000000000000000000002000000000000000000000000050000000008800000000008000000000004000000005000000000004000000000000000100081000000000000000200000000010000000000400040001102000200000200000000000080302000000000020400000000000090000000600121000000000000000000010002000000000040000100000000000000004020000000000404000000800000000000000800000000000000000000000000400000102000000000000000000000000000011000000000000000000408000080000000000000200000010000040000000008400020000000000000000000011000100000000000080000000010000000030000200000300200000000000000000000000000008004004000000000002200000001100040000001000400000000000080000000000000110000000000000000000000000000000000000000000008400000000000004040000020100010000000010008000004080000400200000000200000000000240000802001080000000004080044002002000000100000108004020000000001000800000004004082002000000a004002080000040000100000000100020000040026000000000000000000000000008000000200000000000000802040000000000000020102000004000100000000000020000009000400000004000801000000080000300000000200000000204040004400000080000010010000000002000040000002000008002180100000000040400010000000080200800010020004002010004000010000000010000000400242600010000000000000000000008000000000022020000000040004029000000000080080040000000010000000001000000040000021000000000080084004000000010000400000000000000200000000000000000001000000000000000000000000000000042202002000000000000204000000000000000080000000000400400401000000000000018800020002000000000000000000000000000200208000001000800800000002100100000000800000200000000000000080000000800001000010002004000000000400a00000000040000000000000000000800000800040000400000001000400000000000001040c0001000020008000000004040080008000000040040060000000000004000000000000000000000040000000000000000000010000000000002100000000000008000000000020800000000000000000000020000010000000001000008000400a000000000000000000000000084120000000000000400000000020080000000000080000000000000000010000000000000000000000018000000040000000200000200000000020020000000000010000000800102a0000001010000080000400000000000004000000000100200000001002000000000001900000200400000000000800000000000100000010001000000008000004000401000800800000040000000000000000000000100000800200000000020000000000100000000000000000000100000000000000000000000000008000000200010000081002080000000000000040080000000100100080000000000000000000000180000000000000000000000000000000000000040000040000000000004000000000100c00000000400000040000000000000000000000000000000200400200100000040004000000000000000000010040000800000040000000000000000080000080040020004000000000000000000200020000000000000080000000000010000000000001000000400000800000204000000000000000000000000001000000000000000008000004600240010000010000000000002000000000004000000000000000000001000000000000040000000000000000800000000000000800000000000409000000000020000000000000000010002000000002000000000000000000000000000000008802000000000102000000000000000000000010024000101008000000013000008000000004000000010020800000000000000000802020004000002000090000100400000000010000004000000000000000040020080800000000000000000800000100000000000000002001000000001400000000000000000040300010000004024000020000000101000000000000080000000100000000020800000000042008008000000000000000000000020000000000000000500000000000001800000201004200000000080020000100003000010000000000020400000000002004000004000000000000000000004000004000000000000010080010000001002040000000000808020000000001000000000000000000000000080008000000000000410000000210001000000000020200008800000000000000000200000010000040000010000000000010800002000500000000020000000000000000000100000000000000000000000000000000002400000400020000000000200000000000008000000000000040040080000002000000000000000000800002000100000000400000002000040000000000000108020000048028000000040000800001080002000000080040000000004020000400200010200000000080000002000201000000080000000000000000000000000000000000000800000000000000000000000204800010000000000000004040000200800000000040001000000000000000001000040100004004000000000000000000000000000000000000000000000000804002000000000000000000000000000000000000000000002080000400000080000021000000000000200400000020000190000000000000080000000000000000000000000000000000001000408400000000400020100000004204000000020000000000000400000020002000000000000000000000000000080000080000000000000000000002000004000000000020000000000000002400400800000000040000000008088000000000000002000400000100000200000000000000001008002001800000100000000000200000080000000880200200009181808040020010002000000000000400048000000020000001800000001000000010010000000000040000000000208000000000000000002000000000000000080040000000080000000000000000800000000000000000000200000002100000000000000040000000000000000004000000000040000000000040204008000000002040000000001600000000000000000000040000000000000002000000002800802000000000000000000000000000001000000000000002000000000200000000000000000000020000000000000000000000000000010000000008080000000000000000400000000000000000004000800000002000040088020420001000080020000000000800001000840000000000800000000000004041000000000110000040420080000002101000008000001210200000000000000020004001001004020000000140000000000048000000000000000000000002000080000230008020000001041004000000008000010000000000000000000000410000000008000048000000000888000000000008000000000000000000000000000000010000000000000800000000200a00000000002000000008040000000000800000100000000000000000000000000004000000080000000000050010000000000209000000040000000000000900000000000001000200000000200000020000000000000000480000000000002000010000000000100000000000000000200000000000000000000120000000000803000000000000000000000200002000000800010000080004400000000090100000000004020200800000000000000000100000000200000000000000800000001000100000000a1000000024100000008000000000000000000000422080000040110010000000000000002400002000000004000000000000000002000001000000000008000000000100000000000040000000000000001000000000000004000040000000800100000400000208020084000000000000010400000000000000000100000000004000010000000000020000000000000140020008000088000000000002000000000000008000000000001000100010000000001000000080000004000008000a0000000000000000002000800000000000802800000000000400000000120000000000800000000000000000000000000000004000004000040000000000100000000000000000000000000000000000000002000000000000008100000000001000000180200004000010200000040000000000000000020800000000000000800000049000102c0010040000000000000000000002000000000000800000002000100000000018800003000001000000110001040000000000000000044000000000000000400000200000000000000200002000080020000000000400000000000000000000010040020000010000000000200020000000000000000000000000000000000001000008400014020000020000000000004001000800000000000100000000000000002000000028000008000000000001000000000000000000000400000020000080010008004000000000000000000000000000000000000000000000000000000000000000000110400040000000000000000000000202000020000000000100000001000000000800000040000100028000000000004000000000000000000100000008000020000000000200000000040000020000000100040000084002004100010202000010080040000002000008820001000000000000000004000020002000000001000000208000000000000000000400400000800000000000080010000001040020010000000004000000000000022000030080000000000000400000000000800000080020000000000000800008000000000000020000000008204400000000000001000000800000200012000000000800000000000000000400000200100000000000400000100000000100000200020000000400040001000000400000401200000000004200800104000000101000008000000420000000020000000000000000200000000000000000000000000000000000010010000000000420001000001000000000000200000040000000000000000080204080800000204000000000000000000000000002000018000800440000000000080100000000000020004041000000000000040000c20000000000001010208000000200000000000008000000800041002000000400000040000800000000000040000000001000200000800000000000000000000000008002000000000000000000800100004000002000400000001400480000000100000040100004000000000400050080080080000000800200000010002000800000000400100010200000000000040000000000000100002000000000000000000000008000000004000020000000000004000000000000000000001000000000040004000408000000000000000000200800000000008080000000000000000000000000000000200000000000001000000002000208000000020040400000000000000000000001000000000001000000000000000000002000000000800001200040000000200000000801900200000002002000200080408000000000000000000000000000000020002140004000001000000000000000000400000000000000020080000000000000010800000080004000000000000000800400000000000001000000000a40000000000000000000000280840080000000000012000000000000000020000000000004000000041200805000008100000021000028000000000000000000800080000000000000000000000000000000000000000000080002000000080000000000001000002000400000000000000000000000000000000002040000004000040300008000100000001001000000000000000000000000040000000200000400000000000000000000900000000000000000000000000000000010000008010000820000000020000000000100080000020000000000000000000010000010000000040000050000000000009000000000100000000000000008000000000000000008000800000000021000140000004002000000000000000000000000000000040002002000000200000000000000000000000004110008000c000000000000000081000000200000000000060000000008000000000000004004000901000a14000000001000800000000000000208000000000020002000030010800000080400002080000000000001400000000000000000000200001000008400000000000200000000000000000000000008000402400008000000200000000000000800004000000101000000000000080000000000000200000000000000000000000000000800000000000002000000000000400000000000100040408000000000000000001000200000000000000000000400090008001000000810000000040220000000004000000000000000000000100000000000000000000000000000000200000000020000000000020000040004000000000000080000000000004000010010000000000200000200000000000080000000000080001002000800000000000000004000000000000002200000000000000000001000001000000004000250000000800040000000004000000000000000000000000100000000000000000000000100400800000000000000000000000000820000100000200028004000200400000000200020008000000400000000400090000000018020028000000040000200000088000040000000000010001010100000000000000002000000020000050000000000000100000000800020000100002000000000000400000800800100220000000030000000000100104400000000000000040000008000008010800000000000800080000000000000000000000000000000000000000000000000008000040000400000000102400000100020000020000084000000000001020000000000000000000000000004000022080000008020008000000000080000000000000000800000002040000000000028002010000001000000000000000000000000280000020000000000000000000100000000008000089000042000000000210000000040000000022200000800000800000000000000002000000000000000000000080100020000000000000000002000000001000008100040004040000000000800005000000080000000000000040040020010010000008000100400000100000080000000000000000000002000000000000000100100000000000000000000020000000000000000010000000000080084000000004000000000000010000008000000000002000a000000000000000000000000000000000000000000000401000000000800000300000002008000000000000000000000002000000810400004100082800000400000c000000000000000080000000000000000100000000000000000000000000000000080000000080800000000000080000000000000200000001000040000000200000200000080000000008008000008020000000010000000000000020040010000001200000000800084000140000000000010008000004000000000000000828000000000002000000000000400000400000300000000000080000000000000000000400000000081000020000000000020000000040000002000000400001000000000040000010020000100a10040000020100008000400000080004000000000000000200000000000004000400000000000000000008802000000000000001000802000000000000000000000020000000000000000000000200000001002000000000900010200008002000000000000010001000000000000080900000000000000040000000000000100000000000000100800010000080080000000000200000000800040000000000000000000000001000000000000400000000000000800000400000000001000800080000100080040000000002000000040000400000600800010002001010080000000000000001000800000080000000000100000000000000608000000010080020000000000804000004000000000000000000200000000000000000000004000000000020000000020010000000000000000000080000000004000800800000000000010200000000010000000000000008000800200000000000000000000002400000040000040010000000001000000100400040000000000000010000000000002080000000000000000040000000000000000012400000000000000000400200008000000000400000000404000000080000000000020800000002000000000000002000200002011200000000000100000020080000000000000000000000020000000008000020000000020000000000004000000100000000000000000000000000010000000000000040000004000008000404000000000000000000000270020000000000000000000000000020000080000000000008000000000000000000410000000400000000000000000000804000004000000000000010000000000002400000001000000008000020000080001000000000000000020080800000000000002014000040000000008400040000000000000000000000008800800020002200008000000208000000020041000200000000001000000000000000000000000000004004000000000008000000000000400000000000000020000000040000104080008000000000000000000000200400000000420010000202100000800000000000000000010000000000000000022000402000000010080000000800000000000001000000000000100000000200000000004002800000402240100080000000000000000000002000000000000000000000002000000000000000000100800000000000000000001080000000000000000000000000000000040410010000000201000000200000200030000000000000000090000001000000200000100000040000200c0000000000028000000001000000000000018000200000002000010000004008000000100041100000000000000008004000002000000000000012000000001000088000000000001002080400000000010000000000002000000004000000000000400400100000200100000000000920000100204100000000080000000000000004000101000020000000000000000800000140000040000000000000100000000460020000000100108020000040000080000000000008100004000000100400000000000000000800000000000000000000000000400080000000000000000000002004001000000000000040000800100800000000800800000000000000000040020000000100002022000200000000000000800000000002000000000000000001082000000000000200000800000040000000000800040002000004000000000044000000009000000000000008000004000000080000280200000000000000000010000400000000000000000000000000008000000040101000000020002011800000000000000008000000000000000200000000000000010010002002000000000000090001000000001000100000000000000400080000000084100000000000020000000000800000000000000000040000000004000000010000001800000000001001000000001000010241000000000400000100000200100400000000000000000000000800000040000040008000000000000000000000000000000000000000800002000000002000008000000000000040000004000000000000802000000402000000000004010000000000000000000000000000000080008000200000000100000a000000002081004000000000020020000000000000000000000000000000000000000000000000000000000000000000220000000000020000001000800800000800000000000000400004000000010000000000008200000200000000002000002008000e00000008000000080000000000200800020000000000000000000020000020000000020000000001100000200000000000000000000000000041000100000000800000000000000000000010401000008000000800000000010000000008000000000012000200800000200000004000000008004000000000000000000000401000100200000004000400000000800280000000000040000080000000000000004002000010100000000000000000000002000000080000000180010000000000000000001000000008000000000000002002000000000400000000008060000000000000000000000008000000100000000200000000000000000008000000000001000000000000000000000020000020000000000000000008000003000000000004000000000000060040000000000040000000000080000080000000000000000008000000000000060000800800000200000000040400000000060000004000020400000010020080002002000000000800000104040200000000000002000000002000000040000000001000008008000000000008000000001000000400020004000000400000c4100400000000000001000000008000200000000000000000800800008000001000000000080000082004400000000020010100000400012000800001020000400000210800000000024081000000080000000080000200000000000040200800000090000800000008000084000000100000005000400000000000000000028000040040000020180000000004000420000000000000000400000000000000000000000000010208010000400000000000200008000000000002008000000000008000480000000000000000000000000c0000000010040000040004000200004000000002400010000000000002000008000001000000000000020000020000010080000000000000100000040001000000000000000000800000000000000000060020000000200090000000202000004400000002020000008004000000041400000100c000000080004000000000000800000000008020000010000000080000000000010000000000000000000000800000000000080000000001000008000000000000400000000000000000000000400020000001000000000000002000000000000010000000000000000010360000000800000000042002200010000000400000000000000000020000000000000000800000004000000000000080800000000000000000000100100000000000010000000000100000800200000000000400000000004080008000000000200000000080040000040000600000000880040000008000000000000000001000000800000000010000100000400000000041001000000000000200420000000040002000000000000000000000440000000000000000000000002400000080000000000002000000000000004002000000000000040000000000000002010000000000000210140000020000000000000000400800000000000000000000000000000000000000000000000000000000100000000000000000008000000000000400000000002000000000020000000000200800088a000000000000000100002000000040008000000000000000040000000000000000000000000000000001020000000000000080200000020010000000000000000000000000000000000800008000020000000002008000000000000000000000000000000000080000000001000200000000000002000000000410000000010000000000008000000000008000000000010008000000000000008a080100000000000200000000000040000080000000140000000000000000a000000000000000000000010000000004000408000000000000000000000000000000000000000000000000000000140000000000000000001000000000000000000200000024008010000100000000000000000000000000000000800000000000000004000000002220010000000000002001040000000200800000000000000000000000004000000020000000820000000000000000000000000080000c4000000000000000008000000000000400a000000000000420000020020000004000000000000000000004100000000000000000000000000000000c0000000000000000000800000000000000000000000020000010200000000000000000000100020000000008000004000002802000000400001000000000000000000000000000104100100000000000000000000000040000400000040000000000000000000082000000000000201000000000240000800004400000000000000000000440000100000000000020000000008080000000800020000000000000002100000000010000200000000000010080000000000000000000000000000000000000000020000000000000000000000000000400000000000001000000a0000020000000000000000000000000000000041708008000000044000000000004000000000400000022000000040000000000000000000000080000020080000020000040000000000000000000000000000000000000020000000002000000000200000000040000000000800000000000000000200002020040000000000000000400080000000000000000000000000000000000020000000010000082000001000010000000000000000000040000100000040000000000000400400002000480000104000000002000001800000000100000010000000000028000800000000000000000000000020000120000000000000002020000008400000000000001280000000010a00100008000840000002200008000000810000001000000000400000000000001000040000002000000000800000000000000000000000000000000000000020000000000000080000000000010000a00000000000080000000000002000022000000002000000000000000000000001000000100000000000000000002000000000000002000040000008000200020000001000004000000000000010000002000000000000040018000000000000800000000000800000000000800400000001000000000000008000000000000010000804000102000000000208200800000000480402004000000000c00000100080000000000000000000200001000400000000040400040400008000200003800000000000200000100002000000000000000000100000000000001400000000800004004000000000800080000000000410000200081008100000800000010040100400000000080000000000002100000000000080000400400100200080000000048000600000000000000100000000008020000000000008010400880001000000000000000000041000001400000000020000000000400000000000800000008100040000800000000000202000801001200400000008008000000000000000000000000000000000000001000002000000000000000000000000000000000200000000000000000001000000000000000080000000000000000000000800000000200400400000400000000000000000000200000400000040000004000100000000000000400000200000080020000001000000000008000200000000000000000000008000000008000040000000000000000000000000000000008010000000001000000000000000000000400000000000000000000210300000080000000000208018020000000000040000010000000000000010000000000002000000000004000000002000008000000002080000000000000004001000000000000804003000000000800000001000000000000004000000000000800000020000040000002000000000000000100400000000000000004010000000000000020000800000000000000000000000008000000002000000000000008000000000001000000000000100008000000000000000000001000000000000000000000000800000000000000044000000220000000000000000000012000008000000000000001200000010000000000020000000000000000000000000010000000000a120000000000000000000000000000000000200000000000000000400000000008010000800200000000000000000000000000080000000000000008000040000001004400000018000008c00000000040000020002008100000020000024000000480002000000012004080000000400080400000000000000000000000000000000100000000000000020000000000004000800000800000000000000800000002804010000000020000004000000000000000000020000000000800000000000000002000000000102401000000000000200080000000400000000000001001004000000200000000080000200200040000840000000200200000200008000000000000001000000000000000000200000000000100000000000000400100000000080400000200200004000000022600020000000000000000000040000000000000100000000000000000000004000000001000000001000000000200100008000000000000004002000108000200000000000080000800010000000001000000000000010000800200
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1286078463 4 lowWeights highWeights (1285554176+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1286078463 5 lowWeights highWeights (1285554176+i))

section Proof


private def parentMask : ℕ := 0x200000001410000000000001100002000400a000000000000000400008000800000200000000000090000001080000040000001020000000000020800000000000100000300000000400000000000000000000002000000120820000044008004100000200000000c0000000000008000000002080803000000000000004000110200400800004001000000002000008000400020000000001040000008008a0000000002000000000050400000000008000000004002000002000000008000000020001000000000000000010000400000000000080000000000000000001000000000090400000002004001000000008000000000020080000000000000000000000008200000000800000000020000000014000000008000000000a04000200100000000000000400000002002080000000000000040000000000400002200000000900400000000000000008000002800010000000000000080000000000023200000000002000800800000000100000000000000000004100000000000000000002800000008000020800000000000000000002000104000000008000000002001200000020000000000000006000000020000000000000000000000000000020001000000801002000000000400000000000000100008000c0000200000000040040020000000000100000000000021000000002000000004800004000000000000108000000000000000000080010000000800008010002000001000080008001001000101000100000000001080002000000000000000100040000000000400000000008010000000000000000000060114400000000000000000002000000000008000800080002420000000841004400000000000040800000000000000000400100004000000000044000000000000000008002000004002000400240000080000000800000000000100000000000000008000008000080240001000000000000000000000000010000000000002a000040800400000000100000000000020000000000008000400000010000000000000400000000000020024000000800000000000210000000000000800000000000101000000002000002001000000000000000000000002000000000000000000000000000000020000000000000840000000004000200004000001000000040011000010000002000000004002000000002000200000002200200000001000080000000000000000020020040000000100000200000000c0000000000008000000000440004000000000002000000000000000000400000000000008000018611004000000040800000200000100000200080040020000184000000000000410000000000002000100000000000080000800080040400000000000100000000000028000000000400000008000400400000001801000000000000200000800080000000000080000000001000a0000402010004000020000000000000000000810400800001000008010010000004002000000000000028002020000000040000000000010000000000006000000000004008001001800009000080404000000000004800000000000000000080001000000002000000000000400000000040000008000000000040000000000100000600200000000000000002008020000000000000000000000000020020408080000000e0000000040001004002004000000000000000000000000000000000000000000000000010400200000400080000000001004000000000000000000000000010000000010000000080000000000000000008008040000000000000002000800018000000000000020000400000004000000000020000000880000000008000000000000120000802000004000000000104000008000001000000200000000810040180000000800000008000080000100000008200000002000050000001000000000000000000000000100200804000010000025084008008000244000020000000808104000000408040000000800000200008000000000040000000000000080000000000000000000402000000080001000000000004300000000040000080000004510000000000020000010005804000000100400000000000400000000200000000001000800000020020100000000000010000000000000008000000000000000000000000000000000000000000000918000001000000040000000000000000000080a0000000000000000200000020000000000040000011004000200000000000000000040000020000000001000210000000001000500000000000000000000802000000001020000000000000000000000000000000000000400000000000000000000000000000001000000000000004010000004200000400800000800100002100140000000000000000000000010000000000000000000400020000000000800080100000c000000000000000000080000080002000000000000008000000000405001008000004011000000800002000000000000000008000900005000000002000000000000440210080001200002008000000000100000800000101080002000210200020401408000800000000200000080000004000000000200000000010000000204000000000000800000000000100400000000000000020000000200000000200000000000482000008000020000040000000010000040040000040000000000000000004010000000000000000000000000000020000800000000080000000002010000400000108000008001009804800400200000058000000000200800280000000400000000000000000000002000400000810000100000200000800000000080002000000000000001000000000000004100090004000c000000000000000000000000000000010000000000000000000000800000000000000800008040002000040000000000202000000000000000000000005000000000000a00000104000000080004000001000000000000084000820000020000002000211800000400000000400000100000000000000000000000000000000008000000000000060000000000004000000000000000000000000000000000020043000100800000041000000008000008000000000000020000008000300020008000000000000800000000000000001010000080000000000000000004000000000000010400400028002000010000000200000040000000002000000000000000020000000100000040001000000000800000000000200040800000000000000000000000020000000000000080000008000010000000080000000000000000000000200001010080020000000000002401000200000100000040000000000008008000010000080000480240000000000000000000000000000000000000080000000000000020020000000000040080000004000010040000010000000001000000000000000000000040000000008000000508020000000000000008000000000040024000000000000084100000000000010000010040002041000000008000000000020000000000002000000000800440000000040000001000000000000010000080480020040000000001008000000000000000400000020000001000020000000000020180000000200000000400000000001004000202000000000020000000080200000008004000000000000040000200000000045002010000000000000000005000400000080000010000000000000024000008000000020000020000000000004000000000000002000008000000000010000000000000000001200000000000000000001000000000000084022002000000010000000400800800000200000000000000000400002000004000000000800001000000000010000004000000000800200000000000040850000000000102001000000002001000000006000000000000000020000000000100011010000000182004800004000000800000200000000000000000000400000000000000000c00840000000001000000000000212028000000000000000000800200000000001000000000000400000000400080000000080000000008000800000022080000000000200008010000100c000000000001800000000060040040000000000000200040800000001000800000000010000000000000000000000000100200080100000000001004000040000000400000000000000201000004000000000001000000000000000000220000000040000000800040000000200000000010000000000000000000000000022040040000020080000100020010000000400100000000080000000000000000000020002000000080000000800480000001000400000000000000000000000000000002004002000000400000010020000000000000000000000010080000000000000000000000020001000800000000000000000000000000010000040000000000000000001000000000000081000000000008000000020000000000000000000800000000000008004020000040100000000000000002000008000000000000000000000000000000088040100003400800000000000020000000008000004010010000000040200008000220000000000000a00000100002120000000008000000000000020000000000804000000000000000001020000002000004000000000000800400801000000040000000008001004102000000000040001000000100000010000000000000000000080008040008800000000000004000000100000000000000000002000000000000004001000000000010008004000002080040000000000000800040800080000000000000000402000100000000000000000010000000000008000000040800000000000800000200000000000000000000000000000000000000400000010080000002000000400000000000401004008000800020000010080000000000400800000000000080002200101008000000000000408010000000000420080010002004000000008000800002000000800000000000000000000000008000000080108000500000000000000000000008000000000000000201200000100080000210000000200000808000040040100000060000000000000000000000804000000000802000000100010000000020000000800000188000000000090000080000000000000000000800000000000400048000010001080800000000200000200000000000000080000000000000200000000400040000000001010004004000000000000000800000000100000012000020000000000000081000000000000004000000000008080200000000000020000000000000000000000000000000000204002000400200000000000000400000000010000210000000000000004000480001000000000080000000000002000001000000000000000000000280000000000000000000900000000000000000002000000000000000000400a200000000800000201000000000008000440000000012001000001000000000040000022040000000000000000004100000400000800000000040002060400000000400080000a0001001004000010000003000000000000080000001000042000000140000404000400100000004000020000002000000000000000000000800020000000000000000000000000000000020000000000040000c01000000000000500080004010400000000000000000102000000200080000000000000000008800000000000000000000000800020000000100080200000000080020000060000800012000000000000002000000400000000000000100088000000010208000000000000008018000000000000022000000000000040000000000000000000200004000000040008000000000000000000820000000000040080020000000010000000000010000000000800000210001000000024008000000001080003000c00090000000100000000880000000000000000000040000000001002020000000004000000000008808800000000080002002000180000001000000000000008030410000020100000000002000000000000010000081000000000400800000000000000400000000000000020002000000000000101020808000000000000000280000020000000800000200100100000000000000040000020000000000400030444102000000001000000001001000000000010010080004042000008000000000000000004000000220008801000000008000002000000000000808000000002001000000000000000000000004000044000000010000200000102080000000000000000000000000800000000000100000004000000000101000000000000000000200000600000000000001000000000200200000000020000000001008000000000000000000000004080000100000000200000401000000400080200000000100004001040000000000004000840800000000140000000000000000024000090080000040000002000000000000000020004001100000080000001008010000000000000800002040000004000000000200000000000400004000000000000010000001000002000000000000000000008000001004008004100000000001009000000000000020000000400000000000040000000040001000000000000000000003008000000100008000400000000000000000800000000020002008000080040400010008000000000400000000000000000080000000000000012001000000000000000000000080000000003000000000000000400001000a00100010004002000401020800400000000000000000008040440040000000002000000000000004000108000200020000012000040000000080200001000000000000000000000000000000000000000000008000000400000000000008000400000000010000000000000400000000000000002000000000000000003040000000002204100000000000000010000000000000004800000041000001000020004000001000040800000000000000000000000000000000010000000000000000007500000008404000000004000080000000600400400020000800200012008000000000000000001000050000800000800008000200400000000000001000000000000200000020040000240120480400002000010000000008100000000000000000000000000008000020001800000001000000002000000882000000000000000004400008000000000000000c000000000000020000000000004000000060000400020000082000006000010000000008000000004009014080000000000000000000000100000000000000000000000000004000800400800010000000000002000020000080000000000200000400200000000002000100008000000000000000040000000000000000000000000000002000000800000800008000000800000000000000000000000000000002010020000002000000000000000000000000000000000200000400000000200002000100000000040000000100000250100000800000000000000000200000000000000040000000000000120000000000400080008008400010000000000001000000000000000000000000000000000000020000403000000000800001000000100000000000000000000020000000000000200000000020000000080020008000000000400000000000000200100000000001000200000000000000008821010000000000002010000000480000000000000000000400000010000000000010000001000000000010000000100000040001000000400020008020000000000000000000000000000000080000000000020080020001004800000000000000000080000000404000000000000000000200000044000000010000000200000020000008000040000000000000000000000000420080000000000000080008001220000808001200000000000001000040000000001000008000004000000400000014000080000002400010000004000000000000000200800000000000000000000500000000000208000000000000000000000000000000000020000000000000000000000000009040808800000000100000000000810040800000000040001000000109000004000000000000000000020000100000000000400020800000180000002040008200000400000040000000000000000000000010000000000100400000000000000000000000000020000000000000000000000040000001020040002000004000000000000000080000010000000100400000008000000000000000840400020020c000000800000080000000021000008000000000000000040000020000004080000000220000800000000000000000000000000020000802000000084000100000010004000080280000000400000001001000002000000002010080002000008000200080001000840000008000000002000000000000001000000200010000040000021000000100000000000020000400000100000000002800004000000000800000210000002000004020000400010100000000000000002000000c00002001020800000000010000000000080040000000000208000600000040000100400044000020901008000000000200100000000000000000000000000000000010240008000000000000000020000000008000000008000000000040000000000000000400000021000100000840000000000000000000000002000000000000000000000000000000000000021000100000000000000080000000010010200002000000000000000000001000000020000000000200000000000c0000000000000011040000008000000000000002000000000200002000000000000020000000000000000000000000000000000040004000000004002202020000000000100012000000010000000000000000010400082000000000000048040008000001000c020000000000000000600000000000200400000002000000000000000000000000000000000000080000000000000000000000800000020001000008110000000090000000000000200000228000000002001804080000000000000800080000000000004000040000000000004000000000000000000000000100200000000082600080000180008100000000001000000000100000000300100000002001202008000000800000000000000080000000100810000000200001000400200200001001000000081004000028000000000400000000000c000004008000020000000040004001000200000080000000200000000000000000000800000800000200000000000000000000000000000400000000000000002000100000000040000000000000100004000000000000000000020040000400008080000000000000000000000000402000800000000090000018000000040840004000008000000100000000400000000000040000000000000102000000000020800000000000000090000000000000008000400010020080000000401000000010000030000000800000000000000001000000000280000000000000008010004001000020000000000014010040000000008000000000400000000000004040200040000010010000020000000000000480000001020010000000200000001010000040000000040000041200200000080000000000000200000000000400000010410000200800000100000080000800400800000000080000000440000000000000000018000000020000000040010000200600000000000000044000400201208800000012000020000800000004c00000801000040000008000400000000001000100000000000880000000000000000018000001040001008000000040280030040000000204000002000040008006000000004008000050008000008000103000200020001800000004000004002000010000800000103402000020000020000080022000000010000200000000000000000000200800000000000a000800000001000000200000000000200000000080000000000020008000000040040000000000800000000004000000000000800040020000a00000000030000100040000088000000000010008000400040000000100200000000008000000000000000000000000004000000020004010000000080002000000014000000000000000400000000000001000000200100000090000000000000000000800000100000500010040000000002000004000088000000100000000000000000000100000020000000201000480100000204010080000004800000200000000040042000000600000090000000000000000000200000000000003000008004000002000000041000000000440000000000000040002000000000000210021000004000004006200420000400844200080000000040010000000000000000200000000000000000002010000000000404020000140000000080000000000010000480000000000000200000002004000000000408000000000011000000200000000000000ca00000080001010008004000022000000081000080000100240000000024040000000008008100000001000000080000004000000200040000000001000010000000000002002000000000000000000000020001000000200200200000800021002000040000010000000000000000000000000040000000000000000002004042000000001000220012000000000000800000000008002000000000012000000008400000600000000000000040000000000800000000000000000000800200000000100008802000000004100000800200000000000000000000040001000000004000800020000010001000000002000000000000001000000000000000010400240000000001008000000000200000102000004810000000000000004000000000100002000042400000000800000000080000000000002000000010010000002000000000240000400000000000001412040000001200000000000000000000000000000000000400000000200000000000040800000000000100000000100000000000000000000000000006000400000000080001020000000000000005000000000040000000000000000000000080004010000000a000000402000800000880000220000000000000000000000200000004000200100000010800006008002000020000000000000000000000000000000000000000040000000000000000000000000008000080000000000000000000000000000400020040000040000000000400000000000000080000080000000200000000000000000000000002008000002100100000004000000000000080000000100008000000801000000004000000000000000000001000200000080201000000000000000000000400000000000080000000002000000000008000002800000000000001001040400080000000000000000000040000000000002800000000000000002100000000000008000000020000000000000000000000000420000000000010000000000120000001040000400000800800040100200000000000000802000000448140000080208001000040020000000100800000000000000000000000000000000000002000400200400001000000088000000010008000800020002000000000000000000204000000000400000000100000000000000000004000200000000000000000000000000100c00080000000000000a0000000080004000000000201202000000000080000000000000000001000000000000000000008001400000040000000900000000010000000200000000000000011000000000000008000000800001000000000000000000400020000000000000200010000000080000000004000000088000000000000000004000000000000000000001008000010000040040002000000000100000000003024000000000800000000000000000024080100000000001200020000000000100000000010000000018001000000000008000000120080080000000402000004020084000000408000000000000000080018000000021000001000802000004004022000000000800000000000000001000000040000100400000000400001000080000000a08000000000000000000000000000000000000004000000100000000000000000400800001000000000000000000000022000000000000000000040082000002080000004000080100000000011000000000000050000000000008000010000000000000010200000000000000000000408000000000000220000000000004000008100000000000080400000001000080000401000000000000000000000000010802000000000000001000020000200000000020090000000000000008040000000000020000000080004000000000400100000000000000000200000000000000008004000020020000080000000010000200000000000040700000000000000000000800084000200000800000000400002000800500000000004400800080000000000008020010040800000020000000a000000000000800000000002004000000800000000040000100000000000000408800010000880000000000000000000000000040000000000000000000000000100400000010001043000008008000600020000400000000000004100102080000802000100004004400010000000010000000000022200000041000000000002004000000000000800000008000000200000000020000000014100000001800000000000100000008008810010000400000000000008900000000020024000010000004000000000000000000001040004014200004000000000000a000000000100000000100000004200200000000000032101000000014000000448000010000000000100000000600400000000000000000001000000000000000000090000000000000000200000000010000800000800000100010202000000040000400000000100000000000000000000000000000008100000000080020000000004004000008000000008000012240000000000000000000000000200000800010000000000000004008000000000000000000400000000020000000002000011800000000004004010000000000020000000000000002200000400000400000040000001008000000000200000000003000000044000002000000002000000000000008008000000040004002000040000000000000000000040000040000000000000800100400000400000100000004000010008001002002400000000100400000000002001000004002000200000024010000000000811000000000002000000800000000001000042000000004004000000000800000000080000000420000000000001001000000000204024000000004000800000c000004000000c00020020000100000000040000000000000000000008000021000001000040000000000000004000000000040000000000000000000000000000000020000000002020000000000000000000410400000000004000000000000012100080000000000000000000000080000842400100000000000000081000040000000000000000000000000000000000200000000010000001002000000000020000080000000000000000040000000000080202000000020011000000000000100008010000000800002080200000000015000000020000000000108000040000001420001000000800000000000001000000000000000000000004000004204000000000000800000000000100000010020000000000002000000400120088000000100001000200004200000000020000002000000020010000000000000000000000001002000000000400018000000040001000000000004000000000000a0100000000000020800000000000080000000200010000000000000004000000000000000000080000401040000000000000000000810000010000080000000040000000000040820000000400800080000408000010000001008000200000308000000000000000008000000000000000800000000000000040080080800000000000200000100000042000000080000000000000000000001100000502000000800040000110000000400000010000810000000000200000000000200400000000088000003800100020400010000004000200000080000000000000804040000001820000100010004000028101000804000000000000000000000000040200000000000000200004000000000400240000001000000000002008000400000000008100000000000000408000000000080000040200000000000000000004000000001000000200400000000000000000000000000000004000000000080000800000080000002000000000400400000000000000000000020000001000000000000000000000000000008200000000000000080000000000010020000002000000000000000000000202000000040000100010050000000048800000004000000000000000040002000000000020000004080000000000800000000000400200080200000000a20440800000000080004000000020040000000001100000004008010020000000000000800200000000000000004000000000004802024000000400008a10008000001002000000000001040000400000100000004000090010400040000000000000400000090000000800000000002100000000400000040000000000100000000040000000000000100000000000020000000081000000000000002000000000048000000000000400000000000000200020000000000000001800000200100000000000000000000000002040000000000000000040900000000000002000000000000400400000100000000000000000828001000000280080000400000010000000002101000000400002200000c04000000024000000000000004000000004000000040000080001000000008004000000000010000002202000000000010020080000000000080000801000010000000000002000002000000000000000000801020000000100000000000000000000000001081000000000014000000000800800000404000010000000000000000000000108000000001010000000800000004000000800080000080000000800000002000000800000000c0010000000000100020000000060000000000000100200400000000460000000008080100000000040430000000000000000000001000000000000200000000002001000000400000000802000000000000000000000000000000000800080200000200000040000000800000000040100000020000100000100040000000000400100000000800020000020000000000000000410200008402008000000080000000000010000006100000540000000001040000002010000000000000000000020000000000000000000000002000100100000008020400000000000000020000200000000800000000000010008000000000000000000000000010000100400202000000000000000000000000000100008000000000000002080000000000200600010000000040010000000400000000000000000900008000002000000000000000000000000400000000004000004020000000000000804000100000000000000000000020080100001100000400002000005000100400240020000000000000000000000000020002000200080000000000000000000008000048000000000000004000082000000000008000000001000100000000000000001000002000000100008800000000001000000100008000000020028000800400180100100000000002000000000000000000480000000000020010000000090000000002000200400000001060012000000000000010002000002001042000100400008000000400000005000200000000000001000000000080004000000000000800200000000000000800000040004100000000000000000000000000200100000000000000400004008000180000000000000000000000000004400018000800000000000010004000000004000210010000000000200000000000000000100000002000000800080000000000000000080000000002000000040000004000000004000040100020800002000000000200000010028000000000000000000000100000000000000000000000001000000000100000000000000000000080000000000000200000800000848000000000002400208800000400001200000000000008001000000000004000040000002001000000000000000000001000000000800000000000002420000040000410080400000000010010040000400020000020000000000200000000000004030000000000000000000080000400000004000000000000000000000000000002000000000000000800000042000400000000200000000000000000804000000100002000000000020000000000000000400000100000000010000020080000008200000280000000100040000000000080000200000000200008000000040000000020000000000000008000100000000000000008000000001000000000000000000000000400000800000000000000400000000000001008000020000000000000100000000008018000000800002000000000000208004000000000000000004000020000000000000000000004000000000000000000000000000000000040000000000000000000b00000002000100090000000000000000004200000080010401000000000000100000000000200005408000000000001000000000001000001200000008000000800000080024000000000800000200000000001008008000000002008000000000000000000040000080000004000000000000000000000400100000002000400000020000040000040890400000000010000000000400010400000000490000000002000000000000000200000000000000220000000000000800000000001920000000000004000000000000a00000800000200000010000040000000040004002000000000000000000a002000000000000000000000008080043000000000000401000000080200000000000000000000000800000100000400000000000800000000000002000000000820480000101000000000000005000000000000000801000110000080000000000800000000000000000000000000200000000000081000222000000600000000000040100000000000000000000600000000002104004000000800020000001000400000000000010000110000000000000400000000000080100000000000002000800002040000000800020010000004000000000000004000020000008000008104000a000000100000000001000000800400000000002600040040000800000100000002000020000000400080080000000004001000400400000000000000080000000000000000200040000040100080000000080000040012000000400000008004000000000000000040040000000000410100000000000020000000000004000000000001000000004080020200000000000000800000000200100000042000000040080200000100800000000000000000200000000120000000010002000180104000000000008000000220000000000000000020002008020000000180020000000000304000000000040000004000000000100000800200008000000000000000000002000000001001002000000000000000044000000400000000000001000000000002010000000840000000010080000010800040000000000000000000000000000000000008000008040080000000000100000000080020000000000000080000000000000000100000000000100200100000000001000000000000000010000080000080000000000000000000000008000000200000000001000002000088000418000400000000000200100000000000001000040000004000100000000002080000020010000000800020000100000000000000000600000000000010000010000005000040040000000000008800000020000042008000000000000000002800000040000108080004000001000000001000000000000404000100000000800000080010002000000701000008000060000001200004000000000800000000000100000400000000020000001000004000000000020008000000000000000000400000000200000000000000000000040000014000000001000011000120000002100400000000000400000900000080000002000000000000400000000001010000004000100100000000000001001880000000000200000100000000800000000000000020000000000044400000010000000090002000880000002000800010000008000000000004000000000000000400a00000000000000000002000004000000000000010000020000002000001000000000080000001200000800000000002000020000000000000401000000000401000010048000020080000000000000000000001000000000000200000000000000000000006000080000800000042000400000000000008040000000000000080008000000000000000080810142000000000004001000000002008200180000000000000000c0000000001000000020000000002040000080000000000000000000020001000000200080000000040013000000000000000100010000200000200004000000401600000000000000001028000000000000000108000018208a004000400001800800000004000100000010000000402000000000080800000040080000000100000000100000000002000080800108000000000000000000200000800880000000000001600011020001080000000000400380000010081040000000020000000000000802000200000002000400000000c8000000002000018000000000002010000000000000000001000100000000002010000004000000088000400010000000010000000000000000000001800000000000004000000002800880000000000000000000000000080400000000000001000000c000002002000000040000000040200000002000000000000000000001400200000000000401008000000000000000000000000002400100400200000604000000800002000000100005000000008000080000080000080000100000c02000000000000400001000000000000040010004004800180000000000020000060000000000800000100000102008000800000440020000000000104000000000120000100002000000000100000000200000000800000000020000020080000000000010200000000000240000000000000000000010000010000000040000040000108000008000040000000002000000000000200000000020000000000004000003400000010000000000000000000000001000000000000000000001000000000000000000000000000000000000000000000000000000080004000012400000000000000000040204200000000040200000800004000000000200000000000002080001800000000002000040010400008000800001400000000000200000080004800000000000000000014080000000000080000000000000000000400000000000000000008000210000000000000200000800188600000080000000000000000000000000004100010000000020000050001000000000120000000000020000000400000000000000002000208000004000000020000000000006400000001000080000000000000000000002000000000000008000000000001000000000000008000008000000000000000000040000200010000000000000808000000000040080000000001000040000000000000000200000000001000000000000040000000000000000000000020000000000020000000100000000000000000000400000000000001080020000000000080000100020008000080000000080000000000000000000012000000000082000000020000040002000000000100400000000020128090000000000020006000002004002000000000400100054000000010008000000000000020804100000004020000000000000000000400000000040000000000800000000008008000000008000000400000088000000000000000000000000000000200000080000120000010000025000800880000010000000040002000000000040000000080000000000000000000000800400000020000000001000080000004800010040010000010000000000000000000000000000020000000000000001040000000000004000000000000400004000000000000000010000010110008000000000000000020000000002000000000008808000000000005800200000000000000000000000000000808000000000000000000002000000000040000000000041020000000000000000000000400000000000000000000000000000000001000000000000000000000200080000000000820000000000300000000000000000210000000000400000400600000000020200000100042000080000c00000000000080000000180000000000000024401000000000000000c0004000000000100000000000020100098008000000000008002000000000028000090080044000080000000000000000000000000000000002000110000004000002000100000001008000000000000000000040000000800000000000004000000001000000008000020002000800100000000000000004000080000000000020008180000000020000800000001004200400040000000000004000000000000000000210000000010000040000003000008000010000080000000100002000000000000000400000000000002000000000020000004004000000000000400800200060400000000011000000000000004000000080010900000000004080000000200000000880000000000000000000000000090a0000000000020000004000006000000808000001008004000000000048000000801000110020000100020000000004000000000000008000000000000080200000000020080000000000000200408000000040000000008068000000000810000020100000000000000002008000000000040001000002000000000001000080000000000000000044000080080000000000001240000000000004000000000000800000000042000000000000008000000020000000000002200000800008000000008000000000000000000000002001000082801000000000024000020818000010000000000002000000000040000000001004000000000000040000000000000000008008020000000000880020000020000800000020100000000000000000004000080000008410000000024243000000000000200000000000000000000001000000000000002000080000001200000012000000200000080000000000000000000000000000000000000000008000001000000020000000040004000000010000000000001080000000000004000400200840800000010000000000010000000000280000100000042000000004000d00000000000001000000000000120008000000000000020000000000000800000040044000002000000010000c1804000004000000000000800010000080000000000000000002000001000810000000040100080000000000000004000000000100000100080000000000002100000000200010000000020100000000000000080001000000000200000000000040000004000200000000804000001000000100000000000040200100000008004000008000000102200000000000000000400000000200000000000000010004000000000008000000020000000000004000000002000000004000002000800000000000000000000000000000000000000400000000000100000000020000800800002000000000100000000000000000000000040004020000080000008000000000000000105000008001000000200000000000021080000000000000000a00040000200000000000000000400020000000800000000000002000000000000500000010400000400000000000080000004000004000000200100000000000000000000020002000004000000000002000000000000000000000000000000000000000400000000000000000000000a8102000000000000002000000000000000002200000000002000400000808000800800040000000000000004404000000000000000000320400000000000840000000000100200000000000000006000100080000800000000000000002000000000000000000000000108000000800000000040008000000010008000000000006000100001000000000080000000000008001000002000000000004000000020001000000000000000000200008000800000002000002000000200008c0000000000008000000000020000000100001100000000002410000000000000040010004000008000000000000800000000000300000100000004080000000040000000c00000002000004008040000000000000000000000200000000000000080000800000000000001008004000020000000000000800040002010000020000000000000040004800000200000000110000022000000000000000020000000200000c020000840000000088000000000010000000200000000040000000400120000000000000600000000202200080010000000000000000002000000008000000000001000802000000000080000010000000000000005000800000001000000200021800000002000000000000000180000000000000000100008000000000a00010001000000000000005000004000002800200000000000101000000000000010100000000000001000004000000000020000000000008000000000500000040000000000000400000000020410000000000000060000000000008200000000000060000080000000000000008000000011000000000400040000000002008000040000010000000110000000000060008000000000100000000002002008000010000000000000000200000000002080100000200000000011000000000000004000000000000c10000100000000000000010008100008000400000000000810400810008000000000400020000020010004100000000000000000000000000000500000000040000000000000000000000800000000001000080020000000000004000000001000001000000000000000001000000044100000000000300880000000020000000000000000000000000000040000000040020008108000030000000000000000000000020040020400000400000000000000100000000000801000000000101000000000000000000000000000000000001000000000000000000040000000000000200000000000000120000000000000000000000800000000040000800420200000000001000000000001400100000000000000000020040000001000280000000000010000000000080004000000004200000020000040200100080000000001c1000000000008000000000000000000000001000000000001000000000040000000000002004000000000040020000000000000080000000200000000002000010000000000012000800000000000000400000000000000000000000000000400800020000000000000000200000000000000002000400000000000000000000000900000400000000040000000010000000000004001000000020000000800400000c10000000000008000202800000008000000000011000000000000042000000002008000000000400000000200001000000000080200082000000004000000040008000000100000002010000000000000000000000000004002000208000000000002000002002001000000402000000000000000108000000000400000000000000000000400000008004800000000000000000000000200000000000000800001000000100000000000000200000000020040004082000003000000200800040000000002000000000000400800408000000000000000000000000008000000000001000100000000400200400000001000800000000200100000000000040000020000008000000200000000000000800000000040008000000000000000000010200000000000000012000000000008000004000000000000c102000000001020010000000000000200000000000000001010000000000200000000000000000000000110080000000000000808a00000800000102800002000000400000000000080000000048000100000000000000000000000020c000000020000000010400002200004000030040c00000124c0010000000000000000000000810010000000202000008000000c00044024000100000100000000000020040000000040000100001400000020000000000000000000000000000110000000000200080000000000050000000010000040080000000000801000000000100800000000000400000000020080000000000000008001000000000000000200000000000810000000000000080000100000010000000000010000000000000000040000200000000040002000008080000000000000000000000008000000008008000000000001000800000000004008000000000800204000004000000000020000000000401000000004000000000000000200000000004000000200100800000000200000020800000000c0000000000000000200000002000000800080000000100800000380000000100040000800000000100000000000020180000820000000000000000000800000000000000080000000000011004000000080040000000000000000000000008002010010080000001000400000000000000000000040000000102000000000040000000000000000000000000000000000050000204000000000000000000000010040000000000001002080100800000000000000000000000020200000000020000000000000480200000800080000400000000000800440000080020000080000000000010080000400100000000010000000000002010000010000000000800008000000000000020000000000404000000008880000000000020000108000004000000001000040000200000000000000800000000000300000000000000000000000000500000001000800000000040000000000000000000000000000000000000300000000000000000020000008010000880000000000010000000000040090000001400000000000400004000000000000000020085000000000000000010000000000000000100000004000000000000002000000010080000000080000000980000000008000800000008000000000000040000000000100000000804000000001200000080000200000000000000000000100000000000000000000010000080040000000000000000000000000000000000000100002000800000000000020000000000000000000000000000008000000000000000000020004000000000000820000000800000010000008008002000000000104000000000800000000000000000000000000200000000040000000000000000000000040000000000000000000000008000000008000000000000000000000008000000010000004000000004000001000000010000000000002000900000080400000000200004008000000000000002000000000000000080040000000200000000000000000800001000800000000200002040040000000000000100000800000020004000080004000000000000000000c00000000000001000000000800000000000000000400002080080000000200010000002402040008000600000400000000020000040000021000000100000000000020000018000000000002000010000000000000000000000000000000000000000000000100800000000000000000000000200000000010000000000000000000000002000000100000000000000200000200010000000000000000000000200000000000000000004020000000002002000000004000000000000000000000010000000100800000200000000008204000000000000400400000000000000c00000000000020008010400800000004000000000000014081000000000040000001000000000000000000000000000000000008041000000002000100400000000020000000000000000400800000080000000000080400002000020020000800000000008000000000004000000000a0004000000001000010000000110102000000208001000800002900000000001000410000000008000084440000000400200000000000040000000000000000000000000000000020000000000000081000000000210000002000000000004000000000002001000000010000000400000040000080040002000000008002000000000000000000000000002000000000000000200000000000000200000000000000000008001010000010000000000040004000000000880000001000000000000000082400400000000800000000000000000000400000000000210000000002000c0008000040000004000000100000000000022000000800000000000002400000400000404002000000000400000100400208008000000000000000000000000201200000000080280141200000008810000030000100004020000004400002002000000040000002008000100000000060020000000000000000000000000000000000001000000000020004001000400000800020001000080004000004020002000004040000000000000000020081000000000000000000200800000000000000000000000000000000000000000000000000000000000000200000000000000000002000000000008000000000000000000000000042000000000400000000000000000000000000000000000000020050000000000000200000000000000800000001008100000300000000000001000000002000010080002000000004000000200010000000000000000003002000000000000000000000000000000004000000400000040000000001000040102000004000800001000800000002000000200010000000000002000000000000000000004020400040000006000000000010000000000000000000000000000400000200c000010800048000000101081010008000002800000000004000004006000000000000018000000004003000000002020000800800020000010000000001000000000000004000000400100000000000400000080020101080000000000200008000800000000080000000102000200000000000040000000000000000000200000002404000000000000000000000000000100000000000001000000008200000100000000080040000000000000000001000000000000000020000000004000000000010000000040000000000080000200800000010001080000000060010000000008000000000000000000000001004000000000080000000000000000000000000000000300804040000000000000000000000000020000000080000000000000000000000004000008400000000000000004000000000000800000000000020000002000000000100000000000000400000000000040000000000004000820080000000200000000008000000000000000010000000000000000000000000000000000004000300000000000000000000000000002200002000100000001000000000000100000000000000040040000000000005000000009000080000000000000000008000020000020002000000000080000000000010000000040080000004008000000000010000810000082000000000000000001000000400000000300000000000002100008004000800000001400000000800000000001001000400000010080000000000800040000000000000000000401080400000200000000000000800000000000100000100040000000000000000010008000000000000000000000080040000000000000000000000000001000001000000200000000000000000000800000200000400002000200040000000000010004000040000080000000000000000004002000100000000200800400000000000080200000000000400020000000000000000000000000400000000000210000000000000000000000000000000800000200000000000020000000000c00000a00000000000000000020000000000000002000000020800000800000000000000000000002020000200000008000100000081000000000000002000000000000000100008000000000002080000000000000280000800000042000080088004000000000100000200080100000000000000000100010000800020000000008000000000000000000000000080000000000408000400000000024001000000004400200000008000020008200000000001000000400004008000000000002080000001020000000000000000000000100000000200000000000400420000000010000000000000041000000000408000000200080000008002000040000000008000000000201000000000000000000000000800000000000000000004008000000000c020000000000c2000000000020000000800002000000000000000000000008000000010000000000200000400400010000000000000000000000004000080110000010000000000a0200008000000080020000208011000200000018000000040090500080008000000000000000000200800000000000000000000000000000000000200000000000000000000001020820000000000000200000000200000040000020400000200008000000000000000002000000000000000000000000000002220800000000000000000000000000000040000001000080000200001080020000000000100080000000100004000000000000000000001000000000000000000040000000000900800000000000000000010000000020000000000800000000000000000000000000000000000000000000200000000000090008002000800000000000000000002000002000000000000001014000000000808002000020000000000000000000001001000000000800000004010082001000000000400000000200200000000000204000000000000000001100000000000000010000100000000840000408000000000080000000000000800000002000000000000008400c0200000000100000000000020000000000001008000080010080000000000000000000000800000200000001000000080000000100000400100080000000000000000010100000000000000000000000000000000000000020010000000000000100008000000000080000000000000020000000000000000000000800100000000000000000000001000000004000000800000000021000000004000000000000000000040044000080000000000002000012000000000000040080000000048002000000000000001000000000000000008020002000000000000000000000000000001044000000000000000000000000000000000000000000020000000000000040000000000000002000100000000008000c800000000000012400004000000000000000000000000400000400000000000000000000000000000010000000000000004020000000020000010000800000000000001000000000000020020000000000000800101000400000000000020000000000002000000000000000000000000080040040000008200000000080040000000020000000030000008000000000000000040000000000000000000010004000080080000000000000020008000800000000000000200100000082000000080000018008000200001600000000001000002000000000010000000000000000000000020010000000000002001000040000000028000000018004021000000010004000000000080000000020000004000000000000000000420000000000000000000000000000040020008a0080000011000800000000200002000000000080004000000000008000010000000000000000000000000000000800000080000000000001080000008000080000008000080200000000400000000000041002080000000200000000000000000000000000300000000000002000000000000000000000001002008000804000000000000001004000000040200000000000000000008000000000020000020000000004000000000000800000000000400020000000000000080000000000000000800008002000000000000000000000000080000000000000000000000410000000000000000040000000000000000044000100000000000000200400000002000c00004000000100000000100020000000044000004000000000000000040000000000010000010040002200000000100000000000000000000000000008000000020000000000000000000000000000000000000001004000000000000040000000000000000000000000000c000000000448000084000080420000020800004000200810000000000000000000000000000000000000000800000000808000400000000000000000200000000000020080000140020000000000000000100000040000000000040100000000020000000000000001000000010010002000200000800000000000000000000000000000008006000000010000800000000108000000000400020000000000000400000000000008000080000000000100000010000000040004000200000000000000000000000000000000000080000000010000000000000000000200000000000000000000040000000000000000400000010044202000000004000000008000000000040800000000020010004080000002000800200000000004000800000000010000000000002000000000000000000000800000000000000008001000020088004000004000000000000100000010010000000020014000000000000000800000000000000000000110000001000001800082000000000000088000001000001004000000080020000808000000900002000200000000000200000000000000000080000004000000000000000080000040000000000000010000001001000000000080000040000004000000020000200100100080000000200011000000000400000000000000000808000400000000000000600000000000c0000000000010004000000100000000000000800000014024000000000040000001000048020008000000000000000000000000000402000000000088004000000000000010000800000000000000000000000000880000084003000000000010808010000002001000000000040000000080000000000000008000000000000000000000000000000010000000000000000000000000000000000080408000000080000000008000000000010020000000000004000000000000000000000000000100002000000000000080000000001000000000000000000000010222000800000000000000010000008201000000000000800800200080000000000010000000000000000010000040100000200000004000000000000000000000000800000000000000000000000804040040000000000000020000080800000000000000004000c80000400000000000001000000000002202000000008000380000000400000001000001000000000000202100080000000000000040000000004000100000000100021000000000000020000000000082000000000c000004000000000001000000000000000000000020400000880000000000000000000800000000000000000000020000000008000001000000000000000000000000000000400200400000000000000000010000000020000000000820000000400000200100000000100010000000800000000000040001000040000000000800000000000100000002000000000000000000000000900000000000000000000080000000000001000000000000000800002000000000000020000000000000002000000000000000002000030001040000000040000000000000000000000010000000004000000010400000030100010000000000000024401000020000000408000000040020000800000c02000000000000000000000000000008000000000080810001020008100040000001010008004000000480000040000080000000000000000010000000800000000000800000000000480000002000000000000040000000000000000000000000000000000000040100000000000000000004000000200410000081600000028000000000000000000000000000000000000010000001004000000004009800240000010000080000002000001004808000000000000020080000000004080004000080000000000000000080000000000800008000000000004000000000000000000000000100000008001000000100000010040000000000044000000000000020000a00000004020000000000000020000000002040080100000000000000100000000000204400000000000080000020000000000200000000800000000000008000000000000100000000010000000008004040000000000008000000200000000000000008000020000000000000000000000000000000000000002000002008000c0000000010000000000000000000000000010000000000000000000100000000400002100000002000000000000004002000000080000000000000400800000800000000000000410000000080000000000000000000000000006000000400080000000020000000000001000010600000000000080000000000000044020004000000100004800020020100001000000000000000000000000000020000000000020000000200000000000000000000000000000008000000200000000000080000100100000000000400000000284280000000800000000000008000020000000020000000000000400000000000000800000000000000020000000002200008004000000080080006000008000000000204010000000000080000000000800004800200200000000040000000000400000000020000000020000000001004000000020000020000000000000088000400000090800200000000000000200000000000100000000000000000000000020200100000000040000500000000000084100000040000880000024000008000002000000000000000000000000000000000000000008000000000010000000008048000010000000000000000000001000000000800000002000000010000000c0000080000080000000001400000000000080000000000000000004000000000600001200100000002000400008800001000000000000000000000000000800004400000010000000000040000000000000100000000000002000000000200000000000000880004000100100000080020000000000000000400000000000000804000000204000000000090000000000000000000010006000000000000010000000000000000004000000000200080000002000000200000100000000000000020000000000000000002001000040000000410010000000000010002000000000001000021000000000080020004000000000080000000000000000000410000000000004400041000000000000100000000000820500002000100000400200822000800000000008000000010001000000000001000000000000000800020000400800010000000000002020001000000000010000100000000000000010001000000004008002000000000000000000004004000000001080410200000000002000000000000808000000800201004000000000000008040000002000000000008000000000000100000040000000000004000400000000000000000000024000000000000000400000000008000000a80000000000000800000000010100080040000080000000000008000200000000000001000000000000000000000000000000400000004000000080001000000000000000001000000000000000040400000010002000000000000000000280020008000000000080000000000000000000000000000000000000008000010000000000040000000000040000000000000000000000200400000010000000000002000000000000040000002000002000400000000200800048000000000000000000000000000000010000000000000000004000000080040000000000140020000000001000000820020000000000000000000000000000400000800108000004001000004000000004000f000000008000800002000000200000000020000004000000080000000000010800000000040000800001000080000000000000000000000100008c000000000000004000000000000000000000000000000010000820040000000002000000000000400000000008000000401000008000000000000020000010008004000001000080200000010000000014000000010000018200000004002000080000000000000010020000000800000400000000000000000000000000011000002000000000001000000000008000000006210000100000000000004000000000000000000800000000000000000100000000000000041100000000100000000000010000000000000000000000088000000000040400000000000000200000000000000000000040000004000000000201010000000000002000000210000000000000010000010000000000000001000004000040000001000000040000000000000000000000000000c000000000000200180000400000802000000000100000000800400008004000000000000080000000000100000000000100400000400102000000001000008000000200800000000000080000020003004000000000000000000000004000000100000000000000001000080000000000000000000800004000000200000800040000001000000100000800000000000000400000400000481000000004000200080400000800002000000000000000000080004000802000100000200000000000000100000000400000000000001400020400020000800001000004000001a0000000000010444000000100001040040001100024000008000000802000000400800001000010000000020000000800000000000100080800000000000000000044400000000010400000000000040000000000808000000050000000000000000000000000000000000000100000001000000000000000080000000000000000100000000000000080000000000000201000008000840000000000008000400000000000000800000000000020100000001000000001000000000000000000000000004010000000000080000000000000200000000000040200000000000000000000000400000040000002a20400000000000000400800000000020000000000000000100002400000000000000000088000000000c00000800000000800200080000000000000200000000000440000001000000401000424000800040000000000800000000000010000000000000010800000000000000008120088000000000004001000000000001080400c000000000000090080800000002000202000000000100c00000000000000000000000000020800000000000000000000400000400000001000001000000000000200010000000022001000000000000008000000000000022000000000004000800000000000000000000040000000000000000000000000000000420000000000000400000200000000000800000000000080000000000000000c000000000000000000000600100000400001040000040000000000048000000000000080000000000000000000000000000400000000000004000100000000440000000000002100080000040020000000800000000000000000000000000200002020000000101001000000000480000000000001000000000000200000080000000020000020000004001020000000000000000020000000000000000400004000400000000005000000000400000014000000000000000000000000000000008000000000800000000000000000004000000000004000000000000000000101000000000000000000000000100000000000000000000000000060000000000000000000200200000000000000000200000010001000000000000000010100010000000008000000000400000000800200100000000000000000004000000008000400000100000000000001008000000410041000010202000100400000000001000004000000000401020000004080004000000000000000000000000000000000800000000000000000010000020000000000800000000000408004000010001000000000000000200000000002004000200000000402000000000000008000000020000000400000000200000118400000010000000003000000000080040020000200000000000000880200000000100004800000000000100000000000000000100000000000000000000000400000000000000800000000000104000020000000800006410000000000000200000000200000000000000000040000600401000000000000001800000000000000008040002000000000000208000008000001800100000040100000400000000000000000000000200002000000000080200000000008001000000000000288010004000000003000000000000000000001000002000800440010000001000600001000004000000000089040010000000000000001000000000000300000a00000000c0000000000018000040002800004000004000000080000000000030200800008008000402000000000000000000000000000008040000010008000000404000300000000110000800000002800100000020000000018040080200000000410000800000002000104000000000000080000000000000000000000000080004000000000000400000000000208000100000000000000080000000000000000080860008004000000000004000000000000000000000000000000001000004000200000000000000001000004000080000000000000800000808000000000002000000000000400400000000800000000000000000000000000000102000100000000000000000000102c00000000000200000000024000800000000000000001000400240001000000000020004000180000000804000200000020002000200080000002000a0002000000010000000002000000200000000000000040000000088040200000000009100000000000020000000040020000000000000400400800000000008000100021001000000000000000000400000000000000000000000000100000000000000000000000000000000010000000000000000000000000000000010020000000000010000000000000000000000840010400000080000000000000000000000000000500000008000000000040000000000000000040000000000a00002000008000004000000000000010000000000002000000000000200000400000000000000000000000000000000000000000000002080040000000000000000000000000000000010000000000000000000000400000000040000000000000000001000800400000204100000000000008000400040000040000000040000000400004000000000000001200000000010000200000000000804000800000000000000000000010000000000800000010000000000000000400000000000001002000008000200000000000000000000000010008004000000800000000000410000000000000000004000004040000000000000040000000000000000000000004000000000000000004024000000000400000000000000000000000100000000000000000000000000000020100000000000000000000000000100000010100000000000400000000000000000000200000080000000000100000000204901000000000040000000400000000020001000000200080000000000000600000000000008000010200000000000000108000000000000000000000008000280001000000100020000000000000002000000000000000000240000000002000000000000000000000000000000000000000020010000200004000200124008000000000000020400000088000000000000000000008000000000040002000100000000300000880000000100000000000000000080000080000000000002000000000101002000000000000000000000000010001000000000000000440000002000100000000100000000000800100000000080240000000000200000000000800000200002000000010000000000000000000000000000000000902044000000800000000008000000040000000000000000000000000000208000840008000000000000006000200000800400800000000000000000000010000000004000008000000000000000000008000000008000000108000000000000000400000000000001002000000000000080000000002000040000000000000000000000000800000000000062000000001000400000000000000000000120000000000004400080000008000000000080000000000004000000040000000000002000000000000048040000000001000000000000800000000400000002000000001000004001080000040000002000000000800000800010000000010000000001000000000000000000800002000802000000000000000800000000000000040000000000000000080040001000000000000004000008020010800000000010000000000c0000000000100000000400100000000000000008902001000000000000000000000000000000010000000000000000001000400000000800800000000000001001000080000000000000000000000000000000004100010a000200000810000000000000000000000020000000000003000010001000000000000044000000088000820010000000100000800800000000010003000000000000400002000000080000200000001000040000000000400000000000400000003000000400000004000000000011800000020000100000001000000000000000000000000020000000000000020000020000000000000000000011000000000080004000000000000018000800005000050000000000008000001000004008000000000000002a01000040000000000010000040000000024000000040001400001010500000400002801008200000080200000000000000000000200010000000400801000000204100000080000010008900000002100800000000000280100000001000c000000000009000201000018000000000080000000040000001000000000000000400020000000000000000001800000000000900000000000000000000000200000000100000000040020000000000000000008000000012040000000000000000024000400000000100000000000020000000000020000000000008000000100000000008000000000000000010200000000010000800000000008000000100010000000000080000000000000000108020802000000000002000000000010000100002000000001000100000208100000000008001000000000008004000002000020d008400800140400060002020412044000440000008000200000000000020a00000000000000900004000000100000000000000400002000000010000000000000040040000000008000000000009000000000000000000004000080000080090040000000001000000000040000500000000000000040000400000000000000010000c08000000000002000002000400440000008000000020000008000000000000000000001000200000000000000000000000810010000000000000000000000000000000000000400000000000040040000000000200010000002000200000000000000812001002000012000012000000000000000000000000000000000000000080000000000000000200100000800008000000000000000082000000000000008000000000002002000000000000000006000000002000000004000000000000000000000000000001802000000000100000800000000004008002000000000000000000000400000028000001004400000000300001000000000000200000004080000400100000000000000280000024000000000008001000000000000040000000000000000000000200000000000000000100000040000000400000000000000000000100000000000002000108000010000800001000010000000000000000000000004020204000004000000000000010000000000802000800000000002000010000000000020040000000000008000000000080000000010004000000000000000000020000000000000000800000000000800480000110000040004001000200000010010000000000000000420020000100000004000002100200000000008000000000001000000000200000000000000080000000000000004000000000000800200000000000200000000000010000000000000000000100200000000008000000000000000400000000000000000000000000090000400002010300000180000040010000000000000000800001080000000000000020000000040000000080000100000800000022000040000020001000910000000000020040000000005008000000000080000000000000000002000000028000400200000000000000000080000200800000040001000000004000000000500000000000000400010000000080002000000000020000800008000000000000000000020000002000000000000000000400080000000000000000000000000000024001000000400000000000200020000000008810000000000140000200000000000000050000000040000100000000000c2041000800400008000400000000000000800000000008800000000001000050020440004000000000000020040000000004000000000000200000000000000000000240800000000000100000000000000000000001000000000000000020000001000000000000000800000020000000000000000000000000000000010000000008010004000008000000000002040000020000000000000000000000000000082000000000000008000000010041004000000200000000000000000000000010000000000000200000000000004000000000800000800000000000000000000000000010000000000000000000000000000008000800000000000000000000000a0008000000000081000000000400004800000000000000000000001000000000000000000000000000080004000000040000000000000001000000000000000008040000200001000100400000008000000000008000001000000200000000000000000040020000000002000000000000000402010100040000000000000002000000000000000000000000001010000000000000000000004000000000000300000000000000002400000000000000400000000000000004000010808100080000002004000420008000000000080040000010000000000000000000000000040000000000000000000000020004020000000000000000080000000000000000000000000000000000000000400080000000c00000000000000000400080002000800020800000000000000004000000000000000018000000000800010000000000000008100020401000000000002000008000002000000060000000100004400040000000000000020000004400000000000000000000000028000000000000000400000900400020000010000000000040000000010000080010000000000000424080004000003000200020001200080000000000000000800800000100100000048000000000007000000000000000000000000004400000000000201020000000000200080000000220050000002000000201008000000080000028000000000000000000000000200000000000000000000000000000000000000008000000000000000000000000000800000440000000080008020000000000000100400502020000200100000000000100000000001000000004400000000020000001000000000000000400000000000020080000000000000000000008008000000000030210000000000000000040000020000000100000040000020000800000000400000000004100000000000010000000200000000000080200010000010000801000000000000000000000000020100c0100000080000000000000000000021000000008000048008000400008000010000000008001000000000001000000000000000004004006000000010000000000002000080000000800000001002002400000000000400000000000020000001000000001000000000100010200000000000000800204000000100000000001000000020000000000000000000000000080000000000000000000000000000000000000000000000000000000002000000200000004100600000000000014000000000000400000000000000000100040000000000000000000000000004000000000000000000000000000030000000000000080000000420010008000000000000000000000000000000200000000000000800000800000000200100000000000000400002010001000108000020000080000000000000000000040000004000000001000440080010000000000200000000400840000010000000000028820800002000000002000000000000480000008000000000000000004000002800000010000000000002000000000000100040000000000000000000000000000000000000000000020000000008000000000000000000000000000000001040080000000300000000000000020008010000000000020000002000000000060820000020000000040001010000100800000000000000000000000000000000000000000000100000000000000100000000004000000080001000000020020800000000010000000000000000000000800004000200000000000000000000000008000000020100000400000800000020080020200000002000010008000000400000000000002000000414260000000000000000000000000000000820000020018000000000000020000000010000080000000000010020000000000000800000044010000000000000004000000800000100401000000000000000000000000000000000001000000000004000000010000000000001000000000000000000000010000000100000000000010000020020000000000000000000003808000000000000000000000004008000000000000000800200000100000000000080400000000000002000000200000009000001100001000400000c00800000000080000000000000008000200000040000400040480000000000000000000000000800000000000000000000000008840000000000000000000000000202004000000006000000100000080000000000000000000480c000000800000040004000000000d000808204000020020000000004020000000000000080020400000010020000000000000000000000000000000000000000000000000000000008000000000000010400000000000000000010000000000000000000040080000000008000008000004000000000008000000000018000200000000000000000000000002200000000000000000000004104000000000080010000000000002000000004000000040000000000000000804010000000100000000000000000000000040000000101000000001000000000000100000008000002000000100000000100000000000000000000004000000000002000804100010000000000000000081008000000408020010000000000000044002000000000000000100040000000000000002000000005000000000800000420000080000000000010000000000000000000c0000000000000000000200000000000080000000000000000000000000000000000040000000000000000008000002000000c4024000000000000000000802000000100100008200042000001000000000000000400000000000000000012000000120000000000100000000000000000003004000000000000000001000001000040001000000010000000000001000000000200040004000000000010000200240000000000000200000401000000800000008000000000000820000000002000000000000000040000000400000000004001000000000400200000082000000000000000000000800000004000000000000000200000000002000880000841000100000000000000000000002000000000400800000000000000000001000009000000000000000000200000010240000000000000800000001004100000002000000000100000000001000000000018200000400000000000000000000000000000400000000008000200000000001004000000000000000000800080000000000008004000000000000100004000000000000000200002000000000010000000000000000000000000800200000040000000010080040040010000000000000000000000000020000000000000000000000000000000400000100040410000000004000000008000000400000000c00000000000000000000000000000001000000000008020000000100000000000000000000020000000000000000000020000000200000000400880000000000000000000000000800000000000000000000210000000002010200001000200000400000002000010008000000000048000200000000020000000000004000000000000000048004000000000000000000001000400000000000000000800030000000000000100000000000000020020400200000004008001820000002000000000100000000010000000800800000000040000000000000020000008040000040000080000000000000000210000000002000000204000000000000000000080000400800000000000000002001110008000004010080040000000000000400002000000000040010000000000002000000100000000000000200090000008000000000000000000000100100000000000000000000000000000006000010008020012000000402002000000820000004000000400020010000000000000000000000020000008000020000000000081202000010080000a00000200000100008004000000080000000040000000000000000104001000000002820008002080000000000008000000000001080000000000020200001200000000000801000000000000000000000220010000850040000000004000000080040000040000000000000000002000000000000000000014000000400000000000100000400000000401002000000000004000009000008808000020000000000085800000000000408000000000000000000000000000800010300040040000001090000100100000000020000201000000200000000100000000000042c0000000000008200000000000044000000000000000800800000002000000000000000000002000000000000000000080000000000000200000000400000010000200000420004000000000000000000000000000000100008000100000000a0400000000000000000500000800000000000000000000000020000000000000000400000000040000004000000000000000000020202000000100000000020084000000100000000000000000000000000000000000000000001000000000100000000000000001000000010200400000008800000040002160000000002000000000000480000020031000000000002000000000800000002040000000000020000000000001000000000080000000040000000000000201002000000000000000002000000400000000022000000000000100000000040000000000000000000000400000000000080000000001000400000000000004000000000010000000000008002020000020000000000000000000000000400000800000040000200000000000080408000200001000200000010080000040000000000012010004000000200000000000000000000000800000004000002000400008000000004000020000000000004000000800600000000000000000000000000000000040100000020000080000400000000000003000000000000a00000080000002000000000040000000000000100002200040420002000000000000000000000040020000000000000002004000000008080002000010100000000000000000404000000000000000000800000004020000000000000000000800000000002000000000000000008000008010000000000000040000400000008021001000900000000200000040010000000000000000001000000820020000000000000000000000008002000100000000004000800000000010002210000000040520800000008000000c000000000201010001000000800000000402000000000002004000004000002000000110000000000002000000000000000000000000000000800001000000000000004000000801000800000000040000000000000004000200400100400000000000000008000000000000000000000000000000000000040000800000204000001000040010000000000000000028040000180000000000000001100000001000000000000401000000000000000000000000000000040200000000000880400000000000000000040000000001000000800000100000000000040000000000002100002000000020000000000800001000800001000000000000000000000020000480800000000000000a000000000000000001000000000000030080000000000000002100000010010000004000000000008000000004000200010004000000002000000000000200100044000000000000000000000040000000001000c00000000010000000002808000000000000000004000000000000004000042000000000008000000000000000004002008000000000044000000000000200400000100000000000000000000801000000000000000060200001000000000100000000004000200000002000000008200810000000000000000000080000010000040100000000000000400040020000080800108009000000000000040080000000000000000000000000000000000000000000000000000000000000000000000100102000000000000000020001080000000004000000010000000000000102000000004000010000000000000000000000000002000000080201000c1000000200000c000000009000021002001000504020000000000001000000000200000008000000000000000000000080000000002000000000000000080008000000000000002000000400000020001000000004020000000000000001000000000080000100000000800000000000000000000000000000081000000000840000000002000100000000000020000000000080000000000000008000040000000000000002000000000000008000000000000000000108000008000000000000004080020000000400200100002000040000000000000400000100080000800000000002600000000080002080000000001000000800000000000000000110060000040022000000000000000200100000000000000000040000000004000000000400000100000000004001100000000000400000000000000020080040000004000000200000000000080041002080000000002000000000000000040000000100000001000060400000040000180000000240020000000000000000004002000000080004030020100040000001000000000000008000c0000004000008000000000000000002000008000800028000041000001110000c000000000000040400010080000000000801000800000a00000000001000000000000000000008000000000000020000000000004000000800000040000000000000200000000000004010400000000200000a0000000400000044000000000000400400020400000000080100000000400200000000000000002000000000000000003000000000000000000402000040000000004002000000000000040000000000000050008028000100000000800000000000008000000000800000800420000000004000110000000010080000040006000000100082010020000000002000000080200003008000208000000000040080040000000400a001000000000400200000000000000000000000000000400020000300000002000000000000000000000020012000000000000000000000004000004000000000101200100000400000000000000000200800000000000000000000000200000000040000000000000000000004400000000040001000000020000200000000000010000000c00000000000000000000000000000000000000000042000008400000400040000000001000000000200200000000002000008400000200040000000000000000008000400000000300000000000000000000000000000000000000000000000000000010000001800000000000000000000008000000000000000004080004500000000000000000000000000000000000000100000000000000400080000000000000200000000000840800000100000200000000000000000002000020000000000000000200000204000000000800020000002000000000000000020000001004000000200000001000000000000300400200000000000000000000000400000000000001800004000000000000000000000040000010000012000000000000800080000008002000000000000000020400000000000040100000000400200080800001400000000008200000000000080000080000000000000020000000010080000400002000400000040000000000020010000000800000000000000000000000080002000008200002020001000000000000000000000010400008000000000000000000205180000000000104000000000000800004000000010000200008008100000000000000400010000000080000000111000000000000000082000000000800000024010000000040400049800000000008000000000000000000022000000000000000400000000100000000000000008000040030000000000000080000022000000008000000000000000004000001000040000000000000000000000000000000600000000000002000040000090008010084000001000000000002810400000000000000000000100000000800000000000000002000000000000820000008024400000008000000100000000000000001000180000000004000400010000800020000040030000000008000080000000100100000401000a0000000008010000000000000000002000000000020080000001000000002001000000002000000000000002000020000000200408000200000000000000000000010000800000000000000000000100000000400020400000002000080100000000001000000000000000001000004000000000000401900000800000004080004000000c0004004000000080000000000000000002000000100000008000000002000000400000000000000000000000000000048000000104000000000000030000000000802000000000000000000000000000000000000000000001400000000000000000000000000200000000000000000000000000000000010000000000020001001000008000000000000000000000000000000000000200800064000000000010000001000000000000000000000000000000000000000000000000000000800000000000020000000000000000010400040000100000000000000000000000200000000800000000000000000040000010000004000800001000002000000000000000000000500804000000002000000020000000000000000000004000000000000000000000000000000000c0004000000000004000000000000000000800000000000008000000000000010000000000000000000000000000400000028000004001000021000010000000100202040000090000000000001000000104100000000000020010008000000010000a4000000081000010000000000182000220000000001000000000000001000000000600020080000000004000020000002000000000200080000000000000000000000000000000400000000000000000004300000080000000404000010200080000000002000000800400010800400000000000000800202000802000002000000040000000000000000000044000000000000000000400080010008000008500000904000000040000000010000000000000000000000000000020000000100000000000000401000000000000000000000000000000014000018000000040000400140008000000000400000001000000001008000000100000000000000000000000040000002020000000000000800000000088002000080080000400000000000000000004000000001000000010000000000080000000002000004000000000000000040020000240000000000200000040000000000000000000000002000000000000000080000000a000000000000000000004000000008000400000000000000020000000000004000000000000000c004000000000000000000000008004000000010000000041000800000000000000000000001000000000000000000800100000000800400008040002801000400000c00200000000002000000000000400000020000000084000000000400000000000008000000000000000000000000000000040000200000000900000100000020400200011000000000000004010000000200000000000000000000002000080000000000000000000000000000000000400000000000000001000000000000004000000020020810000000800000020010000000000000000000000282000000000000000800000020000000400000000000080000800020000000000000800000000000100000000020000008000000000020004300100000400a0000002000002200000000000000000000000004005000008000000010004020000000040004800000000000000004002000000000000000000000000400000000000080000000000000000001000000009004000000040000000000000000000000410000000000400000000000000001000040000000000000000000040000010000000000000000000080000000080000000200001000100000000000000000000000000000000000000004000000800001001800000004c0000000000080000000000000000094200000000000000028000000001000000000000000001040000000008020000020000020000080000004100020200000000001000000004000000000020800000000000000208000000400000040000004000000010900000000004000000000000008010000000000000400000002400100082000000100000220000000000040800000000400800000000000000000000000000000040000000000000100000000000000080022000000000040400010000000000000180000000001000000000008400000000002000000000004000000000080000040008000080000008000000001001000000000100004011000000080810000602400000400000400000080000000000000000004040000000000008000800000000000000000000200100004000000000080000000000401000000400000400000000000000000000000000000400000080000000044000008020040000000000000000000000010010000000000010000004000000800208a0000100000008004820000000008000000008000008011000000000000000000000000000000010000200000001008800002000004000000000800000000000000000000000200000000080000000000000000000000000000000000000000000000100020002080004400003000002081000000000400000010000004000000000010000000001801400000004000000000000000000000002120000000001008000000000001200000000000000400000000004000000000060201000002080000000400000010000000000d200000000000000000000002000000010000010020002000020002004000000000020010000000080002050400000000000000040000000000000004000000000000008000001000000080000000000000004000a00000200000000000020080000010000040001000000004000200010c00000000404001000000001402200000000000008004000080008010000000004002000000000000048000000000001000000000000000000000084100000000000000000000000000000000000000000000000080000000000000000000000090208000000000010002400000000000000000000000000000000000000000002800000080000000508000000002080002010006000000000000000801004000020000004000010000000800000000000c00000000000000020000000010000100020000041000010001008420001000001000000000020040000100000000200000001c0000060002000000001004000000000000000000000000004000180000000010000000020000040000004000408200000000010000000000000000000000000000000000001400000000020000000008000008000400028000010000004000000000081000000000000004000200000000000004000000808200010000002000000000000010000800000010000001008000000000040000000000000000000000000000000000000000000000000000000040100000000000000001000000000000000000000000000004200002000000000010000000000020000000000000000000004000000000090000100000000004000000000000008000000000000000008000000008000140000000002020000004000008000040000001000000000200000090000000000000020880000008000000200200000004000000001000000000000000110000000000040000000000000000000000040002000000002000000000080000002000020c00400000000100000000002010000009001000050108004000000000020822000008000400130000000000000000000010080101000060800000010000000000008040020000000008000000008000004000000000000002000010000000000000000000000000000000000000000000400200000000000040000100000020000000000000000000000000010000000008000000000000000000002020000040000000080000000000000000000000000080000000020400004000010000000000001000000000000020000000000000000000080000000000080000000080000000000000000401000000000080000000000800000000000000000000000100000000008010000000000001000000800040000000000028000000000010400000008000000000001020000000004004000000010002000000000040100000011008000000000000000000000000020011010000000800000200000001004000000000000800000000002000000000008000000000300000000000000400000000004081004001000000200000004000000100000800208800400000040030180000000000000000000000000000000000000040008004100080008400600000000000400000000000000000000002008004002000000000110088002000002001000000000000001080080000000200200400000102000000000000000000000000002000800008200000002000000000200608010000000000000000000088010000000080000080000200000020008020001000000000100000000000002000000000a000801000000000000000000600060000000000000000000000401000000000000000000000000000100000000000010400000000000080080000000000801000000001000000010000100000000001000000000000000000000002000104000000000020000000000000010080000208000000000040000400000000000400000000000000000000000000400000001000000000000000000000000000000000000014000000000001000000030000008001000000000010004000000000000000040000000000000000080000000800000000000000020000020000002000014000000000000000000000000000000000000000000500000880000040001000000000000000008100800001000800080000200000000004000840000080005120000040000100011002008000000000800000200000000000000001800000001000002008400100000c000208021000080040000000000040010000000202a00000100000000010000001000000008000000000000000040440000100000000010000e000001000001802000000000080000000000000100000000000000001000400000000004008000000041800020080080100000008000060000000000000000040000000040000000010100000000008040000000880008000000800000000000000000000000000000000000000080000000000800010000002000000004000000000110000000040008000000000020000248000000010000000800000400000000100000000000000000040000000000100a0000000000000008000008000000000000000200000100040000000000000002000400000000c10200000004000000000000810000000000400001000000000000000002000108000400000000080000110000000240000000420200800001000400900000002004000000000000000040000000000000000000008800000000420002800000800000400000000040000000000000008000006000000000004000000400000001d000012000000000002010000800020000000000800080001800042010000840000410000000008000000000000000000000000000800001100000002000201000000400000880000000000000000020000000000000400010000000a0011000000002200000000010040000008440140000000000000220000000800000000022002000011001000400001000100000000000900400000002000000004000000000800000028002002200000000000400401000000800000000000020000000000040000c100008000800000000000480004020000000000010000002800002800000000000400000041200003000000000010200040000000000000000000008001000002000000080020000008000004000000000000000000000000080040000000010020020000024000400000020811001000010002000000000000000003000000000000020000000000020000002004000000000000000000000000000010100000000020000000000000000000400000000000000000010000004000002000100080002000000000020000000000000180000000000010000002008000000000001200401004000000010000000000020000000000000040000040000000000000100000400000000000040000008000000020000001008000000004010000120100000020000008000000000000020000000000000000000000000020000000000400000020400880040000000000000000000000006000000000000000000010000040000100000000000000210000000000000000000000000000009000000020000020040000000004000008000002000000020000240000200000000800000020000000000000080020000000010004001000000000000000000000008000000000800000000000000000000000000000000000000000000004000800010000000000080000000000000000003000000000000000000000000008040000000000000100000000000100000000000202000020800010040000000000000000000000000000000040000000000000000000000100000000000000000002000010000000000000000000000000c0000100000100000000004000000802000100012000000000800040010048000000000040000000000000100000000000000000020001000000080000000000000024000002000000000000004040000000000000000000000000000000000000000000000000080002900080000002008000000000001001000000000000000000000010000000000000100000020040000000000000400000a0000000000000800000080000202000000000020400000000000800000010000000000000000000000000000000000000000000000004400200000000000000500000000000000000000040000000000000000080000800000000800000001008000800040000000000000000010000000000000000000001000008000000002000000800000000000000040002000000000008080000000000000010000020000000009000000000000000000000000000000000000000002000000a000000000000000000000000100000000000000000000010040000001000000008000006020000000000800240020000000000000040000140000000000000000010000480000000040400020110008802000000000400000000800000001000000008000100000000002000000080000400000400004000000000000000000000080000000000000000000000000000000000000000020000000000000000002000000200000000000000000000000004000000000004000080001000000000000000000000000000200200000000000000000000001000004000000000000000000000008000020000004000000000000200200300000000000000000000c00000080000000000000000000000000000020002000000010000000000000000008000000000002001000000080000002000010000000010000001000001000400040000000000000000000000400000000000080004000110000000000000004200100002000002000000000000000000000040000000000800000000000003000000000000000002000000000000000000000000200000000000000000000800000000000400000800000000000000000000000000080000000000008020001000000020000000080000010000080000100000000000010000000810000040000000000020000020000010010000000200200020000000000000000000000000000000000140000000000000000000402000004000000000000000000000009000000000000000000020002000000004000000000000000000000000800440000890000000000000000000000000000002008200008000000000088004000000200008000000020000000040000000001000000000000040400010000840000000000000000000020000000000001080000300020010000000000000004004200000000000000000002000400000200000000000000000850000001000000000000000100000008000400000000000100004000400000000000001000000000000210020000000108000000000000000010000402000003000000000400000100000080000000000000001000000000000100000000000000800040002000004008000001000000000000000000010028000000000000000000600000000000000000000000200000000000000000000000100000040010010001000000000000400000220000040000004000008020000000800000000000000000000000000008000800001000800000000010010000004000000020040000002000000140500000800000001000903000010204b4040000000000200000000000008000080200000028800000008004000000000000400000000000000001002000042000000c00000000000800000000000001000000080400000010000000000000021000080000020000000000000010000040200000000000000800400000000900040000000000000200000000000000000c000000000000008000008000010000000000000000000001000000002000000080100008000000000000000001400080000000000850000000000002000000110200400020000000080000000000000000000000000000200000000010000102000000004000000000000000000080000000000400000000000000000000010020000000000000000020000001000400000308000000000000000000000000000000000200a8008008000000000000800080000100080000000000000020002000000204000000000000010040002008002200400000000000000000000000000000000000004000000000008040000000000000000000000000000020000000000000000000000010000000000001000000040000000000000080004100840020040001080002080200000000000020000010000800000000400000000001000000000000000000001000000080008000400000000022001001000004400300000080000000000004000009002000000000020000000100000000000000010000000001301800000000000000040000008000000000011000000000000000000100010000000200400000000000480000100102010000200010440000000000000000001090001000000080000024000002000004000400000010000000000000010040002000000000000000001000000000000005001000000800800000200000004000000000000000002000000000000800100000000000000000400000000000000280000000000000000002000080000008000000200000000080050000000000000001010000200000000010008000040000802002000000010000000000002800000000001000000000800000002000024080001008000001000000000000000000a000200400000020000000000014000000000000080000080004400000880000800000000000000000000000000000000000080010000100010000000001000000000000000000000000000000800000000200101000200000008000000000002000008000010000020000000001000000000100200000000000400000000080080000001010200000000600000040000200000010022008000009000000400000000100000010000800400000000000082000000000000000000000004200000000020200000000000000240000002000020000000000040000000000000000000000000010000000000000000004000000000000000000000000004002000000000800000800000000000008001000000000000080040208001000001000000044100000000000900020000008020000000000000000000800000000000000000410000020000100000000000000000000010000000000800000001000001000000000020040020010000002000000000000000000000000000020000000000000000000002000000000000001400800000000000100000000000000004000000000000000000100000000002000008000000000000020080004000000000000001000088000000000000200000004001040800002000000000000000000000000000000000000000001082000000400000009000001000001000008200a0808000000400006000000000004000000000000000000020000000000000000000480000000024080004000400010020400000000000000000000000000000000000000000000000000080001000000010000000000800000000002000062000000000000000000000000000000400900000000010040102000000004022000001000000000000020020000000000000000800400008000a4000200008000000000000001000000000000004040000801400800400000400000100200000004100000000000040000000004000000010000000000000000000000000040500080000080800200000000010000000000000100000000000000200001040000803400000000000421022000002108200000020000000000000002080000000000000000000000000000400118b000201000000000000012000000000020000800080000001400020000100000020040008000000000000500004000040100000008a00400000008002800000000200580000000000000000042010020000040100000004008000000000010040000004002000100000000000020060000000000000004000220480020000200000400000000088000000080000000800040400000000040000000004014000000080004000000000000010020020000002000020080000002020091000000000010000000000040020000200000000000004000000000000000000000000088000000080000000000000000000000100000000010800040000800004000000000040010004000020002000000000000400800009400000000000040000000030001400010000000000000040100000003008010000000400000000100040600000000000820800000008000100000410000000000000000000000000000000002010002000000000040400800020008040000000200000000000000100004000000000004004002000000000010000000000080020000800008000000000040044002000000001000008000000000001000000400400010102001002000000100a000000000000000003000000080000000000001020000000000000000000000000000000010000200000020000000000000000000000000108000020001000000008000080000000020200080000004000000000000000000080000200020000000040000000002000004000000000000010028000000000000808002000008008080000810000000000000000000010000000000000044000080018048010000002004006000102000000000000088000020000001000000200100000000020000000000000000000800004000008000000a000080000400030002100200000000000460000000100180000000010040004020000081008800800200000000000000000000010008000020000000000000000000080400000000000000000004200000004410000020000010000000000002000000000000800004000020000000000000000000402000000002100080000000120400000400100001401202000000600002000800008000000000000000000000000000000008000000000000000000200400000000001000000000000000000000000000004000000000090000010000004c00000000010000010800800000000000000000000080000100040000000000000010100000000884000000000000000020001000080000000006000200000080000040000000200800000008040010000000000000201000000000000004010000000000800000080004000008004040000000000000200800000000020000102040000000000000020002000000010200000800000000000800000008000040000400002028100000000000000000020000000820000000000000008002000000000000000004000000400000080000000000000011800400001000000000000000000000000880000000000080000800020020008000002002000000008000000000000114000100000000000000000000200000000080000008000000020020008000080000200020400200028006080040001800000200100200000000000000000080004000000000400200000800000000000000000008000000008800400000040000000000100000000000000400000000000080080000400000040000021000200001000200000000400000000000012040000000800000100000000c40020080000000012001000003002000104000044000000000000100001000000000000011001000000000000084001000000004200000000050240000000000002000000000005000000000000000000020001004008800000000000000000000000040000000000000000000000000000000000040000010008004002880000200002000000000400000020000000000040000800400008000000000120180000008000008010000000000000000200001200000004002200801000008000100080000200020000000001010000008000042220000000808008000000006001004001000400000000000000000000000000002000000008000002000800400000049008000200001000000000000000020400000000000010000000001000004000000040000010040000004002808000000002040100000a00000000000042000000000800500000000000010000000400000000004001020001041000000000c082000000000010008000004102000000000000000000000004000000028000000c0042000000000000000000000080000110000800000200010200400000000000000000000400080000000000000001000000002008000000000000020000010100004000000000008004000000000000000000000802000020000108000000000010820000000000004000000000000000200020000000208000000002000004200000000000000004000200004000210000080000400040004004000008200040000000002802000000000000000020800202100000000000800000000002100000c000000000840000800000000000004000000000000000002200000080000000000060000000000000080000000000010000000000008000000000000000000000002000000000800000000002008000000800000000000000000000000000000011004000001000000000000000010000000000008000004000000000404000000000000000000000008000600200000000000000400000001000008000000000000000000060100000000208000000000000000000000000000020000000000000000000008000000000000000210000400800002010000000000000001200000020100004000004020000000000000000000002200000400000800000000004002010000800400400000004040000000000000000000000000004104100000000000000000000000420000600000000480000000000010000080800800100800000100080000020000000000001100000000000000008010000000000000000040020000000000100000000000060100080004000802000000000000000040008000000010000000002000001000000000000000002020000008400300000000000000000200002000010001000000040008000040000000000000000000400000100200000000000500000000000080034000000000000080048004c0081100000008000008000000000000040081004000000000000000001920000008000000040000000000080004400000000000040000001001200000000000880000000000000080000000008008000000024000000810000040000002000010000000400a20010024001040000000010000080000002000004000000000000080000208000400000000000801000000000100000000200020000000001800114000400000200410000000000082202000000000000200200000000000000000000100000000010000400000000004080000100000000001000400000000000080800040000800000000001000020000000000040001000000090000000000000002000600000000000021020084000010002000800000000000082000204010380000000000000c020000020009800010000000000801040400010000008001002000580000200000000204000000000000000000000000000000004c00000081000110000000001000400080201000000000002000080000000000000020000000100016000000000040000001000000a0010000000c0000100000004001000880000090000110201400000000040004000020000010400000080000000a00030200000000a0000000000000680000200000050000000400040000080000000000001000000000004000002000200000000000004000040000000000000040000000000000004000000000000000040100000020010000800010000000000400020008000000008000000000004002000000000000000800000000000000020400010004002000000000010000000000022000200002000200000000000100000000200000000400000000080000400000000000006000000000010000000000080008000000000040000000000000000800004000000010000000002001000000000000001000000000100000000000618000800000000080100000000000000000040000000800080800000040000000020000000000002000001000002200000000000240000000002000100010001000020000040000000008008000000010000000000000000000000000400000000000400200820040000004000000000000000810010180000000000000400000000400000000000002000008004000800000080000000000040080000000000000000000000000000080010000000000000000022000040004000000000140000000000020000008000100000000220000000000004000000010020000000000008000000090000000000100000000000802000000000000001040000200000000000000002000000000060010001000000000000004010000000000800002008000000020000000001000000000000000010000000000000000080000000400400000040000000000090000000000002012000800040000800020000100000000000000400000000000000000000000220004000000000000000000100020000080000020000000000000001000002000090000800008000000800001000000000000000001010100210000084100000000000000000000000000000200040000008000000008000420000000020040000000004000040080020100800000000000040008004000101000000000000000000000200000000000100000000c0000000000040400000000000002000000000000000210050000000000000000004000080002010000010000000000082000000000200400000000000020002000000a00002004000000008000840200000200000040020000000001000400000810004000000000000800100000009013000000000020040004000000000001000000400000000400000000000000000000000000000000000008080000000050040000000000080000000000800000001020080000000040040000000080100000000200020108000001000204000001008000000200000000000082000001000000000000000000000000000000080000000000000000020001000800004000000002000000010000500000000114000420001020000000000000000000000000000008800000100000022000000000004000010000000000000800000000000004040002000440020000000200000000000001003000000000000200020000000080000008008000000e000210000400020001400000200040000000020000008000800000000000000000000200010208000000000000800000000004102000020000004000000020200800004000000000200010000200004002000020000020000040000000100080040000000018000000000002000000000000008000000000009000000080000000400000000005000004000000000000000008000004100000100080010000000800002001000000000000000080400000000000000000001000000000000000000001010008201000000000080000040000000000000000200000000000400000000000000000000000020000000000004000008000000000000000800000000000000000002000000000240000018002000002100000000000000000040400000000009000010000800810808080010480000000010040200000200400040000000800100000000100000002000800000420000000000000080000000000001480030008204000200000000000040100000000020001000020000000000200000202400000000000000000004000200004082080000008000004000000000800100800000000000022000100002002008004400008001100080001000000400000000000000000000800280000020008000408080002000201000200000024000040000000000040002002000000101000000000020008800040806000000000000040000000100200000008000000000000000802000000000000000000040000000100100000002000000400800040400080000030005000000000000200000800020000000200004010000000000800000000080200000900000000000000000800020000000400000800410000000000801000080004000200000000c000008000000010010000080002000000000200000800000040120000000000000000000000000000004000000000000010000000012000000000000200000200000000000400011000000004000200080008200000000001100000000000000401020040000080080100000000000000020000040084000080001400000014000000002000400000000000400000000000200000040000000000008010000200000020000080000000010000000000041201000000000000800008000000000000000000000000208000000080004008000800020020000000000000000000000000800004000000000000810000000041012000000080000000024080000000000110420000020000010000004000100000000000448000001000000000000000000000000004002040020000882020000000000000000000204000000100004000000040000000000040010200000000100000000000020000000000000001000088000000000000004000000000000000008000000000000000000000000200000000001000000044010000010020000020800000040000000000c08001200000000010000000000800002000000800001010000000000000008000000000000000000000000000040000000000000010000000000100000020000000000000000000080400000000000800000000000000002010400000000000010000002000000400000000008000004000000100000000000000080608000000010200020000000000004204020000200002011000000002200880000000000800004040404100800000000005000008002000000400020000204008004801000200040800200000000000000000000c06000000000800200008400010000000081000100000000284800000000000200000800000000000000400000800400000000900040000000000140500000000000020000000800000000100000000000008004000000080000000000001304000000000040200080000000000000200001000000068020400000000400000020008008000000000010001000000000000000010000000000000048001000000008000020000000000000000000000000000000000000000000000000000000102040040000000010000000100004010000000001000000000000008000000000000200400012002000000000210000000000000000000004000000000000014440000001202000000400804000000000010800000020040002000000040000010000800040001000000000000044000000042020008000200000000080020000000000000000004000002004080000000008000020000001000020000000000200000040002005002000040000000008000004000209000000040008000000c00008000040000002000004000000000000000000000048020000400400000000020001000004000004200000000000040000000000280000080004000000002002011000000000000401000000000000100000000002000002000000000100000000000000000000000000000000000000400000000000000000002000000000000000000000000000000000000100000200000000080020000000000000000010000405000800000020000001000000001000000000020000000004000001004400000000800000001000000000000100080000008000000000000000000000480000000000000080002000000000000000000008000000000100000000000000000000200000000100200200000000000008000000000400000000000000000000000400000000008002000000808010000000000000048000000040000000000010000000100010000000000000000000400000200000080100100000000000000080804000040000380001000048040000800000000000000000000000000000080012000041000000000000100880000000860000000000000000000004020000000000000280020000000000000000000000000000000400000000020040000000000400000000000080000000000000000002080000000000020100000400000080808000000010000022400000000000000120200800000000000000000000000001000000028200000020000010810000200000110040000000000008000000000000000002010e00000100001040080200000028000000002000080000000000001000000000000000000000080000000040002000000600000200000020000000000002000000080000000000000000000000000000100000200000000400000000000080400000000000000200000000000000000000000000000000000000000000208004002000080240000000000000000414000000000082004810000810000000000000000000850000000000000000000000000040000200880000000000100800000800040000800000000000000008000000000000000000000000000000000000000000000001000000040000000000000000000000904000000082001004000000000800080000004002008000000000400011000020000000000000004000400000000010000000000002200000008100000000410020000000000004000000000040010000001100000000001000400100000408080010000001010000000020000002000000080000000000000000000000000000000000000000010000000000000040100000000028010000000000000001002000000000040008000200002001000000000000000000000000000004000100000000006008100000000800000401200002000000800000010000000000008000000000000000000000001000000800000400000400000001004000000081200000000000000100000000000010000000000800000020000000000000110000000400000000000000000000010000000002000000000000002000004000000000000100002000000008000022000000000000000000000000020000000000100001804000400000004000000000040800000005000000000000000000040000000200000000000080a000000000001020400000400000002000000000000000000008000010020000000000000100100000000000000000000800000200000000000000000000002000000000000003000002020100000000000000000000000000200000000000040000000000204000008000010000000000000200000000010000004000000000001020000008000000000040100000000600000020000000000020000000004000000000082004020000000400000080002000020010000000020000000400000000000020000000000000000000000800014200000002000000c2040002000000600000000000400000088000800200000000000000a000420000101000080000000000001000000000000000000200000040000001000000000002010821000000a0000000000000200804400000040000004001000040000000000000000800000001000000400008000000001800000000018200080000000020001000a000008000081000000000000080000040000004004000002008000200000000000000000000000000004000200001000000020000000000000000008040000000040020001200000000004200100000000000000000100000000800000240000100000000000002008000004000008000000000041000000000100000000000000c001000000000c00000010020000010000000000800000010000802000000000000002000000000040000000000000100040100000800000000020404000000000008020000200000000404008000000800000000000000200000000008040800081000000102000000440000000000010000020000000001000200000000008200c000000000000000000000000008000000000200001000000000000004010000000200804001008800000000000000000000000000000810000000000000000101000088000800001000001002000100000000000000000000000000002010000000000000000000000000080001000040000200000000000041000000040000010400000000000000100000010008080080040000000000000010000000000000000000080044020000000000400000000a002000200000000000000000000000000000400000000004000000008000000000000000000004000000041000000400000000000000100000001000000200002080000200000000408001000000000002000000000000000000000000401000101000000100000401000000020480200000008002000000080000000000800000000100002000000040880400000200010000000000000000000000000004800480000400000080000000000008000000000000028000800000004040000000000000000000000000800000000000040000000400080000000001400000400000200000000000000000000002000000000000000000000000000000000000000000100008000000068000004000000000008000000000000002000000000000001000000048000008800000800000100000000000000008000000000000800000000000102002000000000400000000000000000080000000000000001208020080000800000000200000000010061000000000008000400000000100010000000010400004000000800000000008000000000000000000000000000000000000020010000000044000000000000542000000000000100000000020000000000000000000000200000000000000004000000008000000000000000000000000000000800000000000000001000000000000014000000000010008000000000400080000000810000804000000000002800000000000400000000000010080000000010000008000c00200000000000040000000000000200000020000008000002000000010000000000000000184000100000000000100002000000400020000000000000000100020000000000000000000000000000800000000040000000004000000000000040000081000000000000000000004000000000010000040020000000000000000400020000001000000000000000000000000000040002000000220000000040000000000000000004000020040000000000000400000000108000000000000000008800020000002000000800080020010000000000000080000002000040100000000004000000000000000000000048000010000080000001000040008010000000000000000000000000c10100080000000000000000080200000000000000000000000000100880040000200010000000000000000000000004100000010000000000800000000204000200000400000000000001000402000000000040000000000000240000000000000000000000000000000000080000000000000000010000000000000000000000000000000080000400000000400410000000008000000002000c080000000020000000000000a00200800000881000004000002002010000000000000000000000020608008000000001600002000008200000008000000000001000000000840000001000080010110000010010102200100000010000000000000000020000000002000000000402000000000000000008010000010001000000000040000000000000000008000000002000040800000000000000000120000000000000001000000000000801000000000000104020000000000801000000010000000010000000000800000000000080000000000000000000000022610000800001000000000008000040800000000080000000010100001000000000000104000008000000880000000000001000000000004000000000008000000000024000000000000010004010000002000002000100800018200010000000000100400004000200000004400000000008000000000402080020000000000048000002001000002200200830000080800000000200110000008000020040020000000088020000020010000000004000001000000401000000000000000010000000000000000002000100000040800004000004002002000000100400010000400000020000040000800000000000020000000000080000000000000000000000001002100400080004020001000000000000200010200000000000400000080000000000000800000000020000000000000010000004000200000000400000a0008000400410000040100000000040040000000000000000000000000000000220000000000008800000100008500080100000104000000010002840000100000000000000000000000000020000000000000000010000000000000080001000000200000000000810000001000000450000000010008000000000140000000000100200000000000000000000000000008040000001004020000080000214000000800000000100000000000000080000000100001000000000000804000000000400000200000000000040000200000000000020000880006000000000000000000000000000000000100020800001a00400000000000080000010000800000000201000000000200000000008010002008000002000000000100000000000000000020104000000005000400000000080080000000000000080000000000000041400000000800000010200002800000000500602100000000000000000000000110000000000000000000000000000000000000200002000000000000000000000000008000000000000004000000040004011002000000004805001000000000810100010000400000002200000080000000a004002000001000000000000000004000000000000010000000000005400000000000804000080800002c0000000000000000000800000000000000000101000020000040000000000000900000000000020000000000000010000800000000000002006000000000400000040000000000001100000000000000000400000000040000000008000000000004090000000000000000000800201000000001040800080000000101000000000100100004000000000000000000000000000800100280000000000000000000000000000800000000000004000000000040000000000000000000008000c000000000000100000000000020000000000000008000000000000000000000000010002000000000000000000000000000000000000020000202002400000000000000000100000000000408004000000000800000001000200000000004000820000000811900080080000000000000400400000000010000820000010010000000020000000000000600001004000001000000000020010000000000000000000000a000008000000000001000400008000002001000000040000400220000010800000010080000000000400200000000000010000800000000000000000000000040000000000080100002000004020400000000000481002000000000000400000000000000200200040000008400000004010004000008114000000000004000000000000000000000020400000000408100000000080000000000000000000800400000000040000000000000000000000080000040080008040000000000020002008000000000000000000014200000000100000020004000000000000100000004000000000000000000040000000400000003008000009001008020000000001000400010000000000040000000000000000000004000000004000002000000000400000000000000000000000000000000000100000008001004000040800014010000002000800000080000220000220000000000040000000000400400000000000000000000000000000000080000000000000000000000200040000000000a0010000000010000000020000020800001000004c0020000484000004000000110000000000000000100000000000000400800000a000000000000888000050000003000800000000000000000004000004000000010000010000002000002000000000000000100080000010008000000000000000002000000000400000000002200002000100100000000800000400000100000000000000000000000004100400000000002000001000200000200000000800000000008100000008800000000000000000000001000000000000000000002200040080000000000040000000000800000000000000000000001000000000000000000000000000800000000000200000000110000000004000000140000000200000000000000000000004000001000000000000000000000010000001000001102000010401000002080000000000000000010000000080000200000000100401000000000000000000000000100008008000000000080000000000000400040000000000020800000000000000000100020000000000080024000000000000000000000000000100200000000000000000000000000000000000200450000000000080001100010000100020000000000000140003000000000002400000000000000000200080000400000000000020001000000000080404008100010000800002100000000080010000000208000000002000000004000200000100000020000800000000000000000000c00000001000000004000000000000000000000000004000000000000000000002000000000000000000000000050000000008800000000008000000000004000000005000000000004000000000000000100081000000000000000200000000010000000000400040001102000200000200000000000080302000000000020400000000000090000000600121000000000000000000010002000000000040000100000000000000004020000000000404000000800000000000000800000000000000000000000000400000102000000000000000000000000000011000000000000000000408000080000000000000200000010000040000000008400020000000000000000000011000100000000000080000000010000000030000200000300200000000000000000000000000008004004000000000002200000001100040000001000400000000000080000000000000110000000000000000000000000000000000000000000008400000000000004040000020100010000000010008000004080000400200000000200000000000240000802001080000000004080044002002000000100000108004020000000001000800000004004082002000000a004002080000040000100000000100020000040026000000000000000000000000008000000200000000000000802040000000000000020102000004000100000000000020000009000400000004000801000000080000300000000200000000204040004400000080000010010000000002000040000002000008002180100000000040400010000000080200800010020004002010004000010000000010000000400242600010000000000000000000008000000000022020000000040004029000000000080080040000000010000000001000000040000021000000000080084004000000010000400000000000000200000000000000000001000000000000000000000000000000042202002000000000000204000000000000000080000000000400400401000000000000018800020002000000000000000000000000000200208000001000800800000002100100000000800000200000000000000080000000800001000010002004000000000400a00000000040000000000000000000800000800040000400000001000400000000000001040c0001000020008000000004040080008000000040040060000000000004000000000000000000000040000000000000000000010000000000002100000000000008000000000020800000000000000000000020000010000000001000008000400a000000000000000000000000084120000000000000400000000020080000000000080000000000000000010000000000000000000000018000000040000000200000200000000020020000000000010000000800102a0000001010000080000400000000000004000000000100200000001002000000000001900000200400000000000800000000000100000010001000000008000004000401000800800000040000000000000000000000100000800200000000020000000000100000000000000000000100000000000000000000000000008000000200010000081002080000000000000040080000000100100080000000000000000000000180000000000000000000000000000000000000040000040000000000004000000000100c00000000400000040000000000000000000000000000000200400200100000040004000000000000000000010040000800000040000000000000000080000080040020004000000000000000000200020000000000000080000000000010000000000001000000400000800000204000000000000000000000000001000000000000000008000004600240010000010000000000002000000000004000000000000000000001000000000000040000000000000000800000000000000800000000000409000000000020000000000000000010002000000002000000000000000000000000000000008802000000000102000000000000000000000010024000101008000000013000008000000004000000010020800000000000000000802020004000002000090000100400000000010000004000000000000000040020080800000000000000000800000100000000000000002001000000001400000000000000000040300010000004024000020000000101000000000000080000000100000000020800000000042008008000000000000000000000020000000000000000500000000000001800000201004200000000080020000100003000010000000000020400000000002004000004000000000000000000004000004000000000000010080010000001002040000000000808020000000001000000000000000000000000080008000000000000410000000210001000000000020200008800000000000000000200000010000040000010000000000010800002000500000000020000000000000000000100000000000000000000000000000000002400000400020000000000200000000000008000000000000040040080000002000000000000000000800002000100000000400000002000040000000000000108020000048028000000040000800001080002000000080040000000004020000400200010200000000080000002000201000000080000000000000000000000000000000000000800000000000000000000000204800010000000000000004040000200800000000040001000000000000000001000040100004004000000000000000000000000000000000000000000000000804002000000000000000000000000000000000000000000002080000400000080000021000000000000200400000020000190000000000000080000000000000000000000000000000000001000408400000000400020100000004204000000020000000000000400000020002000000000000000000000000000080000080000000000000000000002000004000000000020000000000000002400400800000000040000000008088000000000000002000400000100000200000000000000001008002001800000100000000000200000080000000880200200009181808040020010002000000000000400048000000020000001800000001000000010010000000000040000000000208000000000000000002000000000000000080040000000080000000000000000800000000000000000000200000002100000000000000040000000000000000004000000000040000000000040204008000000002040000000001600000000000000000000040000000000000002000000002800802000000000000000000000000000001000000000000002000000000200000000000000000000020000000000000000000000000000010000000008080000000000000000400000000000000000004000800000002000040088020420001000080020000000000800001000840000000000800000000000004041000000000110000040420080000002101000008000001210200000000000000020004001001004020000000140000000000048000000000000000000000002000080000230008020000001041004000000008000010000000000000000000000410000000008000048000000000888000000000008000000000000000000000000000000010000000000000800000000200a00000000002000000008040000000000800000100000000000000000000000000004000000080000000000050010000000000209000000040000000000000900000000000001000200000000200000020000000000000000480000000000002000010000000000100000000000000000200000000000000000000120000000000803000000000000000000000200002000000800010000080004400000000090100000000004020200800000000000000000100000000200000000000000800000001000100000000a1000000024100000008000000000000000000000422080000040110010000000000000002400002000000004000000000000000002000001000000000008000000000100000000000040000000000000001000000000000004000040000000800100000400000208020084000000000000010400000000000000000100000000004000010000000000020000000000000140020008000088000000000002000000000000008000000000001000100010000000001000000080000004000008000a0000000000000000002000800000000000802800000000000400000000120000000000800000000000000000000000000000004000004000040000000000100000000000000000000000000000000000000002000000000000008100000000001000000180200004000010200000040000000000000000020800000000000000800000049000102c0010040000000000000000000002000000000000800000002000100000000018800003000001000000110001040000000000000000044000000000000000400000200000000000000200002000080020000000000400000000000000000000010040020000010000000000200020000000000000000000000000000000000001000008400014020000020000000000004001000800000000000100000000000000002000000028000008000000000001000000000000000000000400000020000080010008004000000000000000000000000000000000000000000000000000000000000000000110400040000000000000000000000202000020000000000100000001000000000800000040000100028000000000004000000000000000000100000008000020000000000200000000040000020000000100040000084002004100010202000010080040000002000008820001000000000000000004000020002000000001000000208000000000000000000400400000800000000000080010000001040020010000000004000000000000022000030080000000000000400000000000800000080020000000000000800008000000000000020000000008204400000000000001000000800000200012000000000800000000000000000400000200100000000000400000100000000100000200020000000400040001000000400000401200000000004200800104000000101000008000000420000000020000000000000000200000000000000000000000000000000000010010000000000420001000001000000000000200000040000000000000000080204080800000204000000000000000000000000002000018000800440000000000080100000000000020004041000000000000040000c20000000000001010208000000200000000000008000000800041002000000400000040000800000000000040000000001000200000800000000000000000000000008002000000000000000000800100004000002000400000001400480000000100000040100004000000000400050080080080000000800200000010002000800000000400100010200000000000040000000000000100002000000000000000000000008000000004000020000000000004000000000000000000001000000000040004000408000000000000000000200800000000008080000000000000000000000000000000200000000000001000000002000208000000020040400000000000000000000001000000000001000000000000000000002000000000800001200040000000200000000801900200000002002000200080408000000000000000000000000000000020002140004000001000000000000000000400000000000000020080000000000000010800000080004000000000000000800400000000000001000000000a40000000000000000000000280840080000000000012000000000000000020000000000004000000041200805000008100000021000028000000000000000000800080000000000000000000000000000000000000000000080002000000080000000000001000002000400000000000000000000000000000000002040000004000040300008000100000001001000000000000000000000000040000000200000400000000000000000000900000000000000000000000000000000010000008010000820000000020000000000100080000020000000000000000000010000010000000040000050000000000009000000000100000000000000008000000000000000008000800000000021000140000004002000000000000000000000000000000040002002000000200000000000000000000000004110008000c000000000000000081000000200000000000060000000008000000000000004004000901000a14000000001000800000000000000208000000000020002000030010800000080400002080000000000001400000000000000000000200001000008400000000000200000000000000000000000008000402400008000000200000000000000800004000000101000000000000080000000000000200000000000000000000000000000800000000000002000000000000400000000000100040408000000000000000001000200000000000000000000400090008001000000810000000040220000000004000000000000000000000100000000000000000000000000000000200000000020000000000020000040004000000000000080000000000004000010010000000000200000200000000000080000000000080001002000800000000000000004000000000000002200000000000000000001000001000000004000250000000800040000000004000000000000000000000000100000000000000000000000100400800000000000000000000000000820000100000200028004000200400000000200020008000000400000000400090000000018020028000000040000200000088000040000000000010001010100000000000000002000000020000050000000000000100000000800020000100002000000000000400000800800100220000000030000000000100104400000000000000040000008000008010800000000000800080000000000000000000000000000000000000000000000000008000040000400000000102400000100020000020000084000000000001020000000000000000000000000004000022080000008020008000000000080000000000000000800000002040000000000028002010000001000000000000000000000000280000020000000000000000000100000000008000089000042000000000210000000040000000022200000800000800000000000000002000000000000000000000080100020000000000000000002000000001000008100040004040000000000800005000000080000000000000040040020010010000008000100400000100000080000000000000000000002000000000000000100100000000000000000000020000000000000000010000000000080084000000004000000000000010000008000000000002000a000000000000000000000000000000000000000000000401000000000800000300000002008000000000000000000000002000000810400004100082800000400000c000000000000000080000000000000000100000000000000000000000000000000080000000080800000000000080000000000000200000001000040000000200000200000080000000008008000008020000000010000000000000020040010000001200000000800084000140000000000010008000004000000000000000828000000000002000000000000400000400000300000000000080000000000000000000400000000081000020000000000020000000040000002000000400001000000000040000010020000100a10040000020100008000400000080004000000000000000200000000000004000400000000000000000008802000000000000001000802000000000000000000000020000000000000000000000200000001002000000000900010200008002000000000000010001000000000000080900000000000000040000000000000100000000000000100800010000080080000000000200000000800040000000000000000000000001000000000000400000000000000800000400000000001000800080000100080040000000002000000040000400000600800010002001010080000000000000001000800000080000000000100000000000000608000000010080020000000000804000004000000000000000000200000000000000000000004000000000020000000020010000000000000000000080000000004000800800000000000010200000000010000000000000008000800200000000000000000000002400000040000040010000000001000000100400040000000000000010000000000002080000000000000000040000000000000000012400000000000000000400200008000000000400000000404000000080000000000020800000002000000000000002000200002011200000000000100000020080000000000000000000000020000000008000020000000020000000000004000000100000000000000000000000000010000000000000040000004000008000404000000000000000000000270020000000000000000000000000020000080000000000008000000000000000000410000000400000000000000000000804000004000000000000010000000000002400000001000000008000020000080001000000000000000020080800000000000002014000040000000008400040000000000000000000000008800800020002200008000000208000000020041000200000000001000000000000000000000000000004004000000000008000000000000400000000000000020000000040000104080008000000000000000000000200400000000420010000202100000800000000000000000010000000000000000022000402000000010080000000800000000000001000000000000100000000200000000004002800000402240100080000000000000000000002000000000000000000000002000000000000000000100800000000000000000001080000000000000000000000000000000040410010000000201000000200000200030000000000000000090000001000000200000100000040000200c0000000000028000000001000000000000018000200000002000010000004008000000100041100000000000000008004000002000000000000012000000001000088000000000001002080400000000010000000000002000000004000000000000400400100000200100000000000920000100204100000000080000000000000004000101000020000000000000000800000140000040000000000000100000000460020000000100108020000040000080000000000008100004000000100400000000000000000800000000000000000000000000400080000000000000000000002004001000000000000040000800100800000000800800000000000000000040020000000100002022000200000000000000800000000002000000000000000001082000000000000200000800000040000000000800040002000004000000000044000000009000000000000008000004000000080000280200000000000000000010000400000000000000000000000000008000000040101000000020002011800000000000000008000000000000000200000000000000010010002002000000000000090001000000001000100000000000000400080000000084100000000000020000000000800000000000000000040000000004000000010000001800000000001001000000001000010241000000000400000100000200100400000000000000000000000800000040000040008000000000000000000000000000000000000000800002000000002000008000000000000040000004000000000000802000000402000000000004010000000000000000000000000000000080008000200000000100000a000000002081004000000000020020000000000000000000000000000000000000000000000000000000000000000000220000000000020000001000800800000800000000000000400004000000010000000000008200000200000000002000002008000e00000008000000080000000000200800020000000000000000000020000020000000020000000001100000200000000000000000000000000041000100000000800000000000000000000010401000008000000800000000010000000008000000000012000200800000200000004000000008004000000000000000000000401000100200000004000400000000800280000000000040000080000000000000004002000010100000000000000000000002000000080000000180010000000000000000001000000008000000000000002002000000000400000000008060000000000000000000000008000000100000000200000000000000000008000000000001000000000000000000000020000020000000000000000008000003000000000004000000000000060040000000000040000000000080000080000000000000000008000000000000060000800800000200000000040400000000060000004000020400000010020080002002000000000800000104040200000000000002000000002000000040000000001000008008000000000008000000001000000400020004000000400000c4100400000000000001000000008000200000000000000000800800008000001000000000080000082004400000000020010100000400012000800001020000400000210800000000024081000000080000000080000200000000000040200800000090000800000008000084000000100000005000400000000000000000028000040040000020180000000004000420000000000000000400000000000000000000000000010208010000400000000000200008000000000002008000000000008000480000000000000000000000000c0000000010040000040004000200004000000002400010000000000002000008000001000000000000020000020000010080000000000000100000040001000000000000000000800000000000000000060020000000200090000000202000004400000002020000008004000000041400000100c000000080004000000000000800000000008020000010000000080000000000010000000000000000000000800000000000080000000001000008000000000000400000000000000000000000400020000001000000000000002000000000000010000000000000000010360000000800000000042002200010000000400000000000000000020000000000000000800000004000000000000080800000000000000000000100100000000000010000000000100000800200000000000400000000004080008000000000200000000080040000040000600000000880040000008000000000000000001000000800000000010000100000400000000041001000000000000200420000000040002000000000000000000000440000000000000000000000002400000080000000000002000000000000004002000000000000040000000000000002010000000000000210140000020000000000000000400800000000000000000000000000000000000000000000000000000000100000000000000000008000000000000400000000002000000000020000000000200800088a000000000000000100002000000040008000000000000000040000000000000000000000000000000001020000000000000080200000020010000000000000000000000000000000000800008000020000000002008000000000000000000000000000000000080000000001000200000000000002000000000410000000010000000000008000000000008000000000010008000000000000008a080100000000000200000000000040000080000000140000000000000000a000000000000000000000010000000004000408000000000000000000000000000000000000000000000000000000140000000000000000001000000000000000000200000024008010000100000000000000000000000000000000800000000000000004000000002220010000000000002001040000000200800000000000000000000000004000000020000000820000000000000000000000000080000c4000000000000000008000000000000400a000000000000420000020020000004000000000000000000004100000000000000000000000000000000c0000000000000000000800000000000000000000000020000010200000000000000000000100020000000008000004000002802000000400001000000000000000000000000000104100100000000000000000000000040000400000040000000000000000000082000000000000201000000000240000800004400000000000000000000440000100000000000020000000008080000000800020000000000000002100000000010000200000000000010080000000000000000000000000000000000000000020000000000000000000000000000400000000000001000000a0000020000000000000000000000000000000041708008000000044000000000004000000000400000022000000040000000000000000000000080000020080000020000040000000000000000000000000000000000000020000000002000000000200000000040000000000800000000000000000200002020040000000000000000400080000000000000000000000000000000000020000000010000082000001000010000000000000000000040000100000040000000000000400400002000480000104000000002000001800000000100000010000000000028000800000000000000000000000020000120000000000000002020000008400000000000001280000000010a00100008000840000002200008000000810000001000000000400000000000001000040000002000000000800000000000000000000000000000000000000020000000000000080000000000010000a00000000000080000000000002000022000000002000000000000000000000001000000100000000000000000002000000000000002000040000008000200020000001000004000000000000010000002000000000000040018000000000000800000000000800000000000800400000001000000000000008000000000000010000804000102000000000208200800000000480402004000000000c00000100080000000000000000000200001000400000000040400040400008000200003800000000000200000100002000000000000000000100000000000001400000000800004004000000000800080000000000410000200081008100000800000010040100400000000080000000000002100000000000080000400400100200080000000048000600000000000000100000000008020000000000008010400880001000000000000000000041000001400000000020000000000400000000000800000008100040000800000000000202000801001200400000008008000000000000000000000000000000000000001000002000000000000000000000000000000000200000000000000000001000000000000000080000000000000000000000800000000200400400000400000000000000000000200000400000040000004000100000000000000400000200000080020000001000000000008000200000000000000000000008000000008000040000000000000000000000000000000008010000000001000000000000000000000400000000000000000000210300000080000000000208018020000000000040000010000000000000010000000000002000000000004000000002000008000000002080000000000000004001000000000000804003000000000800000001000000000000004000000000000800000020000040000002000000000000000100400000000000000004010000000000000020000800000000000000000000000008000000002000000000000008000000000001000000000000100008000000000000000000001000000000000000000000000800000000000000044000000220000000000000000000012000008000000000000001200000010000000000020000000000000000000000000010000000000a120000000000000000000000000000000000200000000000000000400000000008010000800200000000000000000000000000080000000000000008000040000001004400000018000008c00000000040000020002008100000020000024000000480002000000012004080000000400080400000000000000000000000000000000100000000000000020000000000004000800000800000000000000800000002804010000000020000004000000000000000000020000000000800000000000000002000000000102401000000000000200080000000400000000000001001004000000200000000080000200200040000840000000200200000200008000000000000001000000000000000000200000000000100000000000000400100000000080400000200200004000000022600020000000000000000000040000000000000100000000000000000000004000000001000000001000000000200100008000000000000004002000108000200000000000080000800010000000001000000000000010000800200
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1286078463 4 lowWeights highWeights (1285554176+i) || R86RankSplit.branch 1286078463 5 lowWeights highWeights (1285554176+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
