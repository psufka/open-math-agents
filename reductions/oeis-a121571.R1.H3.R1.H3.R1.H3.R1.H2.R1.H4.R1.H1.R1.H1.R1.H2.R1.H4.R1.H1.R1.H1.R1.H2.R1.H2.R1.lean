import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x200000001200020000000000000084000000000010810000020040002210200000800000000000002002208000000400004080001000000000000080000200000440400000000040000000800002000000200010008040010400001000220600200000000800800000000100100000008000020000000028000080008004800010002000000200000000020010000000080000000000400002000000200010100000000004000000000000040000000c000000001000000204000000000000000001010080000001000000018000000000000000000000000000000000000100040000000000000901000004000020000000000000000800000000008000000000000000000000010000000020000000200000000000000000000000008040020200020000101000000000000200000000000000000000000000000000000800000000000040008008400000000000000800000040000000000000004000004000020000000000001090000084000010000000000000081000000106108000000000000000000000000220000608000000000000000010000000000000000000080004220000040000000080000004200200800000000060000000010000002000202000000008000200000801000004000000000000000001000000010000000040000020002000000000082000100028000009080000000001800004022001000080000080020000000010004000000000000010000100003002042022001008000010021801004000040082000400008000400000000000300000000100000010000080000000001000000000000200020000000000a2004000000000000000000000000000000000020000001000800000000004000020000001800000000000000400200000000080000000008000000800200000000000000010008000000008000200080000000000000000000000040000000000000000840400000000000000040000000000000000000000000800000000100004004000010000000001000000000000000000000000000002000002000000c0000020005800000000008000000000000000000080020001000008020000008080000000000000020000000100000000401000060300000210000000000000000000000000000000000000000000000040008020008000000000001020000000000005000000000008000028000000040400000000000010004004000000100000000000104020000840000014000000001006004000000000000000000000200000010000801000000040000400420008001000000000000110002000008840000008418400001001800000000000000000000200000100002003000000004000000000000840000000000002000000040000080100000000000280000000000040000000000000000020000000000000002000000000800000000000000000000020000000200000008000000400002000001000100000080600000000000000002000000000000000000000002000000000000000000000000000000000004200000000040060000000000008000000000048000000103800001000000000000000000000400042000010000004000000000000400000000000005000010000000a00000000000000000000000000000082000880000000000000000130000000400000003000000000000810000020400000400200001000000000400200000000000002000010008000000200001030080100040204000001008000000080000000010000000600000000000000800000000000000000000000200000280090001000102002000000000410004000000080000014000000000000400000000000080000000000000000000200000000000000000800040000410000000000000840000000000020000000000100000000082008004008000000000000020000000000004000000008080000000000000200008000000040000000014000000410000000000080000000204000000000000800200000000000400000000000000000002000801100080000000000000000000030002040000400000000000000000041000000000000000000000000120000400000000000000120800004000080000040000000000000000008200000000000000001040000188100000004000020000000000810000000000002008000000000000000000004004400000100000880080001000000008800004110000c004000000020000040000800080104040022010000200000400300000000080000001100000000000000000000000000000100008012000000400800000000080100080010000000000000000000008000000000080000000200000000000000001001000040001000400800100000020a0000000080000240000000010000002080000888000000000400210000000000040000001000000000400000000000800000002000000000000000000000000008000000000000004000000044100002000000000000000000000000000001801100000000c2000020000000800100000000000200001080000020000020000000441002400022080324000000021030800800000000000000880800020000008800000000003000000000008000000001000020002040000004000002140000000000020000100000010000088080000000000000000001020000000000000010000020000000000000000000010004020000008004012000000020000000000000000000000080000082000000000100200000000010200010000000000000000000000040000880000000000010000000000000180000000000020000000002000040000800000000040000000000000000024000010000000050000100000000020004002000000000040400000002000000000000008000000800001020000000000000020201000000000000000000400008000000082000120040000000000000000000000000000000000000050000000100000000400000008800000000000000000000008000002008000000000000020820000000004000000000048000000004000000200000410001000000082000000000000040000000000000040100000000020000000000008000020100008000000000080000000020800400041000480000008000010000000041000000802000020000008200000000000000200100a00000000005001000000007000000012000100801000008000c040000000000c0000000000000000000040080000001400030001000000000000040000000020020000000000000000020c002000000440000100000800040000000000000000020000800400010000000000000000000000000000000600000000000080000408300000200001000800000010200100000000040000000000000000000000008000000000000100000200000020000000000000000000000000000000048000000000220000c00000000002600000004010400000000008000080000000000080000000000000200802180000000000004080000000000402020000000000000000440080000040000002000000100000100a000200001000000400000000000000000000000000000000000000001000000000002000040000208000000000008000000008280000002040000000008000010000000000020000000001000010020800010000006200000004000000200000050400000000002800000025000002000000000040400001000000200000000000000000000000000400000000801000400000000020000004000040000000000000001000000000800440000000000000000100000000000008000002240010008000000000200000000000001000000001000000000200002000000000000000014000000000000400400000000800000000400002080200000000408000021200000002000000000204080000800000000000000402000040300000000000000000c18001000020040804000000000002008000020000040000001080800428000010000001128000000000204000000008000000000000400000000000000020080200400000400000040000000000000000020001000000000000000440400000000080001800000000000040001800000000000000000000000000800002000000000008000001080000000400010000060010000000080000000000000000004000c00000000014000000000002010000000014000000000001002080000200100010000000000001000009000000000080020000010010004000000084000000602800000020200000000000000001000000000000000040040000000100100020000000400000000000080210000000000000000000000001900000800010000010120000000000000000000000000000000000000000000060024000200000000080400000080000000000000000000000000280000002008000000000018000003000281000000000002460000080000000000000000000001008000000000400020004040040004000404000000100100000000000004000008002000008002100000000800028000000000081000100000000000000000000004000000000000010198000002402000040000000000008000000000000000000000001000000000000000400000000000400000400000000000020000000000000000000000880000000000400400100000000000100801000081000000000000808000000080008010000000000000003000000000002000000000000000000000000001020000000400000000000000004000000000040000000000000000000000501000200000000000000a00020100000100000000000000000000000000000000000008090010000000000000000000000240000000019000000000008000000080800008000000000000004000000000000000001020000000000080000080040000000000000000000100810000200000800002000000002200000000000400004020800080000000000800000002000014a08200000000000040000010000000900000000000400402000000000400008080000002040000000000000000000000000002001000002000000004008220010000800000000000880000000000200001001000001000000000000000000000000102020000000000000020000000000000800000000000002480000000000400000000800000200000200000000004000000000004000800000000010000800200000000000200000000000000080000200000000000000000100000008000000000c8002000000040000000000020000008000000000000240800000000000000000000000040000000000020810000000000100004000000000000000000000000000000000000100400000002800000000008000001000001000100000000000000080000000000000000000000000040000000000000000001000082100001000000000020008080000000000000000000200000000000001000010008000000000001000000008600000020000500000000000000400000000010080000000040000000000000010000002000000000000000040000000000000004020000000000000180240000000010040000400002000000400500000050000100000000000000000000020800400000000100080008000000000004242000000000000002000800000200400000000000804000000000100010000008800003800840000001000100000010004000000000000000400800101100000000000000000000000000100000000000000000000000000080000000000000200801000000040000000000010000080000000000002080000000000000004000008000000000000000000000000000000000100400006000000000080000000000000001001000000000000000001000002000002000000000080080000000000000000000000200020400000000000000008000004020001000000000600000000000100000000000000401010000000084000000000020000000020010004000080000000020080000000000000000000400020080000900000008000000010000500000000004000000410020000000000000400000004202441000000000000200088010000000000000000000104000080000400080004000010804000440000000000000120010004000020000800000000200000040000000000000000002000010000000000000042000000000808211000000082004000000021000000040100004008000000000800000000082040000000000000040000000000000000040000000000000000201000000000000000083000000004080000000090000106000004028000200000000040000000000400000000000005000000001000000020400000000000022000010800000000000000000000000000800000000003002000000080000400000000000000000000000000000000000100000000000000000400000000000000000000000800000000002000000000000000000022000004000000400060000000880001010000000002100000002000000000100000020000000000000000000000000000000000000000000000000000020000082000104010000000000000000000002000000110000000000010000800020000400000600000000000000000000000000000000000004000400008040000001000000000000200000000001000005000000002000000000020008000006000081000000000010800000000000000000880020020000000000008000000000001000000401002000080401000000000080204000000010040001000000000004000000000000000000100006000100800000000000000008000a001010000000000000000000200100000008000000000000000000008000000000000000004020404100000000000000400000000000080080000000000080000000010002200000000040000000000008000000040000000000000000800000000010080004001000000000000000010000200000000001000000000000000010000000000001000002000000008000000100400042000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000200000000060000200000800102000080400020000000040000000800000800020000000000000000000000000000000000090008000108000000000000040000000020000000000000000000100000000040080000000400000004000080000000020000000000000000000000040000004000840800000008000002000a000000000000000000001000100000100004400000000000010000080000002100000000002010000000080000800000000001000000000000000001008002402000002200000040000040000010100000000000020000000002280000000000020000200002004100002000000000080000000000000004000000000040000002001040000000000004004000000000800000020000c00000400000000000000000000000000000000000000010002800800000000204000200000002800000000008104000000000000000000000000000000000000000000000000009000000000040000400000000100040000800000000000000000000000000000800002000000000000000000000000010000000200000000000000000000000008000000040000008000000000010000000000000080000000000000100000001000000000100000200800000000204000000008000600000200080008000020000000000000000000000000000000002000002000104004000000c040000000000800000040000000000000000000000400000000004000440000000000040000000000000810000000000000000900000200000000000100000000000000600000000000000000000000400000000000001004000000000200400000000000040000000200000000002000000000080001000000000040020000224000004000080000000000000008000000000000000000000000400000000001000000000040000000400020000000800000000000000000080000100000000000000000000000000200000084000000008004000000004000100200000800000000000000000000001000000000000800000020000000001000002000000000000000000000800000300400002400000000000400000000800010000000000010040000004020000010000000000020000000000000000000000000080020002040000000080002004000010000400000000002000000000000000020000000080a0000040804000000000000400000000200000000100082088000000040000020000000100000000200020000000080000400800200000000000400000000000000000000000010000200280008000000000000000004800000000000180100000000000004000028000000000000000010000000000000000000008000810000000000000100000200000001080000000008004000040000000400000000000001000001000008200001000000000000200000010000000000000000201000000000010000000000000002000000200000000800000000000100000000000001400000000000080800800100000000000000000000001400001000000000000000000080000000000010000000000000000014000000000004400804000000000000000000000000000000010000004100800108800000000000000008000000000004001800000080000000000400810000000001000000001020200500000020000000000008800000000001000000040000040000000005080000000000801200002400000040000000000000000000100000002100000000000009050000000001000004000000000000000000000000000000202000000000100000000000010001000000000000020000000000800100000000004008400020000800080000040000000000020020000024000000800000000001004000000000000020000002000000000000000000000000000000400002000080000000080000000000000010000004000000101000000000000000000000000100000000000000000000000000040001001000000000000000002008000000000000a004000020008001000000000000000008000000000000000000800009001000000000002000000000000200000800000000000000000000000800800000000000002010008040800400000000000800000100000002000000000002000008000000000800000020000080000000480002100004000600810000004040010000080018000020001002000600002800000000800030000000100000000000000800000908000000010004000000000000000000000000000080100002000000000000a00c0040000000800000001000000000000000000000000000010080040000000100200100000004000020000010000120000000000008000000400000020040a000000040000000000004000000801000000000000000100000020000000000000000000080000000000060000002000000008000000004000000000000000000000000000000401000000000000000000001000000000000000000000080001000400200000020000040800000000000100000000080000080000010000000000000000800000001000000000000020010000002000000000000000000000000000000000020021000000000008000000000000061000480000004000000000001000000004100000000080008000010000800000010000600000200000000006000000000004000004000008040004030000020000002000004000000000000000000000000000000000000000000000000000000000010400000000800400000000000000402000000084000000000000000000080000000000044000080001000000000000000100000000080040008000000000010200000040000100000000300000000000020002000040000000000000020020040080000000000000004800000144100000008000000000000000000008000200000000000000000000003000040000000000000000000040000000000040000000008000000000800000000000002000000000024400040000000080004004000010040000020180000008402000000000080400000000000000000000002080000000000000000000000000000001000008000000040000040000040000000000002001000000000200000000000000000080004000020000000000000000000000000800004000201000000000000010000000000010080040200080000000000080800000000000000400000000004000008000000000000400400010000000000120000000000810100230000000000000000402000000000000000200800000000000c0000000000000100100000000120008000010000400000000000080000000100000000000000000080000001040000080000000000000000000000000000400000400000000000000000000800040000000000000000100000000200000000000000800000000000100840000200000000100044000000000000100400000000020000010040002000000000002000000c0000000000008400080000001020000222000004000040008000000402201800000000000000000000000000000000000008000010000800000040020000000000800000000320000040000800080000000002000008000000000000000000000000000000010100008000000000000000100080000000c0000000000000000000002800000008000002000220000040c00000000000000000000402000000040000000200000000000000000080040000000008c00000220000000000000a000000000001000000000000000000004000000020000000000004010000002010000100000000000000000000000000040000800000100000040000000000000000000000000400000000000000000400204000000001000000000000200080000000000000000002020000022000000000000000004000000000040010000000044500000000000020000008001200000004000000040000000000000002000000000008008000000080001000060000000044000024000000000040000000100000000000004028000008000000800000000000000000000010000000000008000000000008000000000400000000000003000000000004a00000040000000008000000011000000000000000081000000002008004040100002000800200800000001000000000000000000000011006000000000002010800000001002010000000000000000000000000000000020000000000000000000000080040000000090000102000000000200000000000000000000010000000000000020000000800000000000000000000000200000000000000004000080088000000000000000000100000000000008000000000028006000000080000809000000000001000000088000000000000014000000000120400100000000000000080000000000000000000008104000000000080010100000000208800000000040000000000004000000000000000080000000000010000000010100002000000000004200000080000000200000000200c0000020000000000000000080000010a00000800000040000000000008000000000020000000002000000000000008000000000001000120400000000000000000000000000000000000005004001004010800000020000002000000000000002c000400100000000000000020200000020000080000000000090100000020000000000000044000000000000004000000000000000000000400000000000000000000000000000400000000008800000800000000000000000000000000000000080000000000000900000000000000000000004000000000200000001180000010000000080800000000000a0041000000004000002000000400000802210080000000004220000000000000010000000000000000800000000008000004020040020004000000004000000011000000000000208400000000000080000000000000000000000000000000100090010000000010000040002000000000000000200000000000000000000000040000048000000000000020401000002004000000000000000000001000242000000000000800000000000000000000000000400000000000000000800400200040000800000000000000000002000000100080080000000000040001000000380000000000000000000080000000010000000002001000000200200000000400800000000000000000000000800420040100080000000000100000000000000100000200000000000000000000100000000000080080000020000000220004000000040000020800000000000000040000004000014010000800000040000008002218000000800000040000000001008002000009044000008840008400401100000000000000000000001008800000000000000000000000800000000008100001100001000002000000000000004008000000000000000000000000081000000800000000008802040000000000500000004000000000010000080000000000008a004000010000000010000000000802000000000000000000000800200000000000000000000048000000000000000000002008000000000400010000002000000000000000010000000000008004000000000110000040200000040000000000c8080000000000000000000000000000000000000000000000200000000000000000000000000000800000020000000000000000000000600400000000004000100000200000000800040020000000000000000010000000000000100400001000000400000100000000000000000100000000000000000000000000000000000000000000000001000000004000010000000001200040000000000018000000000010000000000100000000000000000800000200000001000000000000002000000000000400000100000000400041000000000001080000008000000000000020080000080000000000001200020000003040010000000000200000000100200000000000020000000000080000c00000400040002000000000800400000000000002000000000000000000000110002000000100000000000020400000008000000000000000000000000000000000000040000000010200010000808400802000000000180000000002000000200000080000000000100000802000000204000600000008800040100400000000000000000000000000000000940000108028000000000000000408000040000400100000000000002000000000404000010008000010000001240002000000020000000010010000000000000000000000200000001000000400040002000002006000000000000002000800040100000010000000400000001080081000000004000000000000800000100000000000080000000000100000000000000000000000002001000080000000100000000000010004000000000000000400000110000400020000000000000000400000000011008010000000200020000000000c0001000000010008000800204000000200000001000000008000000000020000000080000000080000000000000140000000000000000000100000040000002000000000000000084000000000000000000000000000000404400000000000000800800000000000000000002000000080480000220001000000004b0040000000010000100000000000060040004200000000000210000010000002000000000000400000000000000004000100000000000000080000004000000000000040000000000000000000020000000800004000000000000800200001000000000000004000000000002000000000000000000000800000000004060020000003040000000000008004000004001000001000000002800004400000000000000000000020000800000000020000000000000000000022000000000000000000000080000000000004100100001000000000000000000400000000000000020000080000000000000002000000104000010820000004002000000000400200000000000400002000000000000000010080000000200400000010000000004000000000000000000000005000000000000000040040000000000220000000000000000200800008100000000000004080000000000800000002808000000000100008811400000400000000000080000000000000000000000000000000000000000001200080000000040002000000000c000040082000000000000000000000000010000000000000000000002000011200000008000000004001000000000000020410080400000000000001000000400000200000000000080000000040000240000000000000000800000000020100010000000400400080000000200000000000020000000000000000001000008021000000000000000000008000c0000100200000040000020000000000000000000000040050000000000000000000400800000001000200000000020008040000008000000000000020000000004104000000000008800004200000010440000000000000000800008000000400000000000000100000000000000084801000000000400020000800001000000000011200000001100200800000000000000000001000000000400000000000400000000080101000000000600400000000050080002000000000000000000001300000100000040000000000200000010000002000001000000000000000400000000000000008000000000080000200100000000000040000000000001008000000006000000000000000000002001000a00020200000000000000808000000000000000000000000140000000800000000000002000000400800000100001000200000000220000000000100080000000000010001000000020000400003000000000010000000000030000000000000000000000000000000001001000000000200001000800000200000000000000000000200000002000000000000000000008002000100010000000000000000900000000000002400000000400081080000000000000000000010000000000002000000000000000304000000000000c000200000001100000000000000000000000100000000000001800000000000000000000000000000000000000000000000000000000000042000180000008000000000000000000100000000000800000000000000220000020000000000220000000000000000000000000000000000800000000800000000000000002000018000000000000200500000000000000000000000200000004000000000000000020200008000400240004000000000100000000000000000000200080010000000000000040000008000008000000800000000000002400000000000000004000000000000400000000000000000000000000000000000080100001000000000000000000020000000000200000000000010000000010000000000000000000084000008000000000000000006002000000000008000000300000004000000000000000200108000000001000000000000004000000000000800100000120000000000000000000000402000000000000000008000000000000010000200000004048000020008008000000800000000000000000040000000000000000000002000000020400000100021000000000000000000000000000008000800000000000000020001000000000000000800000000000900000000001000000000000000000400000000080000000000000000100400000009400000200000001000000081000040002000200000000000000004440000000000000010004000000000000000000004001001008040000000000000000000000800000000000000000400000000000004000000000000112000000000002000000000200000080000200408000000000000000000000100000000040000000000200000000000000000001010000000008008400440000000000000000000000100000000000000000000000000000000000100000000000800000000000000000000010010000088000000000080000102001000000000004000000000010010000000000000000004000000080000000140000280002000000040000010000040008040000000000800000010000000080001000002000000004000000000010800080000200000000000000400000000000000000000000000040000000000000000004000400000000000000200000000000000000040002000000000000000000108000000010010004800009004000000000010000000200000000000001000000400000000100000000000000000040000000000000000000400000000000000000004404000000000040000000000000000000000000000000000810c00000000000400000000001000000008100000000080000000090002400000040000081000000000008200010000004000000008a00001060400000000200000004100000000000020000001100000000000000000000000000000800010004000004000001000000880002000000c022000001040026401a0000000008020000000000c0000009000000000040002802800100000100000000400000000000080000000008001100000008000000000000080000000000002200000000000040000000480000000050000200000000000040200100000000000080000000000000100400200000000080000000000000000010080000000000090000000000000000000000000010100004000000008000081000004020000000400004000010000000000000000000000020020000000000200040000000000001000000000000000000020800020000400002300000000000011000000000000020000080006000000000000000000000040000100000040020002001000400000002000080000000008000200000009400000000200000140080200000000004000810000000002100800400000000100000000010010000800000000004000400308000000040000808000000000000010000000400000000040001240001001000200810000000000100004000000000040040000020000a00000000080000020000030000004000000000800000000000000000000000000400004600000000000100000000000004000100000000001000000840000002020000000000008000000000001d0000001000000000000000000000010000000000000800008000000401000000c4000000014000000000000000000000080000000400000010000001000000000000200000012000000000000000000000001000000000000004000000000000004000000000800008040000000008000000000000000000000000000000000000000000000000000000000000004000000000000008000040010040000000000400100000000000040000000000008000200000000010000000000010000000000000004001001000000040000002010004000000000000000200000000004000000000800100000020003000200000000414000000000000800008004004410000020000000000000004000010000400300000000000081000000000000020008010000100002000004000000000110000000040000000000000100000000200020000000000000808000000000000080000000000000000400000000000000000000008000000000000000000204080000200400000000000010000000000000820800004000000000240008040000000008000000440020801000000000000000010000000020000000000000080100000000010000000000000000000000020800000000000084000000240040000002008800000000000100001000800040000000800000002400000000800410000030000000080000008200000200000000000060000000000020000000000400000202300000000000000000100000000000000000800800000000000000002000010000000000000000000020000000000000400200004000000000000000000000000004000000000000000000000000400000000000000001000000000000403200000000080008010400008401000000001418000000010000020018000000000000000c00400000000000000000000018021000000000000000000000400000000000000006000008000000820800000000000000000000008001140000000000000000100000000010000000008000000001000000000000000008000000000082000000002200208000004000040000000000000000000000011000001100000000080004020000180000800000020000000000000800008000000000000002000001000000000000000040000000000000000000201000000000000004000004000000000802000001000400000080000000000000100000000000040000000000000000008004000009000800000000004010008080000000000000000800000000000100000000000000008000000004001400000000110000020100002000000000400000040040000200000000000000020020000000000004001000000000400000000000100000000000800401090000000080002040000000004009000000000000000000400000080000000000000000000000000000000000000000000400000002000000000200100001401000000000000000010400200000000010000000000000001040124000000004000000000000000000000002004000000001000000000000400000000000000000080000000000000000000000000000000000000020000008400000000000000000304000100000101000000000400000080000000002000008800010400000400000000000800000000000400040100000002000100000080000020000100048000002000102000000000000000000010010000000002000010080000800000000200100000000040000000001000400000000000000000800000000000000000000000000000000000000200000001000000a0200000000210001000000000000000000400000000200024000000000000001004000000000100400000000000000002000000002000000000000008000000008001400010000800000000001000000020020010040000000000000000001004000000000200000040000000001000001000100800000000000000000202006000000800000100040800080000000000000000000000004000002002000000080000000000010000020000000000000000008400002000000000000000000000000000000000080000084000000000202000000000006800420000000140020008000000000010000000000000002000010020002400000000000200000000200000000000000000010800800400200000000000000010000008000000001400200000000000000000000000000000000000002000080600000040000000000000000001000000000200008000000000000000000000000000002000000000080000000008000000020000000800000000010000000000002000000400000000004002000120000000000000010000000000004020000000000c000000000000000c1000000000000200000000000140008010000000401002000000001000100000000204000000000002000000000000080000000000000010000000000008040000000000001000000020808104000000000000820000000000000240000000000002822080000000000400000800000000000040000002200000000400000000000400000000018000000000000000030000000000000084200000020010000800040801000100000000208000000000000000000000000220000000000000000000000004000000000001000000000400000080080000000100000000c000000200000000000000011244000000000020000000000000000004000000080000110000000200402000000000000000000088000000008000000080000000080580000000000000100000000000004002800000000000000000000048000080003000100000000010020000000000000000000000000000000000800100000000000008011000002000000000000000100000000080000000000000002000000000000000000004000000000000002000000804000000000401000000000000004000000000000c080000000000000408000400002000000000000002400000800000002000021000001038000400000001000004000000008000000000000800000004000000002000000400000000000000040000000000000000000000000800000000000000000004800000000000000000000400000100004000922001000080a00000000001000000000000000400200000080000000000000200000400080050012001000000000040210000000020000000000100010000004000000010804400000000008000000002000800400000000000000000000080100010001000000000400000080000300028000000000000000000001000000000800100040200102040000000800400100000100000020000000000000000080000000000000000000000008000020000000080840000000000000010000040000000000000000000000001000040400000000002000009000000004000000000000020000080000000000808000000000020004008001000000010000000000022800000000000000001080000000000000000000020000000000000000000010000000000010000400000000040800040020000000200800000000000001041000000000080000800004000000000000000000000000008000000000000000000200080002003000000200010018000010002005000000022000010000000000112000000100010000400002000000000400200000000008000000008000408000000000010040000000000000000000000000004000000001000810000000000002000000c00000000000000800000000000002008000000000400000008000000008080000080008100000000021001000000000100200000401000000800000000800100000000000000020000000004800000000000004000000000000000800000000040000000900000000000000000000000000010000000020000000000000000000000000000000002000800000000000000000000020000080000000000800400400008000000000000000000000082200000400400000020000000000000400000000000000010004000000000000400000004000000001200800000000000000000008000000000000020000c000002044000000000000008000000000000000800000000c00020400000011080400000010004005000000000800000080001800000000000000000000000000000000000000058000100000040004000000000100600000000020000000000000000000000002000000000000000000000804000008000000000000024000000000000400000080000000020000400040000000000000000000040000000248010000800003000000000000000040050020000010000000000000100001200002000000000000001000000000800000000000000000000080000000004000200008002400040000008000008100000000000000000000000020100000001800000000000000000000000000004000000000000001000800000000000008000000000002000000000000000000000200000000000000000000000400000000410000200000000040000001020004000080000002000000000000000004000008000020000004002000000000000000000000080000000000000000004000000000000010000000000002000000100000000000001000030000000004000000000000020000000000000000000000000041000000000020000000008000000000040100000000008008021000020000040006010000000000000000000000000000200000004000000000000010000000400002080844000000000000000000011000000000000000000000000008000200002400000002000000000000000000000400000000000040000000020010000000000000020404080010000000000000000080020000000000000080000000000410000020000000000010000000000000000000001000000000000000010000000200000000008080100008024020000000000004001000000000001020000000200000000000000000000000000000000008000010100080000000010000000000000000008000000000000000004000000000000000000008040000000004000000000000000000000000000000000000000080000000000100000000000200000100000800000000000000010000040000000008000000000000100000000000004000400000800004000040000000000080000000000500008000200800000000002000000004000002000000022000000000000002000040000000000010000000000104000000000202000000004020000081000000000008000000010000800000000000000040000000200000000000c0818000000000000000000000000000000000000000010000016080000040000000000008040040000000000000010400000c00000020000002000000a08000000000040000002000000000000100240000400000000800080004000102000020110001000020002000004008428200000c000000008000000400001000010000800100001000000000410404200000080000000010000000000100001000000202002010001000000000000000004000080000000000000000008402000201004008018400004000000010000800020000000080000000000000101000000000000400010000010280002000000000240000000000100108000000000020000040000000000000000000000000000000108000000000000000000010020000000004000080004000000010000040000000000000000000000002000200000008010000000090000000400000000000200000000000000008000001000002000000000000011010000820042000000000600000000000000000101000000008000106000000000000800000040000000000000000000000008c000008004801000000000002000000000020520000000000000000010800400000100008000000800000000000000000000000010602080002400009000000001000000800000200000000000000000000001040101080040044500000000200820000000000000000800200000000002000800000000001100000000000000000100020000000000000000000000400000000000080010400000000204000000000001180000000300000000800000000000010001000000810000120100010000000000000002000004000000000000000000000000000010000000000000040020000000008000000008000000000000000400200020000000000000040000000201000000000000001000000000000000000004000000000000000400000800000000000882000000000000401020000100000004000000000000000000000000140000000200000003000000101000000000000200020000000001000000000000002000040000401000000000000000010000020000000009000000000000000000400000000800000080001000020000000400000000000000200000000000000000200000000000000000000000000080440000000000000010200000010000040002000000000020100000000020000000000020080000008082010000000005200000000000400000000000000100020800000004000000000000410000000040002000000000800000000000040000000000000000000000000000000008000000000010000010000000000008000000001000000000000200000000000000000020024000000800412000040180000000000000000010000000004000000000400000000010000000000000000000000000482000000000000000000000000000008000000400008060000000004004004000000000200000000002008000008000000000200000000011000004000001010000000000000000000000000000000000000800000000000400000000000400000200000000000000000102020000000000000000000000000010008000000000000200100000000000e0000200010c0800000000018000004000040000c00000000000004000000000000000200000000400000400800000000098000000100002000008000000008000880200041000000000000000001000002000800000000000000000208000000001000000000000a00100020020000002000000001000000000e0000000008000000000002000000000000000000000040080000800010000300000001044140000000008008000808020000000000000000001000000000000000000000400000200000004000000000000010000000004002000000080000000000000000002001408004000000000020000000000200000040000400000400300000000020220000802000000000000000480000000000080000000900000002000008400000000000080000000000000000000000000000001000000000000008000400000100000000000000008000000000000002000000000080000000001001020008100000000080000002200000000400000000040000008080000100000000000020000000000000000000000000000000000000004000020000000000000080000000000000008022000000004000000000000000040000040000000000800000000040000000000201010000000000000000004000400000000000040000048008000000800800000100800100000010000000800000000000000000000000000000000000004100000000200000000000100000400002000000000100000200000000008000000040000000000000400000000000000000000080080000000000000102000400010001200200080004000000800000000000100040000000080801000000000000002004000400000000000800000000000000000000000000003000080000000000000200000000000000000004020000000010000000004000000000000000000200000000004000400068000000000000000000000000080000000000000000000042020c00200800008020000000001403000000000000000000000000000000000000000000008081040000000000000020020002100000000000000000000000800000040000088000020100000000000020100000000000001080000404000000000000201008000000000000200400000000000000000010000000000000020100000000408000000000000000000400100000000000100000000000000000020000000000004030a00002000200000800400001000000000000000000011001000000000000008200080000000000400000000000000000000000020002000200008004000040000000000400180000000000020000400000000002000000000000000000200000000000000000080000000008400000840000000000000000100004000000000000000040000080010000140000000000020011100000000000000100000000000400000010000000004000020040000001000000000004000000202000001001000000000000000110000000000000040000000000008000000000004020000001000200000000000000000000000000000002000000000000000001000000000020000800000000002000000000000000000000000000000000000000000000000000020000000010800008000010000000040020000200000400000000000020000000000000000000002004040000008000000001800000000080000010000000000000000000000020100000020000080000000000010000000002000000000008800000040000000000004004000000000000000020000000000000000040002010000000008000000000000000000000000000000000000a0000000000000000080000002000000000400000000100000000080300000000000001021000004000000010000c200000000000000000000010000040000000000000000000080000000100000400000000400000220000080000004400000000000000000080000000000000000000000000000080000000040000004000000002041000000000000100000010000020000000000400000041000800008000000000020000000000008000000000000020000000000004000040000800010400000000000100080000040000000000000000000000000400000000000000011010020022600010000020000008010001000000000020000000200008000000000000828000000002004002400000000046000010000000000000000000000000000000080000000088000040400000004000041000000040000020000000000000008000000000000000200000880009000000000000000000800000000000300000000000000001200800004000000000100010000000000002002011000000002000000100100000080000400080040000080000a00000200400040000000200000000000000000000000800200000008000000000200000020000000800002000004100040008000400000082000000000000000010000040000000000000000020011000064000080000000020010000800000100000000201004000000800000000000001000040000000000000000000010002000000000002000000000000020000100008000232000000404001008000100000000000000000000011000000001200000020000220000000000000800000000000300000000000800000000001000000000080000200000000000000000100000000000000c000000000000800000000000000200000000000041001000000000054000100000000010000000000002000020000000000000001800000080040002000000100000400080000000000000000080000000000080020000101000800000000200080000000000800000800000000000000000000080000020000000000000000000000020000000020200000008000800000000800000000202000000000000000000000000000000000000000000000000001000000000000000000000400100000000000000000000000000000000000040100004000000000019000000000001004000000000000000000000000000000002008020000000a02000008020004000000000800000080000000000001000810000000104004000000800c000000000000842000000004000000000000000004000000800000000000000002200402000000800000040020140000480000000008001000800000000000000200008000020000000000000000000080000000000000000010000000002004000010000000010000040000002100008000000000000001000000000000000000000142000080008000000000000002000020000000000000000040000000029000000000020000010000010000800000000000000000000000000000000200040000000000100000000000000001000004000000000008000000000000000040000010000000000c0000000000000000000020000000000800000000010000001000000000000000000020200000000080000000400000000000001000000008000220080000001080000000000000004000000000000000000000000000000002000001240008400000040000000002000000210000000010400000000082000000030000000000000000020008000040080000000100000004010000000000000000001000000000000000000040010008000010100000040200020000200000000080000000000000000408008101000000000000000000000010000000000000000008004000000080000000000000000000000410000080020000000000000000040000000000020000400004800000000022002000000010000000000000000200080004000000000000000000020102048000000000001000000000000040000000000000100000001000a21080000000000004020000000008800000000000000000000000800040408000002000202001000400000800040000000000800040021008000000000000000000200900000000002002080400000000400010000004008000401000000000008000000000000000000020900040020000000000400000001000000000000000000000110000000000200010000400000a0008000002440201000202002000008000000000000020400002000014080000200008040000000000008000100000000080200000020000000041000000004010100000000000020010000002100000000000000000008000400008000000000000000000008000000000400020000000000004000000000000000800000000440060808020000004080000000000000000000000000008090000000000000080000000008800000000000000000000010008000040000400040000100000000000020000000004000000000000000000010000200104008000000000000000000000000000000000022000000100000000021000020000000000000340000000400000000021000000000020004010000000000802001000000000000040000000010000000001000040100000000008000000800600000000000000000000000000840002002000000100000000800000000000000000100000008034000000000001000010100800000000000002000020008000000004200100000200010000000090002000002000200400800000040000080000000000000000000000000000200000300000c0000000002000000000000008000280000001000001000000000000404000000000000020000080000000008000000001001000000000000000000000000000000801010000000000000010000000000000000900000000000000008020004000000000800000000000000000480000000000000000000000000000002000000008000000000000000000002000000000010400002000000000000000400000240000800000000000000000000800000002000000000000000000000040000100040030800000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000008200000000800020000000000002000000000000000002000000200000400200000000000001000200000048010000000000000000001000000440000080028000000000000800001000000000010200000000008004000000000000000000004020000000000000000000110000800400000500000000000480008004001000000000000000000000000000000000010000000000002000004000200000020000000000000000000002000000000400000000008000000000800000082000000000000400000040000008200000000000000800800000200100008000000090004002001000000200000024000000000004000000002000010000022000000100210000000001000000100000000000000000004000000000000000001001200000000002000100020000000000000040002000000001000000004100000000000000400010028000080000080000040000000000000001000000000000004000000000000000000008042210000080100000010001000000040082000000000000008400400020081000000000000000000000000000000000000a00000000200000000000000804000000001100000408000000000004010200000006120000000208000040000000000005000000000000000000004000200c000000400000000000000800000000000000000000000000000000008000000000000100000000000000100040000040000000000000000000200000000000282000088040000302000000000240100000100010000000000000000200000000000000000000000000001001000000008200400000100000020000000000040000000004000000040040010040100100080000000400a0000000008000000000000000008002000200000000008000010000001000800000000002200001008000000018000c000000042000080000008020000400002021000000200000000000000000010080000400000000100000000001000020000000004000c00000040808040000000000024000000000004000000004000120080000000000010000800c00000000010000000000000020000000800000000000200000400000404000000000001000000085420300080000800000010000800000400000000000200000002200010000000000000000000804000000004000040000000000001001000000040000000100040000000008000000400000000000200000020000204012000004080000000800800200000000400050000100008000000000404000400000080004004000000000000000000000000400100000000400004010000000000000004000000000100000000000000000100002400004000000000000000000100000000002002001000002000000001008000000002004000000100000802000000000000000010009000001000000000000000000000000000000000000000808000800000800000010000002000000000000400000000000400000000000004000000000000400000000000000000400000000000010000002000000040000000000080000000000000000000002001000000000000000000000000000000040000002000000000200041000000000008004200000000000800000000000000000020000100000000200000400000000000080000200000000000000000000080000000000000000010000000000400000000000000001000000000000010000200880000000000000000000008002001000000006002000020000000000400000000000008000800000040000081008000001000000000000004000000000000800800000140100020000010000400000000000000000000000000000000000000200000000000c0004000080000002000004808000000000000000000000000040000011000000000000000090020000000008080400000001000000000000008000000000840020000000000004400020210001000000002000000000000000000000000000000000020120000000400004000000842400000000040000001000000000002000000008000000000000000000008000000010000000400000000000000020000000001000000008000004080000800000010001100000002000000100a20000000000000000000000004000000000000802000000000000000000000000000000000000000000000000200400000000000441000000008400004000000200000100000004200800000001008000000000000000022010000000000010000400000000200000020000000000000002000000000000000002400010000000000100600000000000400000000000080008080008022000000880080000000000000000000000000002000000000440000400080000180000000000020004000000002002000110004010200000000000000800000020040100000008000000000001000000000500000000009050000004000000000200000000020a0002002000000000000000000000000000000010001000000080000044000001001200100000004000020800001801000000000008000040200000020008888008006004000200800000020000000000000000000000000010080800000002000020100002008000000402008000000080000008080000000044000400000000100000000010000000040000000008404000000000400000000000010000000800000800000000000800000000000000000004000000000000000040000000000000080000400800000820c010000440004002200000000000000000000000000000008000000004000000000200010048020000002000000000001000000000010080000040400000000000000000000000000000000000800000002c000028000002000004000800000000000100a00000000061000440001000000100002000000000001000000000200000000800000800000000000002000000000000400000000200000000200008000000000000000000000008000000004000104000000001010800000000000004010000000000000000002000000800001000000800000000020402842002808000400800200000000001401000000002100000000000000000000000000200008000080000000000000000200000000000000000000000021000000100000040000000001000100000000004020008000000000000800000000080002000440010000400808000180802200000800000000000000000000000004000000000000400080000010001000000080001300080002000000010001000000400000200000000000000000010800004000000040802000000000004000000000000000800000000900000040000000008000000800102000000400000000000040000280200000000040000010000000c08000400010081000000000008200000000200000400208800000000000000000004000000000000000200008000000000000004200000000008000100080000000001000000200000000c0000000000000000000011010000000001000804000000000000000000010000208000000000000800200200800002000000040008c02000000000000008080000002000000000000001804000000080008200010001001000020800004002000000010000000000000080000010000000000001000080400000000000000000000001000000000000000040000000048000000310000000000000a0050008001010002080000008000000000000000000000000002000010000400000000040000008000008010004000000004000000001000000000000004000000000100820000800000000000000008000000000000200000000000000000112100000200004000008800000000000000000000010000004020000004000000040000000000040410000000000000000000000000000004010000008c0004200000000040000020000000000000000000000010400000000000000000000000000000000000001200000020000000000000000000010000000080100000000400100000000210000000000000201000002408000000002000000400000200000000000000900010004000040000000000000000000000000400100100010000000000000000000000000000000000210000200230000001000002410000000000042000040000000000008084000000200000000000000020000020000000800000000000000000002000000040000008000000000021000000042800000000000000000000000000001080000000001000100000010200000400000000000000000000020400000048000050000000000000000080001000000000000000000008000040000020080000000040800104000000000000000000a0000800400001000000001000000000000280000004000001000010000040400000000800201000000002000a000400004000020100000000000000000000004900000200000000000000000000000000100000010000000000000044000001100000040000000000000000000000000000000000000000020000200040040080000010004010000000400000021004002000000000000000000000000000010020020010000228000000000000080000080000000000800000004000000002200000100000000000010400000000000080000000000002000080000108008000000000043028000000100000220000020200024001000000100400000000000000010001000000000000400000000100000800000000000202000080002202c00000000800000000120000000000000000004000000000408000020000000000008000000000000000000800080000000000800000000000800000000000100048000000000200000000000400000200100000000002008000000000000000000000801080000000000000000080000000000000200000000000040000000800040400000000020100400000000020000000080000000000010000000000000000000000000000040020020000000001020000000040000020000000000000008000800040300000200000000000000400000008000000000290000000000000000000000100000000000800600000480000080000000000000000004000000000001000002000100008004000000000000000000000000000000000000000000000000000000000000002000002080000002001000000000001000000000000000000001000000000000800000000000400000800014000028000090100020000000000000000000800000040000000001000000000000002001000040000000000000000000080000000000000801000080000002000000000001400000000020000000040000000000000104000000000801000200800000040010000000000000000000000000000000008020000008000000000008000020000003000000000000000000000020001000020000000000000000400000000c000000100000000000000020000000000000000000010022000000000000008004400000001004000089001000000000000000000000000000084000000000000080000100000040000000000000040000000000000040000600000000100000000400020000000040000000000020000080000000000000000008000000020800040000000020040000000000000100082200001000002000020000000000004802000001000020000020000010008004000000000000000000000000000020000000012000000000000040803000000018000000000000000000000800000200000000600200000000000000000004000000004000800001000000000008080081108000000000400c00000000000080000000000001000000000000000060000040400006000000800000000000000000000800000004000002000000000002400000080000000000004000100000000004002000800000000008000000000121000000000000000000000000100810000004000102009000800000000400080200000000000020408080800800000000200200000000040000000000000000000000800090200c400000000000010800000000002800000000000000a00400000002000000000820000000000000004000000000040000000000400001080000000000000000000000000000002000000020000000000200080001000000810000000081100000c000000000000000000000080020000048000000000000004000000000000000000000000000002000000800020000000000040004004000000000000400000000000000010080000020802000000200000000000810000000000000500000000000000800002020001000000402400000000000000000400008000000010000000040000000000000000000000000001800000c000000000000000000000000000000000000009004000000000000080000000040000024000000000000000000800000000000000000000002000004000100100080200000000000240010000208000000000000100000002000020000000008000002000001000000000000008100004000008008000400000000400000200020080a000100240000020000000004104000000000000000000000000000000000040000000000000400000000000000040000000400000000000000000000000080000120200000088000000000000404002000800000000000000000040000400000000104030000000022410000000000082000000000000000000000000000000000000000000000000401000000000000000000100000000001000400200000000000001000808000400000020000000000000000000000002010000000001000000000000020000014000002001800140000000000008000000000010008000000000000000000002400000000000000000000018000000080000000002000000000040000000000000000002100000000000000000008000084000000000008060000000100010001000020000001804000800000000a002000000000040008000000000000001000000008000004200000020000099000006005002004000000200100000008000090000000000000000000201000000000000080000000004004000000000000000000000000002000000000002000088000000000000000000000000080000000000804000410000000000000000010000000000000000100000000100401000000200008000000000800000020000100000000000000200000000000040000000000000000000000000000000000000000800000002000000000000000000400000088008402000200000002000000000000000000008000000840000000100000002001440000120000000400000b00800800000000000000000000000000000200002000080000810008000000100200000a00000008000000000000080000000000000000000010000100004000000000000000000080000800009200008000000000002000080021000040000201000100000248022000000000200000000000001000000002000020018000084000120041880200000480008040000090080000000000008200000002000000080000209000000200001000000000008000000010001020080000400004000004800010000400002000000002000400040020080000000000000400200080000000000010000000001000400080100044080480000420900000000000020000820001800040000000000000000000000080000800000000000000000000400020000000000000080400000180000000000000000000000080000000000000010000000010000200080000100000000a0000000000004020040008000004000010840009020000002000000000400401000000800000000000100000000000000000000000000000000040000008000000002000800000000002000000000020000010000000000000000000000001200010400000004000000000000800000000000000000000201402000000000a00000020000110a00000000000100000000000000088201000000000400044000001880000800000000200000800400000800000000008000001000420000000010000000000010000020040200400000200004001000000000012200000400002000000000180008000200000200000000000040000000000000000000000001018000000000000000100000200000020040000000000080000000000840000008000040040000000000000201000000008000000900000002000001000000000000000000000400400008000000000004000001000080000000000000000000001000000800010000000000000000000080001000c4000000000000000018004000000000000000000000000040800002000000002001000000000004000000000000000000000000000080000000240000100000000000000000100002001000c000000001004c00000204000000000000040000001080000000002000a00000000000200000100000000800000400001100000080000002020000000004000000000000000000000010002000000400000000000000000000000400000000000000008000000004000000000810000400000000000000000000000000000000000400000000000280000000000000000000000080000020000000000800000000000008000000c00010020000000006000005000100000040000800000000000000004000001000000000002000000000080008000000000201800040000040000000400001000000000000000000000000200400000000040000000000000012000000000000000000000008000000008000002000000400410000a0200000000000000000000000000080000480000000000201a2004000000030008040000080001000000001000000208000000004000010000000000000000000000000000080000820000000004010030000000000000000000000000000000000000000000800010000000002000000000000000000000000000000010000000004400110000000001000000000000200800000002000000000000000000100000000000000000000000000000000004001000000000001004000000000000800000000000000000000000000000000000020002040000000300000000020002000000000010010800000000000000000000028001000000000002004000000000000000000000800010006000000000020000000000004000000020010000000000000000000400000008000000000000000000000000000000200000000080000002000200000000000000200000000800010000000000000000c400000062001809800000000080200000020000080000000000200002000088000080008200000000001000000000004104000000000000000041000008000000000001000000000000000000000000000004000000000000000000000000040000000001004000001000800000000308002000000000000000000800000000000000000400040420000080000001080000000000201020000000000000000004000000010200000008000040040000000008004000002040000000000000000000000000000000000000008000000000000000000000000004000210000000000400000200010280000000000000041000800000400000000080000004010000008002000040000000c000000000000000000000000000080000000000800000000000000000000000000000020000022000028000000000000000300020000000000000000001800100080000100000100000040004000000004000000000000000010000000002020000000001000000103000088000000008040000000009000000000000020000000000104000000000000008004100002000000000000020000000000000018000000000040000000000000004000000010000000001000000000000000000000020000000000001000000000000000000080000000000000000000000000004400020800000020000000000000000000000040000000000000000000000000000004000200000000000040000008200000001000000020080100000000000000000000008000000000000000100000000000000000000000000000000001000000000000000020000000020000008008080000080420000000000000000000000001000000000000000000000000000000000000040000000200000000000000000004000000018008402000000000002000120000000000000000000204000000000000000000100000000010040000000000000800000000000000000004001080000004000000000020002000100000000000000000000000200004008000000802000004020000040000000000000000080000000000000000002040002000000000000000000400040000102000004800400000000400000000000000000008000000000400000000000020000800440000000000000002000400000001000000200000000000000800000000000100000000000880800004000000002000000000000800000000000000020000000000000000000002001000200100040000000000001800000000000000010000000000000000000000000000200218000000000080000000000000000c000090000810000000000080000000000400000000002000000400200002000000001004100000000000000000001001000010200011000000001000004080000004000080000000800000000000000000000000800800000000000000010000000020000000000000000000000080000000400000000000409002000000000202000200000080000000000102000200000000002000002300008000000010000082000120200008000000000000000040040042000000000000000000800200030000000020000058004000000208000000000100004008000400000000000000000000004800000000000030000000000002000000000020000000000000000000000006402000000000000000000000400800000000000000401000000040002000000000000008001000010001100000000000010000040000000000000000000000080040000000080000000010000000002000000000000010000018080100048000004020200000080000000000000100000008000000804000000000000218000000000002000000800000000000000000000000000000000000000040000000000000020000000000000000000000000800001000000000000000000220000400000000004400000000000010000020100000000040000001000000008000000000c000060000000000002000080000000a0220000000000081000400000410001000000000180014000000000000a000000000000400000000400000000041080082480000000000080000000200000000800000000000000000000008004000000000000000000000000000020000000002000000000000400000080040001000004084800400000080480480100000000000000000000020001000000001000200000014020100000000000000000800001000000000000000020000001000088000800000000020000001010106001000000800000200000000008000040004000000000000001200000100020000800840000000000000000001000000000000000000000000080000000000001210000000000140000008030a000000000040000000000000000000000100000000000040000000000000006000008000000080000000004000200010000020021000000000000080000100020010000008000002001000000000000000000000800180000000000004000000000800005180000020000000000000000000000000000000000000020000000000006000000000400000000000040000001000020000000000040400000004000000018000008000000000100000041000002000000100201000000000001880000004000500000200010000040000002000000200000020001004000010002000000000100000000000000410040008002081001010200c002000900000000000000000000000000000100000000000800480002000000004000008000000008001000000000000000000040000200000010000010980000000000100000000a0000004000000000000000000008000000000000000004000000000000000000000400000000000000000000000000000008000080000020010000000000804000000000000020000000008000000000008200008000000000000000040000000800000000000000001000000002000000000080000000000000000000000000000000400000822000000000002088200000000400000000040000008002000000008004040080010100000000000000000000001000008000000000000040000000000000000000000000000400000500000000000002000000200000000000000000000000000000000000400000000000010000000000000000000001000002010000080e10001000080080000000400004000000000000000000000000000000000010104000000000000000000000000000000000000008800000000000048000000000000020000000000044000200500001000000000080000010800001000001000100040000000000000080000000000040b00000000804040000040248000000012800880000000000000000000080000000000000200000000001040000000000040000040000020000000000000200400200000000040000101000204000000000040800000040000410000800001020000000000000400000000000000000000080020000010200000080200004000018004000000000000800000000060000000800100100000000408c200100000000800000200000000000000000400000000800000000210000000020000000000000000000000000004000000000000000000100200000000000000000020400000800003430000000000000000200000080004280000000000000002000400008000008001000040004000200001000400000001000004000000008000000000000000000000000000000040000000000000000040480200000400000000000000000008000000000000000000048040000001001000000000000000000104004000000000000010000000031002000000000080004000000411000000000008000010000000000800000100000000000000000000800000000000000080000101002000000000020000000008000000000000000000000000040000180000000100000a01800a2080004200000000002000800000100000002000000000010400080000000000000601000000001040000000000001080000400008200000000041022800200000004000000800041000000100000200008004000020000020000000000418900041100000000000000000000000000000100080100800000000002000008000000000008200000000000000000000000000010000000000000002000000800000004000000000004000420000000000000000000010000000000000000000000000000000000000010000000000000000010008000080080000004000000000000000000040280000002020000000000000000000000000000000000000100000000000000001040002000010085000000000000800000000000080000000000060000000000100008000000000002000000000000400000040000020000000001000000000000000000000008000000000208000000000000000000000880000000000002000000000000400000000000000000000400004000000020000400000000088000000001002000000000000800001110000000000010000000001030000000000000c00000000000000000000240000000000002000000000000200100000000000000000000000002200000000000001002080000000004000001000000800000000200000000000000400000008001000000000000000000000000000020000040000000000200202040000000800000000200100000001000000000000000000000000100000020000000501000700000182000000080000000608300000000000000000000000800000000000000000000008000000000000000200000040000000000000000000000000000000000100800000000000088a000000000000020000000001004008000000000000040000000000000000100000000000800000042000000400000000000000000000000000000800000000040000000200000100000000001000000020000000000000000000000000000001000800000200000000000000020000000040000000040100000000080402000000100040000000000400002000000080000000000002000000000002004000400000000000000000000000000000010000000000100080000000000000080000000000000200200000888000000000004000000000000000000000000040000000000000000002000000000040201000000000002000100000020080000000000080200800000010040000000000000000000000000000002002000000000000000000000021002000000000000000000000200010000000000001000000000100000000000000000000000000100000000100000000000000004000100000000000040401000000200000000000002000000000000800001000c81200200000000004000002000003000080008400002000000000000020000000004001000200000000000000400000200000000000001800000000000028000000004400000010040000000000020002010000000004040000040000000080000000000820000000020000080000000000010000800000000000000000001000800000000400000000e00000000000000024000000000000800000080404028000000000000800c020000800000000004080020020008040000000000020000000000000100000000000000000000000000004020000000000010088000000002010000000000010000000000000000000000400000000020000000000000000000000000001000000008000001000000002000000000000080000030000000000400000000000008000000020000200080008000000000000000000080004200000000000000000000000000000000000000000001000000004001000000000020000000000000040040080000000000000000000000004000000100000000000000000000604001000000010200000001000000000000000400000000000000000000000000040039002100000080000000000000000000000000000000004000000000000000000000000000000000000000e020000000000000008000020000000000000000020000001810020001000000000000004000001000000000001000000000000000c01000000000003000000082000600200080008010800000001000000006000000200000000200000000000000000000000040000000000000000020020000000000000000000000400000000000000000800000000040081000000000100100000000000000000040000080000000000001000400000000000000040000800000000000000000000000400000002010000080000000080000c00500000000000400000000000004000000020000000000000000000000000200000000001000000000000200000040000000000000000000000000000000000000000000100000000001000000000800020000000000000000000000000010000400000041000000080004020000000000082000000008200000000000000000040000000000000100040400000000000000000000000000000000000000000000000000000002208000000000000800000040000180040400000000008a0040000120000000010000000000002000800000070000000000000000000000010000200000000100040000800040000004000000000004800000000000000000000000001000800810000000000000000001000040000008000500000000000008020000000000000024000000004000000000000001000000004041100080000001000880000000000000000004000000410000000002000000000040008000000008001000002000000009000000000000000010000000000000000000000000000000000840000000102000002000000001004400000010008000000002800000000000000000000000000000040000002000000820100000000000000000000400000000001000000000000000010000000080000000000000200000001000040800100800080000000000000000100000000080800020000100080000000000000c000000010200002000000010000000000102000800000000004806000000000802400000000000000000000004080000000000000200000010000040000000000001400000000000008000000000400810024000000000000200080000000000000002000000004000004040000000000000000000020040000000000802100000000200020002000020020000008002400001821000000000000000020000000040000000000000400001000000000000001090000000000000000000000280000000000200000040000000a00010400000100000000040000000000800400000004000000010100000001800000008000000000000080000000400000000400000004800080000000000204100000400020010000000000002000000000000040000000120000000000000800000440200000000010000000000000000000408010000100080000040000000c00018000006000008000000000020080000000080000000000000a00000000000040000100020000000000000008000080400000800000004000000092000000100000000002000010082010000020000000084000000000100000000000002000000000008040000000000020100000200204020000000800002100000000000000001080000040000000010000000200000040040000100000020000100080000400000000000000000001008000000002000000000040000000248001090000000002001000000000000000020001000000000000000000000800002380000000080100000000000800000000000000000008000421000000110008000010000c400000010000800000000000040000001000000000080000000000040200000000080140008000000000000000000002000000000020000080000000010000100004000000000084410000000000002000200004000000000800000400040000000200000200000000000000c000000200001180000000000000000000000000080000000000000000040001000008080000000000000200000000000040000010000200004000010000400008000440000000020208000000000000804000000000000000000000040000020000020200004000000100080010000000000000000000000000000000000000000020412000000000200000000030000000200000000000000004000000000008000000480002120022000000104000000000000000002000200000000008424000001081008400008004000000000000800010400000400000400040000000000000010000000000000000004000000000000008000008000000000080000000000000000000000000010000000004004080002000000010000000100002002040000000000800000100004000000000000000100000008000000002008000080200000000000040000000000000000000000080000000000400040000000802002020008000000000000000000000000000040000010000800000000000000000020001008000100410000000000000200000000000000000000000000000000000400002800420000000003000004000800060000000100000000000000880000000000000000010001020000000000080010000200010400000400020000000208000200000040000002008040000000020000000000900000001000001000800400002000009000020000000084000080280000c002120001000000400000040010000000000000040000000000400000101000000000000044400000000000c00040000040000000000000008000000400000100000000000000000000000102800000000008000000101020000000000021000000000000000000000002200000040000000010030800000000000040200000040008000000000000001004000000000000000010000000002001000000000010000000000000000200000002000000000000200004000000000000001000000000001000000000000000020000000100008000080002400000000200480a0000002000000000000001000000002000000008000081010012000400000000050000200020048000400000000000000800000000000000200060000000100800000000004110000000000000040000000000000000000000401200000000000000000000008004000000000000000000000000002000000000100880000000800004220000060000010000000000002000000000000000000000000c00000080000001000000000000220001000000020000008000000000000000001000080000000000000000000201001000004000000000000000000400000000000009000080000000000000000002010000400000000100000000000000480000000000000100000000000040000000000000000000200800400000000000008000000010000000000001000104000000000000000020000000000020000000000001000000000400000000000000020000000000000000000080400000000080000000000000c0200080000001000000008000000200020800400000000000000000000000200000200100100000001000000020000000000000004000000000000100000000000000401010000040080000000000400000010080100000000000000000001000080200000000480000060011800c00004000200000600000000004000000100004001140000000800000140000000000022080000000000080800000300000100000020000000020000402000800080000004000018024000000003102800000000020000000200000000000000800820001000300000000100000001000000000040100000000000000000000000000100100010008040400000000000080200000c10000000492008000000000000000000040000000000200021000800000000000000010000028040000010000000000000088000800000000000000000000000000000000000000000100000000000000800000000000200000000000000000000000000000000008000001000000000400000000040020004002000000000000000080001000100000008000000000002400200100000400000001000020020000000000400000100000040000000008000808000000000001000000082000000000180000001000000000000000000000000000100000000040010000000802100000008000030408000044000045000000000041000588080000000000060001010000004000000000001000000800010000080000400010000200000000000140100000000000000001000008000200000040020000000020004000000000080000000180000000000020000000040000000000000200200040000020020000000000000000200000000100200800000000000000000000010000200200001040100000000008018000004000000000000002200000000000000810000000000000000000000002000000000010000040000002000000000000210000010040000000000800000000000000000000000000008000020000000000000000c8000000220000100000000000000040000001020000000000000000000040000000000040000000000010000000000000010000100000000008080000000000000c0000000010000000000002081000800202000000000000000000000010000000000000000300001000000000000004420000000000800000000000000000000000101000010004000400000000000080000000000000000000000000000001000000000000000000008020010110020000000200000000000000800000040004004004040400000800000040000000000204000808000004000200100200002000000c0000000a06000000000101008008004400001c0040000200000408000000000200000000000008000801050008020000000080004000040900000000000000000000000002000844000000200020040000010000000100000000000020200000800000000100000000000000000000006500000000800000000000090404c000000000010002000000002000000000000000900000840401100000000000000002000000000000000000000000900000000200008100000000000000000000000000000000002400800080010000000000220000000000448000000080000000000040002002010000000020000400000040000000000000000000000000020001000008000000004080004000000800000804000020004000000000000000000800000005000000000100010000000000004000200010000400800080000080200100000400011000000002400002000000000040000010008040012010008000400040000000040000000000000120009000008000000200020128000000000024400000000000010000000000800044024040002000004000000404000010000000000002000090000000020002000008000080a08220000050001000010010100000000000100000000100600000000410040000402801000000048020280005008020000004000404040000000000000001200000000000004000000200100c4020000000000004000000010100000000000010000004000004000000000000000000000000400010006010000800000000000800100000000000010000008000002000001100000000020100000040000088000000020000000400000a0220000008000000000808020000001000024001014000004000200000000048000000000010400000000000001800000000001300000000000000800000000000000000000000000000008000000400000004000200204000000100000000000000000004600080002000000000000010000000004091000000480000000010600a000400180050010001004000102000200000010000800000600000000000006100000000000000010008000040041000000000800200000000000801800000000100104008022000000800004000000000000000040000000024000000000000004040001c004000100008888000030008000000000011000000000040000800004000200000000011000040000002024000100000000800000000400080000002001000000000410220000000000080000040008010200400c1000006101004002800020600001000018080008004000010200000c0020000000000004000000000500000000080000000300000014800860010000040000182040008000090009000041000241000000002040000400000008000000400001001000002400000000000140000080000002000100001800000a00000000100000400000000001000002041000000100000100000000100020000000000400000000180083000004200000482000000800000600010000001a40000000000000000000010000020000202000000000000040000000000004200008000800080020010000000000000000000000028080800000000080000000002011000000000000020000201000000000000400010000000001200001100000204000004001000000000800000000000220000000000100008800010002402000000100088020008000001000005000000000000000000000000060000000000000000001000000400002000000020080008000000000011000000000000040000100400208024000001000800000000a0010000000000000200000004000000000100010000484400002000010000000000000040000000c0000000000000000c000008800003000000110000004000020000000800000000000000000001200000000000004402010008000100000000008000000020000000000000000000000001000000000000084000000000000202040020000240000220000022000800100000000002001000040040402000000000000004000000000000000000100000000000000000002000000000000000000000040000000008000000800000100080000000000000800000000104100000000000000001000000400004000000000000001000001002009000000000000000002000020000008020000000000000000000000000000800000000000100000000000200000000004000010000000020000000000108084000000000000400000000000800000010000004000000000000040000100000000000020000000200000010001000000000008000020000000040000040000000000000000a000000000000000000044000080008000100000800000020500000001000080000001004050081000000820000000040000000200100040000000000000000000000440800040000000002040000000800c000000000024080000000000200200000040000000001200100000000008810000000000100000000000000000000000008000000200000000000008080000000200020080400000004100200000000000080000000000000000000100000000000000000040200000000000000002000000000002000011000000001000040000200120000040000000000008000000000000000000000000000020002004000200081000100800010000040000000000004000000008000100000000000000000000000000000000000000000000000000001000000010000000000000000000000000004000000000000100000000000000000000040800080000b008000020000000004000000800001000004400000100002040000800004400000410000010040480100006000100000000080000000000000200000000000040000000000000000000000000000010000200100a0000002300000000000000000400000000000008008028800000000100842008000000020400800400980100108000100000008000000401008000000080000000080000000000200100000000000080000000200800000000040002000000004100400002000000000000800000000000000000800000000000000100000000010000000000000000000000000000020000002000000000002000000000400000800200000000000000100000000000000000800181002200000000004000000000000a0000000004000000010000004000000000100000000000000020000000000000000004000001000000000000000000000100080000000800000000000008000000010000000000800000000480000100000400080000000000000010000100000081000000800202000200000000002000000600000000000000010000000200000000001000000000000000000000000400000200000040000000020200000000000000080000020000000000000002000800020000000008100080200000080410000000000080400000000000000088001000080040000000000000000000084000000200000801000008800000008000100000000000000000000000000000200020802000000020000008000000000010002000000000000000000010000000400020010831000000000000000000000200100000000000000000010000008000000000020000000000000000000000000084002000640000000000000000100000000010000000000000000000000201000000000000004010000000000880000000000000000000000000000000000000000000000000010000004400000000000000000001000000080200000000000090000000000081000000000000000000040040000020404000000000000000000000000004000000100000014000000000000040000000008000000000000000200000004000000000000000020000001000000000100000480000000000000000800000800000000010000000a0010000100000200000084042040010000000140002000601000000000000002000000000400000000000008004000200000020000000000004000000010000000200000000800000c0000000000010000020080800000002000020000000000000040044000001000104000800000020000000000000000100008210000100000000000000402000000020000008000000008001000000000000000400020000000400000000000000000000020000000002000000000000000000000000000000000400000000a000000000000000800000010000000000000000000000000200400000000200004000000000000000000000800000080000000000000020000000000000401000000000800010040080002000000000000200200000000000000200000002000000000000000000000000400080008000020000100010000000003000100000080104000c00001000004000000000000004040020020000000000000400000000100000c02000180000002004000000000410200001000400040000000000008000000000000000006140100000001008000000000801000000000000000000000800000100300000000802000002000000000030000000000000002000400000400000001008000000000204000000800000000000000000080000000000000000000008000000001000000000200100000020000040000000000000100000400000020040000000000000204000001400000000000002000000020000000800000000008000000000000000000000008100000400000000000120000000000000800000000004000004000000000000010004000000000200000000000200000000010000000000088000000480000000000000000000000100208000000004000000202000000040048000000020000000000004000000000000000040000008000000000000000000000800000000000020000000010000040100004000000008002010000000000002400000002400000020000000008000040000000080000104000000000000000001000000410000044004020040000800000008040100000000000000080000000000000000800000000000000000008000000000000000400400000000000000080000044000000060000000000000000008000014000800020001000000000020000000000004001100000002000000000000000004080000010010000000800000000000000000240000000000000000000000000000000800000000000000008000003000002000000000000000100000000004020100000000000210000400000080000000000000000001400000200000400000400400900000100000000c04400000800080000000000000080200000000000000000000000000000000400000000200020000000040000000000000100000010000020000080040000000000000000000004000000000020000000001200000000000020000000005001080042600000010020000000082002000000000000800a0008080000000400000000000004000000020000800000000400000000200020000000000000100000020000000000000000000000200000000000000000004000000000000000000000400000040000300000000000000006000000000000004000000000000000020024000000000010080000000000010000040800000000000000000010000001000000040200000000028002000000000000200000002402000000082000004400200000008042000000100104000000000000000000000200001010101000000001000000000000002000000000000000000200000003000000800000000004002010000020000404002400004801000000000000080000000000000000000000001000000001000000000000000002000000000000000c000000000200000000000000000000004000001000001000000000000000000010000000000080000000001002109018000000028000000010001100000000000000800060000000000000000000000000000000000000000000000000000000000010000000001000800000000000000000400010000020000000010000000200000040000000000000004000000000040000002080040000000000000002001200004010000020000000000001000001000000000880004040000008080810000000000000002000000000000800040000000000000000000000000000000000002000000000020000000000000000100000000000000800000000000000002000041000000000008180000000c10000002000000000000200001208000010000000000000422481000000000000008000008200000000100020000000080400000010000080000000000000810000100000000200200500000001800080000000000000200400000000000000000020000000b020000001000004000000000000401000000000000000001100000001800080500000106004080000000c10000000000000000010840000000044002020000000000401010000000000000010010040000000000000000000100000000000000000000040000008800000000000080000000000040000000000002008000008000000004000000000042010000000a00002000000000000000000000001000000000000000000000042000200000000000020000000000000000000010000100000000000000000000100000000000000000000000000000000000008000c0000600000000000000800000000000020000000000000008004000000000000000000800a2000000000010000000008100010400402008000000221000000000000200000000000000000000080000000800000200200000040040000000000000010000001000000000000000100000100000000000000000000000000000000000800c10000000423000000000040c0000000000000000008010000000000008040000001080008000000004000200001100801000000440200000004020000000004014800000000002110000000000050000000000000000000200100004000000010000400000000000200000000000000000000000000000000000000000000000000000000000000000002400000800000800000020000000000000100000020000801000000000000000044000000001000000000000400000000000800000004000000000000000000080000040000000000004010018000008000400000000000002000000000000000040000000000000000020000000008000400000000100400000000001002000000040000000001000020000000200000420000001800000000000100000000000000000800020000000002000000000800400000000000000000000000002806080000000000018000000009000008000000120000000000000000400004200000011000000000000200400000c0080000000008004000000010020000000000024000000001000000000000000000000000000000100010000000000002000000000800008000000000022001000000000000000001000000600000000000020000008000100000000100000000000000000000002000000000001018000000042000008000020000000800002000100400080000000000880060000000002800020040000cc00020000200000010210000000400000000040000080000200000000040000008000003000000000000000004800004048000001008002000200200000000000000000000044000000001000000000400004000040000000010000000000002000000010000c000000000002000000000000008000240000001000000000800000000000000000000000000000000800000000800000400000000418000000000005000000000280240000100800000000000008000000000000404000000040000000000000000088000000000000202000000000040000000400022000000000200080808000000010000000000000000000000000080000000000000404000000800000000001000000000000000000000000000000000000000000000000000000000000000000400000000100040000000040080040020000000000000000000000001000000010000208000001000002000000000000000000000000000000000001802000200000000080080000000800000000000000000000000000000800000100048022000000400000400000080000000000000400000000000000000000020000000000001080000000000000000000008000000000000000000040001000000000080000001000000200000004020000008020000000000040000010000000000000000001000000000000000800000000080000040000000000000000000000000400000000000000000000040004000400000004000000000000000008000000001000000000000000000000000040000000000000400000010000020000200000050010000000000000200180000000000000000000000000000000010000000040100100000000001000000000000000000200004410100000001000000010000822482000000000000000000000020000c0000000000030008400000000000000000000600020000000000000000000000008000200000400000006000030002400004000000000240000000400000000041000000000000001000000001000044100000020010000000000000040100004000000000082000000000020003000000600080000000000250000000000000000000800000000000081000000080800004200000018000840000000004000000000000000040000000000002700000000000020000000040004000080000000000000000002010000000000000000010200000000000000000000100004000000002080000000000000000400000000000000020000000000000400000000000000000400000000000000000000000010000080008004040080000000028002000000000000000200000008000000040001000000004100000000080024000000000001002000000000000080100000800012000000010000008000000000011800020080000082000000001001400000000002000000000000000000000002000000000200080000000000000002002000600009800001500104008000000000000000020000000000000000000000000020000240100200800400884000800000100000000400000000000000010020000000000040080002000008000020018800000000001000000000000000000000000000800000200000000040000000000000000012000801000000000000400000000000020004000000009000000400000000000000000400000000000000000000001000000000000000008002000000000000000000000000000100010000000000000000000400000000004000000000002080001000000000000000000400000100008000008000140000002000000000400000000000010000900080000000020080000000000000000000000000000000000002001000000000000080000000000400008004000000000000000000010400000001000000000004000000000200100000000000012000000000200000800040000000000000000040000000000000000001000000000000014000000800000820000800000101000200000000000000001000000000000000100000200010000008000000000802000000000080000100400400000002000004000000008000000001000010100000000000000040002080000000000000000000004800000000008000040108000228000010000004000000003000000010010000400000000040204000010004000412000200020002000000200000000000000000000000040000000000400000100000000020000c0108000000008001001000000100000100000000000040000001000000000404000000000080000000000000000000000080000000004800000000000002049000000000400020010000000001000000000000000002000000000000000000000401000000020800100000000200600011000004002010080000810000000000000000000800200000000200010000000000800000000002900420000000100000012000202000006000004000000000000000044004010000000020004002000001000000000000004000104000000c00400000000000000000010040000000000000000000200000000000001000000000000000800080000000000000000008040000000000400100000000000000000200000080000004000000000000000000400000002000000000010080200000000000000000000000000000000000000000001900080000000000000000000000001000000000000000800000020000000000000000000000000801000000000000000010000000000040080000000400000000000000000000000000000000002000204840000200000000000000000000000000000020000c000000000000000000000100008000200020000000100000000000002000000040040008000000100001000001000044040000010000080010000000002802200110800000000800000000000800000002000000800000600000000000000008000000000000000000000000801000004802008004408020000000800004010100000000002080040000000008000000020001000000000000000000000000800800000000000000800000010010000000008001000000000000000000000000000200000002000004000000200002008000000000000000000000000000000004001000010000010004000002000041800000000000000000000000800004004400000000008100000000000000000800010000002000000000000000000000000002000000000000000000000000000000c00000000000002010000000000000000000040040000002000000000200000000000000000000200100208008002000000004000000000090000000000000000000401000000000000000000000400000000000000000000000000010000400080000000000000000000c000000000800000000042000004000100000000000084000a000040008000002000000080008000200000000000100000042000004000040000000030000020001086000100021000010080400000002000280000800008840010000020000020000000000000000000000000000000000000000000008100000010000020000000000004002000000000000004000005002000000000000000000000008000000000000000002000180000000600000000000000000000000000400000000000002000000000000020008000000100000480000000c000000080000000000000040020000002000000001082000000000010000000001000000000000020000000000200080000000000010000000040000804000000010000000000000000000000000000800008000000000004000000010000000000000001000000000000200080006000040000000010000800000002000080040000000000024400000000008000000000000000002800000000020000000000000000200000100020000800000420000100408000002200000000002000000000002000002000000000000000000000000000000000000000000000000000000000004008000000000000020000000024000000000000000000090800000000000011020000000000000002000000000001000000200000400000000024609000000200000200000000000000000000000000000800000040000000008000800810000000100802800000010000000002000080000000000000000000000000800000001100000000000008000004100000000000000000000000000000020000000000000000002000000040000000040000000000008000000800000000000000008000000000020000000000100001000000000000008000000004000000000000000000200000000000000000000020000200000000000800040410040000000000800000000c0040000000200000000000000000040000200001000001008000000002400000000000000000000000000000000000003000000000000010000008000000000000000000000010000000000000000000000000001000000000000000000200200012400000004000000000000000020000020000000000000030400000000000000010000000000000000200200000000000000000020200000000004000840010000000900000000000140020000000002200001000000000000000000000000004030000040000100000000000000000020000001000100000000000000010000000000000000000010008000000000100000008001000000000000000000000100000000800000800000000000180000000000000000000002000008000000040000000800000010008000020000000000480000000000080000000000000000000000000000000000004000000001200080000000000000000000108010000000000000400800000000080000000040000000020000400000000000200000000000000000000000000100001000000018040000000000048100000002008004080000000000000000100000000000000080004000400400000400000000000000000000000000000000010000000000000200040000000050800000002000100000004000000000000000000000000000000000000000080400000000000000005040000000000000000000004000000000080000006000000000000000000800000400000010000000000000100008000004008800000000000008004200000000a000400000000080000100000000800000000000002001000000000000000000000080000000108000000000000000000000000004000000000018000000100000084080020000020010240000200000a400000000000080008001000000200000000000048000001000000000000000000000000000000000000000000000a000000800008000000000000020001000000004000000000000000100000000000040000001000000000000002000000000000000000000081000008000000200001000000040888000010000000000000002006000000400400000020408000000000000000400000000000000010100000000002000000000000000000000000000000000000000000000000000000000004000000000010040020000000000200000000000800040000040000000000008000800000000000100000000102000040000000000000000000100000000000000000000029000800082000880200000a000800000400c00080000000002000000000000400040000080020004000000000001000000000000008200200080000080000000800000000000000000800001000000000000000000000000000000000400000000000000000000000000000000000000001000000000000004000000000000000000000000800000000004000001000000800200000000004100000000008000000080001000202000000a0000000000000000000000100080000000000020000000010000000000000050000000000008000000000000000020020000000002000000100000000001000000000000000000000400000000000000200000000000002000000000000000000000200000000004000000000100020000100000080020000000000000000000000000000100000000000001000000000010100000000040800000002000000000000000000800000000000000090000000000004800200000000000000000040000800200002000000000000010100000000000000000000000080000100000004120000000001802000000000010000000000080000000000008800000000000001808000001000000000000010002000000000000000000000000000800000020000200000004000000000000010000000000100000000000000000000000002000000100220220000000014000000004000020000000000000010000000020000000000000000000200000000102000000000010000000000000820000000004000004000400000000000000000000000000c04000000000000000000000000002000000000000000000081000000002000000000000008000000000801000000000000000000040000000000000300410000000020000000200008000004000100000000808000008400000000000002000000000000000004000000000000000000000000000000000000000000000008000000000000000001000010000000000000000000000000000800000000040000000000010000000000880000000000000000000000000000004000000000000800002000040010080000010030000024010000080000000000000000200000000000400002000000c0200000001000020001200000000000000000802000000000100000002400000440000000000280004000000000000010000200000000000000000000000000000000000000000000400000000080004010002008000000001000000000000000000000000080000000000000000000000024000004800000000804000000000800000008000000000000000000000002020000800000100000000000020000000000200000000000400400000400020000000000000000000400000000000000000000004000100000000001000000000000000000040000000000000204000000000000000000000000000000000040440000000000000002000000040002000000000000000000000100000000000000002010008080002000000040c00000000010000004000000000000000201008004000000000000010000000000082000000000000000080028000004000000004000000800010002000000012400000002000008800000000010000000001000000008048000020000020400000000004400000000800001100040000008200000022480000000000000000000040800000200004400000000490000000000040000000000000100000080000020000020010000000040000000000080020000000000000240000002002400000800010000004000000000000000000000000400000000000001010000000000004000000100000800000080000000000000000008004000000000000000040000000100000000040000000000000100000000000030008000010400000000000000000000000000100020000000008000000004000000000000010000004000002000000002000014008000000030004000000000000100000200000000000000000000000000000000000000000404000000084800000000000010000000000804000000002000000000080000000000000000000200080000000008000000000080400000400000040000000000010000000000101000000000000000000000000020000000000000000000000000000000000000000080008020000000000800000100000000000200000000000000008800000000000000000000000000000000000000808042000000000000000000000000000000008001000000000000000200000400000000100000001000100000000000000000080000200000000000006000000000000c00200000000000004100010002000010000000000004000000000000000008000480002000000000000010000000000000040000000000000000000000c10001000080001000004001000080200800000000000000a8800000010008000000000000000010004002000000000000101000000080000000008000000000000000800000000080200000008080000000082000200000800000050040000200008000002000000800000000000080000000802080048000000000000400400020100000200000000000000000000001000100010010004000000000000800000000000000000000000000000400000000000001000000000000000004000400000101000088000000000000002000100000000000000020200002204000000000040000800000000100000001010020000000000024000000000000001000000000000000000000000400000000000000200000008000080000000000000000000000000000010000000000000000000000000000000000000003400001000001000108000000000000008100000020000000400000000000085001000000000000000000000000000000000210000200080000020001a88800000001100002000000000000400000010000004000000600000000000000000000208000000c00000000000000000042000000000000008200005000001000080004000000000080100000020000000010000180000000080010000000000001200000000000000000000000100080400000400000000000000040000000000008000000000000080080001000000000004000000008000000008000002020000000000040000000000000100000000008020000000010002000100000000000400000000000000080090000000000000120000000000000000000010000041004000000000002000000200000000000000008000400000020000000000410040000000040000080048000000001000800000000000002400000000000000200200000000000000000000000000000000000001000000000000004000000000010810000000000000000000010000040012000000000000000000000000200400000008020400000400000000000400010000c00100000040004000000000208000000010000080000000000004000000040000000000008202000040220000500000040008000000001100000800000220000010000100000000000008004000009000000100000000000000000002000000004200000000000000000000001000080400100000000200000190000140000000000000c0000000000000000002000002040020000000000000008800004004000000800000008000000000400080000000002000000000000000000c000000010000000000000100000000001040220000000000000000000000000000000020000002000000000000880000000000100204000000000004200001010000400000000040000000000008000002000000000200300000000000000000000004000000000000400000400000000482000104000001000002400000000000080200002000000000000000a00200000020000000000000100000000408000000000000200000000400000000004001004004000c002000208000000009000000040008100000000000000000000004201020000081200000000000000000c000401000000000088002021100008400002009001020100c0002400400000000480000020400000020000001000040008000200040000000000001300000000010020000000000040010000000008000000000080000000000000001000000001000000000004000020002020000000020000000200000000000000000000000000000000004002000800000000000000100000000000000c0120000008008004000000000000000080000000000008000000020000000000000020040000000000000000000000001000840000000000000800000000000000000001040000020400000010040000200000000000400001008400400000000020000000000000000000000000000000010000000000000010000000000000000000000000000000000000000000000004000000000800000000180108000000000020000000000000000400040000000000010080000000000000040000000000000000000000800800010000000008000000002000060000000001004000000000000000200000100000000080084000000000008000000000000002000000000000020010000020000000000000800000000000000000000000000000000000080000200000200000420000001000000000400000000400010000000000000000000100000000000000080004000001004800000140080000000000040200000000000000201040000040000000104000000004030008000000000001000001000200000000020200200002000000000000000000000000000000100000000010000210000000004400050000000000008000000000020000020060000080000080000000000000000000008002004200000200000000020000000010000080000000000010402118000000000000000000000000000008400000001000000000010200000000000000a0400800000010000000000000100200009020080000000000000000000000000000000000000018000000002000000800200000000010000200000000000120000000000000000000000200020001000c40000000000001000000000008000000100000000000000000004010808000800000000000001000001000048000c000000000000000000000400002000002000080024080000800000000000008004000000000000002008000001000000100000004600000000000803000000000000204000000000000000100000000000000000000020002000000000034000000000000000000000000100000100000002000000000000000002000001000000008000000400001000000000000010000000c000000000000011400000000002000008002000400080000008000010000000000000008004000002001000000000200104009000008000008000000000000000d001000000000000000000000000000000000000002800800000000002110000000000008000000000401020800001040000080000000008001000800010000000000000400000000080000001000000000000000040000000000000000080000010001000200000040000000000800000000000000000000040800000000000000000000080000001000000080a08000008040000000000000000000000c000002008020000000000000000000040010000000000500004000000020009820000000000004000010000010801000800000000000000000000000001000006000000000000000000800000000000000000000000000000400000000000000040000000000000000000000c00000020000004040000000200010006000000000008000000000000000000000000000080004000400000000008000400000818000000000100000020000000000000000200000000004001800860010040100010000000000000000000000000000000200121400008000000004000000000800000100010000000000000003000080000204000010241200010004040400002000000000200004000000000000008081000000100000000000000000000200040100004004000000c00004010000080000014000000004002001000000000000008008000000000000000800000004000800000800000000000000000000010008000100000000000000000400080000000010000100000400000000003000080000000080020a000000040080400000008200400020000000000000000004010400000000400001000000000000e000000000000000000000000000008008000000000000080080080418000000000000000002000400000000000000014000400001400000000000000c0000000000000000000000000000000800000080080002000000000600400000800040214020000020000000002000000000000000400000000000000001000000000000020600000000000000400020000000000000000000000000000000000000300200000001000c000001000001800000000000000000000200800000000001800400000800110000000000000000000000800004100000000000000c200000400000820000880000006000000000002000000000004200000080020000000000100000200000000000000000082002000000400a000000000001000000000000000140000000000000000000400000001000000800000040100440002000000000000000000000000a020000210000108020000000005100000000200c00002102800000200000000000810001000000002000000080000000000000000000100000000440000000000000000000000000050000000000000100000000000020800000000000100000000000100000000080000000000000030000000000008000000002200000000000100000200000005000000040000000080000080000000008000000040000008000000002002000000000208810000000001000000000000020000000000000080000000800010400040000020000004000000000000000000002000000000000000840001200000004000a00000400000004000000000000020004000000000000000010400090000000000400200000000000000001000002000022000000000000000000000000000000200000001004000000000000000400000000000000000100000002400200000000000000000080001000000000000000000400040000000000100084000008002400040000000080000100040000000020080040800000000000010020010000000000000000000004000000000800000400000040000001500000000000200000000000a8000000010000002000000401000000000000000002000010000000002880000000000040000002000010000000080002001000000000000001000000180000404000008008800800000400200100000000000000000000000000400220020044000000800000000000140000000000000000000008000000000000000000000000000800400000080000000000000000000010000000000000000000002040000200820000200000100002000000000000400000400001000000020004000040000000000000021000000000000004000000002000800400000000000000024000000000000000200000044000000001000000408200800000000000180004000000082000000000080080080000000040000000000080004400000000000000002000080200000040000000000000100000000000020000000000000000000000000001000080280000000000090100000000000000000002000100000000080000000000010000001800800000000000000000000000000000040002000000440040040002000000000200400020200001000882000000000000040002000000000108100000000000020010000000000000000000000000000000000200000000200020000000000004000000080000000000000000000000000200000000000000800000030000000000000000000000000000000000000000000000200400000018000001804000020000201008004000000000002000000080000000000000000000010000000002000000000004000000400004000000000000000000000000002100020000000000408002000020000000000000002000000000000100000000020000000004000008000000080040020000040000000000000000400000000020002000000000004008000000000001000000200000000000000000000000008200000002000000000000008000804000401000080000000020101004000000000000002000000000000020200000000000020000002000000100000000000000000020000010008080004a00000010000000080000040010004000008000000000002000008000000040000000000000001000004000000000000000000000000000000000000008000000010000000000000000000100000000000c0000801000008000008100000000400000002000000000000000080000000000000001000800200000000000000001000000000100004000000010000800000000001c0000000010000000000000020000000004000000000000000500800000000000000100400400c000000000000000400004000000000404000000000000000000200100040000000000000000002000400000000000000080000000008000000000080000000404110000010440000040000040020400000000000000000000002100200000000020000801008000000310000000000000080000000001000000000000004008000044004800000800000000000000000000000000000000000000000000121000000000000080000000000019000000000000000000200000000000020000000000020000000000000000000910008020000000008000000040000000000000020000000002000000000000004002200000100000000000000008080000000080001000000020000004000000000080800000000000000000004000400000000000000000000000400000000000000100000000010000000002000000400001000010040000080040004000000000200080000000080800000000000000000004000000000400008000000050020000800040000000800000160000000000021000000002400000080080000000000000040000000000000002401008800000000000002000000200000400800000000000000800000000000000100180000000000000000000000200000002000000000000000000000000000000000000000010000000084000002000000004000008000100000010000000004000000000010400000000000000000000000000000000000000000000000000000000200000000000000800240000000100000000000000000000000000100008010004000000000008000000000002000000000000000001400000000000000000000000000000200100080000480000000000000800000000000002000000000000400000000000020000000002010000108000000001400000000004000000000020010000000004000010002000000008080000c0004000004104000100000000000000000000000000000010800000040000000000000100002000000820000000080000000000000000000000000000008020000000000100000000200008000000020008000000000400000000000000000000000080000000800000000000000000000000080240020000008004100100000400000002000000000000000000800002000004000020000000000000000000000400801000000000000000002000008000000001000000100000020000000000001000008000004000000000200000000000000000000210000040000002800000000000000000000100000000004000400000000000080000080000004008001000000000008000000000010000000000000000000000000000000000000080100000020000000080000000200800400800000800040002008008000000000010000400000000000000000040000000000000000000000000024080048000000000008021000000000004000000000010000000000000000000000000000000000000010000020210000000001000000000000000000010000002000000800100001004000000000020001000000000000000001010000002200000000400000000000000000000200000000000001100000024000000000000000100000000000000000000000080000000400000000000000080000000000000000000000000000000400000000000000000000004000000002000100000000000200000020000000080000000200000100001000000008080000000000000000000000400000002000000000000000000000400000000000000000040000020000000200000040000201806040000000000200000000000100000000000100000040000000000000000000001000200000000000000000000000000010020000000200000088000040000090000000000000000001001000100000000008010040000000000002002000008000000020020000000000220000000000000000000002100010000c00008000000000100000000000000000100000000208008400000000000000000002000000008000040000040000000000000000040000000800000004000000000000010000400000000000010800000010000004200010000001000000240100001000001000240010000000000000000800400000040000000000000000100000000000000000020000001000004800000120000000000000080020000802010000000001000000000000000000010010000000000000000000000000000000000000040000010000000002001020004200000020000000000000000000000000400000000000000000000004000000000000000000000200000000000000022002080000801000000000000000000000002000000000000000002000000000000400400000000001000000000000200000201c10000000000800000000400002000104094000040000000000100000200000000000000880000000010100004000001000800000100000001a0000000080000000000000081100000000c080400000000000000000000400000000040400080000400000080000041002000000000200800000000002400000000000000030004060000000000000100000020040020000000002400000000000100000200000000000000000000000000004404400000000800000000100000000040000000082000020004100000200000004040000a000000002001000000c00001004000004000000000000100000000000000000000080000000000000000000000000002000000000100000000000000000041000000080000108000000000020000000001000000020000000000000000000000000004000200001200008000200000000010002001000000008000000000000080000020200000410000000010000400100000000000000000000000002200001000000000000000024000000002000000800000000100004000000200000000000810000216000000020000040040000000408000000000008005000000000000100002000410000000080001404000000000880000000000000000010000004000000400000040000400000000300000000000020000040810040080008080000090000000800003000000000000008000041204000000000000002000040000000000000100000000000024004000400000010000040000002000000000000000000000000200000200000000000000000000000000000000000040040080000000000000000000000002000204042000000000000000001000000000210040000000000000080000000080000000000012000000000000a00000000002000000000000400001000000400100000200100000008000000000040800800400004080000020020000000000040080000000000000000000000400800000002000012000080010000040000000000008000000000000000080000000010000000000008000000004000420000000000004080000000000000400000000000000800200000000200000000000000000800100400140000000000000000008000000008100080000100040800408202001004000000010000080000400000000080000000000000000400000000800008204000000000000000000000000100000000000000000000004004010000000000080000000000001000000004002000000000000080100000000000000000000000001000828000201000000800120000410000002000000004000000040000101440000000000009000811000100200000440000000000828800000000000100000000000000000800002000001000010000000200000280000000200000800000000001000000000000020000040000000000040000000000020000403080a00000000000040000010000000000000020000000040000188000000020098000000000800000400000008000400000000000000080000000000004201000000000070000000000042000000100000000000004000100400000000000000000008000000020000000000000000000000000100000000000001000000084000000010000010040000840002000018008000000000000020000020000000000000008000000000000000000000000000000000000000000000001010000000000000000400000200200000000000000000000000000008800020000028002800000000040400000000000000001001000008000008000000000880000004000000000080040000000000000000000001000200000000000000000004000001000000008000000000000040000000000000000000400000040000000200100000002008000000000000000088400000000004000000000000000000000401004000000001004010000000000002800000008200140030000000000000000000000800000000100002000000000800c00000000000006000000000040300000000000002000000000000400000000000000000000000000000021001002090200000000000100000000000000000000800000000a00000000000000000000000000000000000008000000020100000000102000000002001400008000000090000000000000000400000000000001100000000000002000020000200800000002000000000000000040000000000000100000000000080000000120000000008020000000200000000000000000000000000002001000000208000000000220000000004000020200000004000080000004000000000000000000000000200800000000000000000004010002000000000000c00000000000000000230000000004042800000000600000080800040000100000200000000000800602000000010000200000400040000000000000140000000000020400300000000001081800004000200100200002000000000000000000000000000000010008080000000000100000000000024000000000020000000000814008010000001000000020000000000100200000000000100005000008000000000000024000004000004000002000000000020080200000000000620802000002040000001040000000004002008000000000000000400000100000000080000000000000001002040000000000048900000010001020000000000000000000000000c000000000c00020000000001044000000000004000000000801016000000000000000000000000004040000020000000000000000500000004000001040000040004200008040000000000000000002100000000000000000000000000000000000000100000000000000080800000100800000400000000000000400020400000000000010400080000000000000008000000000001200001000001000008000000000000080809000000000000000000000000000000000140400000002000000000010840000000000002000000000020400000000000000000000000000080200040400002020002400020410000000000000044000000800008080001600000404000000080000100004800000000000900200040000040000200000210100000800000a2020010040010000008000000000140040000000100800000000020802000002100000400000000000000000000020001000000120000000020000200000000000000400000000000204000020200000000000000010000000020000040000400008008040000020019000002000000050800000000008000000000000000020c30280004000000000000000000000000000042000000000440000000000100000000000000400000080000080020000000000800000001000000000000001000000000000000000000000000000000000000000000000000000000001008001000000020000800000000000000000200000200000000000000000088000100000020000000000000000000000800000000008020040000010008090000010800000600200000000040001010000000200000000040000020000080020000000000000200000000800000000400002804000000000401200000000000001001000000000000008000000002000100000000000000000000002020010800400000000040000100000000000000002040000004000001000000000000005000000080000800020000000000002012202000400028000a0a0000001001810080000020000004004000906000000000800000205000800000000804000480840002a0200200400080010800800080000100100000000000000040000000000c0100001000000000040000050000000000000000000000000000000000010020000000102001000002000000000000800000000000000000000000800000000001000000000000004000021000100c02000000200000400400000001000000000000000000020000000000004000440004001004000000002000100000000000000050000010100000040000840080008001000000000000001000008000004000010000000000000000000002000000002000000000000000100000200000020400004000000000000000000000000000000000201000400000100100000208000000012001000000000000042000020000001021000000000000400000000000400000080000004020808000000080090000010000010040440000010008000010000002000200000000008030000100081000001004000000000000000000000000000002800000000000000000100080100008000000000000000008004000009000801000082004020000000002800000801010000000000440300000010000000000042010000000000001040000000008008010101800000008000100000000020000800100004000000000004000000000800030000400000002000400040100000000200000000000000000000000010000000000000040002000000008000000010000000000000000000000000000000000000000000000000000000000000000210000000000400000080200000c0000000008001000000800000000100004000003004000010000000000000040000000000000000000002100008004000802000000040002008000000000401000000000002000000000000000000020020004000000000800000100000008200800a00000000000040000000080000000000000000001000000000008000000000000000010000100020000020000000000004801000000400002080040000000408100000000000020000800000005000800000000008002000000000000410000004188000010600000000010001008400200200210000000d0000000000040000040010040000000800040000000000008040000000008000000000000000000000000000002000000000000004008000000000010000000000002008000004000000000004000200000400021000080080000008000000022000000000010000000000000000010010000100000000000020000100000000000008000000000000020108000000004010060000000000804001000000000440004000080004000840000000000000000000000000020000002084000002002000000080c00000000000001000008000000000002000014000000000000000008020000000000000c00000000800000000040000004000000000000000000000040000000100020000000000001000000100000200000084000000000021000008085000000000000221020000000041004000000040000100000800000000800008000000010000000000800440000000000008000000404000240000001000000000000a0000000000000400000008000000000004000000000000120000000000000020000100000000008100000000000000000000000020000000000100000000000010000000002600000000040220000000000000000000000800040000000008000000000000000001000000000040280000000000000001000000000000000040002800000008000000000000000004000000000810000000000002000000000000404008400000480018040000000002000000000000000000000000000000010000082000000010000000000420004000000008000000000200800009200000000000020000000800004080000000020010000400000010000004000000000000000000400000000002001000800002000200000000000200000000000000000000000000011000002000001004000040000004800040000208800001001000000000000000000000000000206000000000400002000000000000000000000000000020000000000000000100000880000000000000004000000000000000000040000000000000000000000000000800001000000400000000008002010000000000000000200908200040400200000002003000000000000200000002040000000040800040000000000000001800800001000000002000000000000680080000020040000102000080000000012010800000000210000000000020000000000040000000010220000004000008000000000080000000000000002002000000000000800002000000000008400000040800002400000100020010200020000400000020000001008000040000200020200140c0000400080000000400010000800000004210002000000001002000200000200000000000220800000000400800000000000100000000000000000000000020000000000000000000000000000000000000000000000000800000040000000000000100000000200000000000000000100000200000000100000000000800000000002000000400004000000000000000000000000028000060000000000000000000000000000000000000000004000000001000000000000000000400020010040000100000000000002002000000000008000000002001001000000000000080000000000081000000000000000000800000000010002000008008000410000000000000008000100000000000000000200000000800004000008004000010000020000002000024040000000004000800000080042002000000000001400000008400000028000000000010080000000000011000200000000200000000000000800040000000100000000000080000000104080014000008400000200001080100080000020000000000040000000000001000000000000020010000020000000000000000000000008000000000000004200000010008000000000040020000000108004000000000000020000400000400000000000000000000008000000000000120000000000000000800000800080000000000000004000000000004004000000000000000000040000000000000000000000000000000000800000000000100800000000100000000000001000000000000000008000000000000800000000000000000000000004000400000000010a40000000000000000010008010000008100000000000000200000020000000005010001000040000100000000000010000000020000000000000000210000000800080000000002400000000000400000004081004000000000000400000000000008000000090000080000000000200042800000000200004000000000003000800040000001000400524000401000020000000004000030000000800000048000084010000200000000000000800000001000500000002000000000000042000000004000108000000400021000000090000000000100200000140100000004000000000000020000000000000000000410000000000001a000000000000000000000010000000000000000000400000000002002000000000000000000000000000000800000000c02000080008000200000000800000001010000000000000000000008000000000000000000008000000000000000000000800000000000100000000000200000000000000002000000000000000000000800000004000100020001000000000000400000000400080000000000000000002000000000000100000000000000000000000000008000000400000000001000100008000080010001000000000000000008020010210000000400000000000000000080000000040011000000000000400000000000000000000000000004000080000002000c00000000000002000000000000400000000082000000000000000000400000000201000008000000020000000000010000000010490000000002000010000000800000000000400000000000000040000040000000000000500000001000020000080001000000020000042000000000100000001000000000000010000000010040000000100000000000000010200000000000000000000000000000000000000000000000000000004000000000100000040000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000030000020040000042000000000008800000080000000080000400000000000000000010000000000000000000000040000400000000006000400000000000040000000000040000000008000000000800000000000000000081000000001000002000000452000040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000200000010000000000080000000000001002000000020100000000000000004000000000000000000020000000040000000000400204000800000000000040000004000400000012000000000000000000008000402000a0010000101400000000020000000000000001040000000000010000004000000000140000000001000880020002000000000000000000000000000200000000001000001000000000000000000000000001002800000100000000000000000010020000000000000000000102000000000000000000000009000000008000002000000020000000080000000000000202000000000050000000000000010000080000000000000000000000000000000000000000000010000000000000000000000c0000000000000000000000000000000000000000010800000000040000080000200000000020020000000400000000280000000100080000004000000040000000000100000400000001000000000004000000000010000000000000000008000000000000000000000000000000000000000000000000020006000000800000200000100000000000000002000001000000000800000000000000020000400000000009000200000200000d000400000000000820800000100000010000000420000000100080000800008000000402040004040000400800000000000000000000004000000000900050000000000001000000000000000002000000000000040002000000000020000200000000080000000000401000000000000000022000000000000800000000000000000200400000000000000000000000000000000000000000000000000200000000000000000000104000010000000402000000000010000000000000000000000000000000020000000012018000100000000400000008000000000000000000000000000000000000000000100000000001000000000002402000004000000280000000000000000000000000000800000000000000000002008010800000000000080000000000200000000000000000006000000a000000000000010000020400000440000004800000000000000000004000000018004000004000004000000400000000010100010000020000011000400002000000001400008000000028023000000000008200000080000000000000200201000000000002410001000000000140184000000008000c8021100200008000000000000000000000000000000100000008000000011000000000008040000000000008000000000000000000000000000000000000000080000004090000000000001000010004000100000000000012000000000010001000000200002000002002014000000000000000800040020000080000000000100043000000000400844400020080400800000000000000200000000000100000000000000000000000000000000000000000802000000000000000000400000000000000004000000000000000000000000000800000080000080000200010001000800000000000000200200000000020004000004000000000000000000000080004044000000000004000100000080000000000000004000000000000000020000400000000080000000000290000010002000000000000200000000800000000000002002000800800080000000000000000000000000000100001000000000c000080010000800000000100000000000000000800000010004000000c000100000000000000200000400100000000000009000000004000000000004000040000000000200000010000000002004008008000000010000000000002000000000000020000000000000002000000000000800000010000020000000000000000000000000000000000000001080000000000000000000000000000000000000000000040000000000000000020000100000000002000000010000400000000000000000000000000000000000000000000000000000000000000000000000000000000010000800000000800000200000400000000100008000000800000000002000110010000000000000004800000010000100000000000000200100400000000000000000800000000000000000000400000000000000000000000800000000000000000000000006000000000000000020000000000020000400000000000000000000080000400004800008004000000001000010000000000401000000080100000010002000002000200408000000000001200001008004000040000000000000100000000120022000000000400000001000280010000000048100000000010000000000000000000000000000000002000000000000000400000000000000040040008000800000000800000010000004000000000000000000000000000000008000000004004100000001000001000000000800000000000000000000000002000000000020000000000000000000000000000020200000084000000000004020000810001100000000000000000000000000000000800000000000022000000000110030000000002800000000000000000000000002000000008100000000000040800800000000000000008000001001000000002000000088000000800010000000009000000802000800000000000008000020004000000000000010000400a000420000400020000000000004000009000400000000000000060000000000022000000000000000000000000000000000400000000010000008002200001000400000180000000020010008000000000000800000000000080000000000000000000001000000000000140000004020010000000042800000002000180000000800220010000882000000000000600000009000040020000000000222000000000000400000000000001000808000000200000002200400000000000800000000000000001000000000000000000000000000000000200000000000000000302008000000010000020000000000000001000000000004004401000000800000000000000000010000000000000000004000202000200000000020000800000000000100001800000080000400000100000000004020c0004200000008000800800008000000000020000200000000080000000000011000840000000000000041000000000000000000002000000001404000202000000000000000001000000040000000000000000000000002000000000000000000000000000000000000000000000002000000000800000202000000000100008000000000408000000040000008000000400000002800000000000000040000000040004010000000000000001200080000010000800000010000100000000000000000000000000000000400008000000000000810000080200000000000001000000000000004000000000000000010000000000400000000042004100000000000000000000000000002088000000800000020020000000004010000400000000000000200000000000000002000000010002000000000040090080080008000014802000000000000000000100001040000000004004000009000400c40000000000000400000000000002001000000000000000000000000000000000000010000000000000024002000000001000000400000000000000001100000000000000000000000400800000080000100000000000000000000c2000000000000000000000000000000100000000000000000000001020000000000001000100000000000000000000000000002000c100000000000000000000000000000000001000000002004000000400000000204000800080000000000800000000000002080000100000000420000000000000000000400000008000000000000000010000400000001000000000100000200400000000000000000400000100400000040000008000001812000000000000000000010000000000002000020000000200000000004000000018400000000000020800000000000000200000100000000000000400100000000080000000000000040000010010000000000000000010000000000000800000000000002020000000000000180200800000010002000000008000000000100008000000000000100000000000400800000000000000000030020000000000800000002080000000000000200000000000044000040000002100000010000000000000040000000000600000000002000004000000008800000000001000000000000000000000000080040000200000000000001800000000000010000000400000000000000000000000000000000008000000000800000000000001020000008000000020010000000000008100180000000030000004000000000200000040100000012000000000000000040000080000200020002040000000000484000000000180408240040300000000000000000010002000800000000000000400000004000000400000011020000000002000000000000000000000000000000100000000000044000000080000000010000000010800000000000000000000004000000001000000400100000000000008000004000000020000000000204000000000208001024001000000000080004000000000000880000100000000400000400000000000080000001002000400000001400000804040801040000000008000000000000040000000200000000000000001800000002000000000000020000000020080000000800000000040000200000010000000001000008100000002000000020000000000000000000000000400000000400000400100000000080000000000000000000000000004000000240000000200800200000022800000000000100000000000008000000100000400040000000000000000000000000000200400080044000000008000090000008000002200000080000000000000020010002000000004000000204200010000000000002000000002000000400402000000000004802000000002000000000800100000000018400000000010000000000010000000000100020000400220000000000000000000000000000000040000000000080114002000000a01040200000040008000000000000000000000c000000001000000000800000002000000400001000000000000010004000000000800050000000002002000000000400000000000000000000000000000000100000000000000000000000040000000200a0000000000000000000020000000800000040000000080000001088000000000000000000084000000000000000000200004000810000000000000020000400000000000000000008000000000000000008400000020000100000000000000001200000400000040000000000800000000040000000000000000000000800000000100002000000000000400000000110000000020000000000000000004000000000000000000000000000000000020000000000000000008002000000000000000006000010008000000000c000000080000002000100000000000010000000000000002000200000000400000000000000000000000000000000000001000000000200000000000000000000000000800100000000100100210200000000000000000000810000000020000080000000002000400000000008100000008000000004000000081004000200000001000000000000004000000000000800002000000000000008000006000001080800008040100000000000000000000000000000000000008000000000800000000003000000000000400000000000200000000000008200800000000000000000200000800000000008000000000000000000000001000000000000000000000000200000000000000000000020000000081000000000000000000000000000020002010000000040000000000000004000000000000000000000802400000200000180000000000000000000000000000000000400000001004000100000004000008020000800000000000200000000001000000800000000020000000040010000008000000001000000400000000000200200020000000000000100000000000000000020000080000008000000000000000000000001000000000000100000000000000000200000000080000100094000100000020000880200010000000000000010000000002004000000010000000000040082000000000000001040008100200001000020000000004004000000000c000000000000000000000000000000004000000000002000000008000010800000000002004000000000000800010000000020000000000000011000001000000208000000000000000000000000000000004400000000000000000000000000000000000000000000000010000000000204000000000000001000800000000000000000000000000000804000000400000000000090044000000000000000000000000000000400001000800001000040000000200410000000000000004010000000000008000002000000080400000020000080000080000000000010000000400200080000122000000000000000000000000000000000000000010000200000800000000002090040000000000000000008004000000008900000000000020000000002004000000000000002000020020000000040000000000000000000000000000000000000000004000018000000000000040080200000008020000000000102080000000000800020002010000000080000080000000000100040000000000012000000000000018000100000000020000008000004010000001000000104000000000020000000000080000000804000000000001a500000100000020080004000800400000000000000000000080000000002000000000000000000000000001000000000000200000040000000000000100400000000020000000000000000000000000000000000000000000000000004000000000000000000000000080001000000080000000001000000042000000006000000000000000000004000010800000000000400000008050000000084000000000000000110000200021000000000200000000800000800000000000104010000080002800000000200488000000040010080000800000000000000000000000004000000000800400000200000000008000000000008002000000000000640002000000800000000000000000000000401000000000200208000000020080000000000400000000400240000280000000000000801000000000100000000000010000000000100000200000000400000000004180000000000028000000000000000000000050000000000020000000000000000080000000800000000000020000000000002000000000080000100000000000000004000000000000000000100010001002020000000000000000000000000000000848000000000008000c00000000040000400018000000000001000000000000800000000000000000100000000400020000011000000000000000008000000000000000000000400000000000000000000000068000000021000004880000000000000000000000000000400000000004000000010000000001000040000000000000000000100080000000000200000008000000000000020000000000204000000000000000000008000010008000000000000000000000000000000000080000100040000000000040000000200000000020000000000000000080000000000000800000041100000040000000882004000000002080000e00000000000000000004000000000004000000008000000000210010000000040000000000020000000300000000010000000000000000000800000000000000000000000001001000000000000000080000000000010040000000002104000000000000000000400000000000002000200000000000000000002000008000000020810000000000000020000200000000000000000008000000480000000000000000000008800000400009000000000000000000240000000000000000000000000000000000000000000000000000020000000000000000000000000000000002000800000000004000000080000020000000000000000000080000000000000000000002000000c000400090000000000010000000000800000008420000000800000000000000000000000000000804000000000000000000000000000000000040000000000000000001000000000008004000000001000000000000000000000000000100000000000001801200004000000002000040020010000000000884000000000000000000080000000000000000000000000000008000400000000000008002012800000000000008000100004010000000000800000000400000000000000080000000040000000000001800800000000020000200000010020000804000000000104800000000
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1287127039 4 lowWeights highWeights (1286602752+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1287127039 5 lowWeights highWeights (1286602752+i))

section Proof


private def parentMask : ℕ := 0x200000001200020000000000000084000000000010810000020040002210200000800000000000002002208000000400004080001000000000000080000200000440400000000040000000800002000000200010008040010400001000220600200000000800800000000100100000008000020000000028000080008004800010002000000200000000020010000000080000000000400002000000200010100000000004000000000000040000000c000000001000000204000000000000000001010080000001000000018000000000000000000000000000000000000100040000000000000901000004000020000000000000000800000000008000000000000000000000010000000020000000200000000000000000000000008040020200020000101000000000000200000000000000000000000000000000000800000000000040008008400000000000000800000040000000000000004000004000020000000000001090000084000010000000000000081000000106108000000000000000000000000220000608000000000000000010000000000000000000080004220000040000000080000004200200800000000060000000010000002000202000000008000200000801000004000000000000000001000000010000000040000020002000000000082000100028000009080000000001800004022001000080000080020000000010004000000000000010000100003002042022001008000010021801004000040082000400008000400000000000300000000100000010000080000000001000000000000200020000000000a2004000000000000000000000000000000000020000001000800000000004000020000001800000000000000400200000000080000000008000000800200000000000000010008000000008000200080000000000000000000000040000000000000000840400000000000000040000000000000000000000000800000000100004004000010000000001000000000000000000000000000002000002000000c0000020005800000000008000000000000000000080020001000008020000008080000000000000020000000100000000401000060300000210000000000000000000000000000000000000000000000040008020008000000000001020000000000005000000000008000028000000040400000000000010004004000000100000000000104020000840000014000000001006004000000000000000000000200000010000801000000040000400420008001000000000000110002000008840000008418400001001800000000000000000000200000100002003000000004000000000000840000000000002000000040000080100000000000280000000000040000000000000000020000000000000002000000000800000000000000000000020000000200000008000000400002000001000100000080600000000000000002000000000000000000000002000000000000000000000000000000000004200000000040060000000000008000000000048000000103800001000000000000000000000400042000010000004000000000000400000000000005000010000000a00000000000000000000000000000082000880000000000000000130000000400000003000000000000810000020400000400200001000000000400200000000000002000010008000000200001030080100040204000001008000000080000000010000000600000000000000800000000000000000000000200000280090001000102002000000000410004000000080000014000000000000400000000000080000000000000000000200000000000000000800040000410000000000000840000000000020000000000100000000082008004008000000000000020000000000004000000008080000000000000200008000000040000000014000000410000000000080000000204000000000000800200000000000400000000000000000002000801100080000000000000000000030002040000400000000000000000041000000000000000000000000120000400000000000000120800004000080000040000000000000000008200000000000000001040000188100000004000020000000000810000000000002008000000000000000000004004400000100000880080001000000008800004110000c004000000020000040000800080104040022010000200000400300000000080000001100000000000000000000000000000100008012000000400800000000080100080010000000000000000000008000000000080000000200000000000000001001000040001000400800100000020a0000000080000240000000010000002080000888000000000400210000000000040000001000000000400000000000800000002000000000000000000000000008000000000000004000000044100002000000000000000000000000000001801100000000c2000020000000800100000000000200001080000020000020000000441002400022080324000000021030800800000000000000880800020000008800000000003000000000008000000001000020002040000004000002140000000000020000100000010000088080000000000000000001020000000000000010000020000000000000000000010004020000008004012000000020000000000000000000000080000082000000000100200000000010200010000000000000000000000040000880000000000010000000000000180000000000020000000002000040000800000000040000000000000000024000010000000050000100000000020004002000000000040400000002000000000000008000000800001020000000000000020201000000000000000000400008000000082000120040000000000000000000000000000000000000050000000100000000400000008800000000000000000000008000002008000000000000020820000000004000000000048000000004000000200000410001000000082000000000000040000000000000040100000000020000000000008000020100008000000000080000000020800400041000480000008000010000000041000000802000020000008200000000000000200100a00000000005001000000007000000012000100801000008000c040000000000c0000000000000000000040080000001400030001000000000000040000000020020000000000000000020c002000000440000100000800040000000000000000020000800400010000000000000000000000000000000600000000000080000408300000200001000800000010200100000000040000000000000000000000008000000000000100000200000020000000000000000000000000000000048000000000220000c00000000002600000004010400000000008000080000000000080000000000000200802180000000000004080000000000402020000000000000000440080000040000002000000100000100a000200001000000400000000000000000000000000000000000000001000000000002000040000208000000000008000000008280000002040000000008000010000000000020000000001000010020800010000006200000004000000200000050400000000002800000025000002000000000040400001000000200000000000000000000000000400000000801000400000000020000004000040000000000000001000000000800440000000000000000100000000000008000002240010008000000000200000000000001000000001000000000200002000000000000000014000000000000400400000000800000000400002080200000000408000021200000002000000000204080000800000000000000402000040300000000000000000c18001000020040804000000000002008000020000040000001080800428000010000001128000000000204000000008000000000000400000000000000020080200400000400000040000000000000000020001000000000000000440400000000080001800000000000040001800000000000000000000000000800002000000000008000001080000000400010000060010000000080000000000000000004000c00000000014000000000002010000000014000000000001002080000200100010000000000001000009000000000080020000010010004000000084000000602800000020200000000000000001000000000000000040040000000100100020000000400000000000080210000000000000000000000001900000800010000010120000000000000000000000000000000000000000000060024000200000000080400000080000000000000000000000000280000002008000000000018000003000281000000000002460000080000000000000000000001008000000000400020004040040004000404000000100100000000000004000008002000008002100000000800028000000000081000100000000000000000000004000000000000010198000002402000040000000000008000000000000000000000001000000000000000400000000000400000400000000000020000000000000000000000880000000000400400100000000000100801000081000000000000808000000080008010000000000000003000000000002000000000000000000000000001020000000400000000000000004000000000040000000000000000000000501000200000000000000a00020100000100000000000000000000000000000000000008090010000000000000000000000240000000019000000000008000000080800008000000000000004000000000000000001020000000000080000080040000000000000000000100810000200000800002000000002200000000000400004020800080000000000800000002000014a08200000000000040000010000000900000000000400402000000000400008080000002040000000000000000000000000002001000002000000004008220010000800000000000880000000000200001001000001000000000000000000000000102020000000000000020000000000000800000000000002480000000000400000000800000200000200000000004000000000004000800000000010000800200000000000200000000000000080000200000000000000000100000008000000000c8002000000040000000000020000008000000000000240800000000000000000000000040000000000020810000000000100004000000000000000000000000000000000000100400000002800000000008000001000001000100000000000000080000000000000000000000000040000000000000000001000082100001000000000020008080000000000000000000200000000000001000010008000000000001000000008600000020000500000000000000400000000010080000000040000000000000010000002000000000000000040000000000000004020000000000000180240000000010040000400002000000400500000050000100000000000000000000020800400000000100080008000000000004242000000000000002000800000200400000000000804000000000100010000008800003800840000001000100000010004000000000000000400800101100000000000000000000000000100000000000000000000000000080000000000000200801000000040000000000010000080000000000002080000000000000004000008000000000000000000000000000000000100400006000000000080000000000000001001000000000000000001000002000002000000000080080000000000000000000000200020400000000000000008000004020001000000000600000000000100000000000000401010000000084000000000020000000020010004000080000000020080000000000000000000400020080000900000008000000010000500000000004000000410020000000000000400000004202441000000000000200088010000000000000000000104000080000400080004000010804000440000000000000120010004000020000800000000200000040000000000000000002000010000000000000042000000000808211000000082004000000021000000040100004008000000000800000000082040000000000000040000000000000000040000000000000000201000000000000000083000000004080000000090000106000004028000200000000040000000000400000000000005000000001000000020400000000000022000010800000000000000000000000000800000000003002000000080000400000000000000000000000000000000000100000000000000000400000000000000000000000800000000002000000000000000000022000004000000400060000000880001010000000002100000002000000000100000020000000000000000000000000000000000000000000000000000020000082000104010000000000000000000002000000110000000000010000800020000400000600000000000000000000000000000000000004000400008040000001000000000000200000000001000005000000002000000000020008000006000081000000000010800000000000000000880020020000000000008000000000001000000401002000080401000000000080204000000010040001000000000004000000000000000000100006000100800000000000000008000a001010000000000000000000200100000008000000000000000000008000000000000000004020404100000000000000400000000000080080000000000080000000010002200000000040000000000008000000040000000000000000800000000010080004001000000000000000010000200000000001000000000000000010000000000001000002000000008000000100400042000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000200000000060000200000800102000080400020000000040000000800000800020000000000000000000000000000000000090008000108000000000000040000000020000000000000000000100000000040080000000400000004000080000000020000000000000000000000040000004000840800000008000002000a000000000000000000001000100000100004400000000000010000080000002100000000002010000000080000800000000001000000000000000001008002402000002200000040000040000010100000000000020000000002280000000000020000200002004100002000000000080000000000000004000000000040000002001040000000000004004000000000800000020000c00000400000000000000000000000000000000000000010002800800000000204000200000002800000000008104000000000000000000000000000000000000000000000000009000000000040000400000000100040000800000000000000000000000000000800002000000000000000000000000010000000200000000000000000000000008000000040000008000000000010000000000000080000000000000100000001000000000100000200800000000204000000008000600000200080008000020000000000000000000000000000000002000002000104004000000c040000000000800000040000000000000000000000400000000004000440000000000040000000000000810000000000000000900000200000000000100000000000000600000000000000000000000400000000000001004000000000200400000000000040000000200000000002000000000080001000000000040020000224000004000080000000000000008000000000000000000000000400000000001000000000040000000400020000000800000000000000000080000100000000000000000000000000200000084000000008004000000004000100200000800000000000000000000001000000000000800000020000000001000002000000000000000000000800000300400002400000000000400000000800010000000000010040000004020000010000000000020000000000000000000000000080020002040000000080002004000010000400000000002000000000000000020000000080a0000040804000000000000400000000200000000100082088000000040000020000000100000000200020000000080000400800200000000000400000000000000000000000010000200280008000000000000000004800000000000180100000000000004000028000000000000000010000000000000000000008000810000000000000100000200000001080000000008004000040000000400000000000001000001000008200001000000000000200000010000000000000000201000000000010000000000000002000000200000000800000000000100000000000001400000000000080800800100000000000000000000001400001000000000000000000080000000000010000000000000000014000000000004400804000000000000000000000000000000010000004100800108800000000000000008000000000004001800000080000000000400810000000001000000001020200500000020000000000008800000000001000000040000040000000005080000000000801200002400000040000000000000000000100000002100000000000009050000000001000004000000000000000000000000000000202000000000100000000000010001000000000000020000000000800100000000004008400020000800080000040000000000020020000024000000800000000001004000000000000020000002000000000000000000000000000000400002000080000000080000000000000010000004000000101000000000000000000000000100000000000000000000000000040001001000000000000000002008000000000000a004000020008001000000000000000008000000000000000000800009001000000000002000000000000200000800000000000000000000000800800000000000002010008040800400000000000800000100000002000000000002000008000000000800000020000080000000480002100004000600810000004040010000080018000020001002000600002800000000800030000000100000000000000800000908000000010004000000000000000000000000000080100002000000000000a00c0040000000800000001000000000000000000000000000010080040000000100200100000004000020000010000120000000000008000000400000020040a000000040000000000004000000801000000000000000100000020000000000000000000080000000000060000002000000008000000004000000000000000000000000000000401000000000000000000001000000000000000000000080001000400200000020000040800000000000100000000080000080000010000000000000000800000001000000000000020010000002000000000000000000000000000000000020021000000000008000000000000061000480000004000000000001000000004100000000080008000010000800000010000600000200000000006000000000004000004000008040004030000020000002000004000000000000000000000000000000000000000000000000000000000010400000000800400000000000000402000000084000000000000000000080000000000044000080001000000000000000100000000080040008000000000010200000040000100000000300000000000020002000040000000000000020020040080000000000000004800000144100000008000000000000000000008000200000000000000000000003000040000000000000000000040000000000040000000008000000000800000000000002000000000024400040000000080004004000010040000020180000008402000000000080400000000000000000000002080000000000000000000000000000001000008000000040000040000040000000000002001000000000200000000000000000080004000020000000000000000000000000800004000201000000000000010000000000010080040200080000000000080800000000000000400000000004000008000000000000400400010000000000120000000000810100230000000000000000402000000000000000200800000000000c0000000000000100100000000120008000010000400000000000080000000100000000000000000080000001040000080000000000000000000000000000400000400000000000000000000800040000000000000000100000000200000000000000800000000000100840000200000000100044000000000000100400000000020000010040002000000000002000000c0000000000008400080000001020000222000004000040008000000402201800000000000000000000000000000000000008000010000800000040020000000000800000000320000040000800080000000002000008000000000000000000000000000000010100008000000000000000100080000000c0000000000000000000002800000008000002000220000040c00000000000000000000402000000040000000200000000000000000080040000000008c00000220000000000000a000000000001000000000000000000004000000020000000000004010000002010000100000000000000000000000000040000800000100000040000000000000000000000000400000000000000000400204000000001000000000000200080000000000000000002020000022000000000000000004000000000040010000000044500000000000020000008001200000004000000040000000000000002000000000008008000000080001000060000000044000024000000000040000000100000000000004028000008000000800000000000000000000010000000000008000000000008000000000400000000000003000000000004a00000040000000008000000011000000000000000081000000002008004040100002000800200800000001000000000000000000000011006000000000002010800000001002010000000000000000000000000000000020000000000000000000000080040000000090000102000000000200000000000000000000010000000000000020000000800000000000000000000000200000000000000004000080088000000000000000000100000000000008000000000028006000000080000809000000000001000000088000000000000014000000000120400100000000000000080000000000000000000008104000000000080010100000000208800000000040000000000004000000000000000080000000000010000000010100002000000000004200000080000000200000000200c0000020000000000000000080000010a00000800000040000000000008000000000020000000002000000000000008000000000001000120400000000000000000000000000000000000005004001004010800000020000002000000000000002c000400100000000000000020200000020000080000000000090100000020000000000000044000000000000004000000000000000000000400000000000000000000000000000400000000008800000800000000000000000000000000000000080000000000000900000000000000000000004000000000200000001180000010000000080800000000000a0041000000004000002000000400000802210080000000004220000000000000010000000000000000800000000008000004020040020004000000004000000011000000000000208400000000000080000000000000000000000000000000100090010000000010000040002000000000000000200000000000000000000000040000048000000000000020401000002004000000000000000000001000242000000000000800000000000000000000000000400000000000000000800400200040000800000000000000000002000000100080080000000000040001000000380000000000000000000080000000010000000002001000000200200000000400800000000000000000000000800420040100080000000000100000000000000100000200000000000000000000100000000000080080000020000000220004000000040000020800000000000000040000004000014010000800000040000008002218000000800000040000000001008002000009044000008840008400401100000000000000000000001008800000000000000000000000800000000008100001100001000002000000000000004008000000000000000000000000081000000800000000008802040000000000500000004000000000010000080000000000008a004000010000000010000000000802000000000000000000000800200000000000000000000048000000000000000000002008000000000400010000002000000000000000010000000000008004000000000110000040200000040000000000c8080000000000000000000000000000000000000000000000200000000000000000000000000000800000020000000000000000000000600400000000004000100000200000000800040020000000000000000010000000000000100400001000000400000100000000000000000100000000000000000000000000000000000000000000000001000000004000010000000001200040000000000018000000000010000000000100000000000000000800000200000001000000000000002000000000000400000100000000400041000000000001080000008000000000000020080000080000000000001200020000003040010000000000200000000100200000000000020000000000080000c00000400040002000000000800400000000000002000000000000000000000110002000000100000000000020400000008000000000000000000000000000000000000040000000010200010000808400802000000000180000000002000000200000080000000000100000802000000204000600000008800040100400000000000000000000000000000000940000108028000000000000000408000040000400100000000000002000000000404000010008000010000001240002000000020000000010010000000000000000000000200000001000000400040002000002006000000000000002000800040100000010000000400000001080081000000004000000000000800000100000000000080000000000100000000000000000000000002001000080000000100000000000010004000000000000000400000110000400020000000000000000400000000011008010000000200020000000000c0001000000010008000800204000000200000001000000008000000000020000000080000000080000000000000140000000000000000000100000040000002000000000000000084000000000000000000000000000000404400000000000000800800000000000000000002000000080480000220001000000004b0040000000010000100000000000060040004200000000000210000010000002000000000000400000000000000004000100000000000000080000004000000000000040000000000000000000020000000800004000000000000800200001000000000000004000000000002000000000000000000000800000000004060020000003040000000000008004000004001000001000000002800004400000000000000000000020000800000000020000000000000000000022000000000000000000000080000000000004100100001000000000000000000400000000000000020000080000000000000002000000104000010820000004002000000000400200000000000400002000000000000000010080000000200400000010000000004000000000000000000000005000000000000000040040000000000220000000000000000200800008100000000000004080000000000800000002808000000000100008811400000400000000000080000000000000000000000000000000000000000001200080000000040002000000000c000040082000000000000000000000000010000000000000000000002000011200000008000000004001000000000000020410080400000000000001000000400000200000000000080000000040000240000000000000000800000000020100010000000400400080000000200000000000020000000000000000001000008021000000000000000000008000c0000100200000040000020000000000000000000000040050000000000000000000400800000001000200000000020008040000008000000000000020000000004104000000000008800004200000010440000000000000000800008000000400000000000000100000000000000084801000000000400020000800001000000000011200000001100200800000000000000000001000000000400000000000400000000080101000000000600400000000050080002000000000000000000001300000100000040000000000200000010000002000001000000000000000400000000000000008000000000080000200100000000000040000000000001008000000006000000000000000000002001000a00020200000000000000808000000000000000000000000140000000800000000000002000000400800000100001000200000000220000000000100080000000000010001000000020000400003000000000010000000000030000000000000000000000000000000001001000000000200001000800000200000000000000000000200000002000000000000000000008002000100010000000000000000900000000000002400000000400081080000000000000000000010000000000002000000000000000304000000000000c000200000001100000000000000000000000100000000000001800000000000000000000000000000000000000000000000000000000000042000180000008000000000000000000100000000000800000000000000220000020000000000220000000000000000000000000000000000800000000800000000000000002000018000000000000200500000000000000000000000200000004000000000000000020200008000400240004000000000100000000000000000000200080010000000000000040000008000008000000800000000000002400000000000000004000000000000400000000000000000000000000000000000080100001000000000000000000020000000000200000000000010000000010000000000000000000084000008000000000000000006002000000000008000000300000004000000000000000200108000000001000000000000004000000000000800100000120000000000000000000000402000000000000000008000000000000010000200000004048000020008008000000800000000000000000040000000000000000000002000000020400000100021000000000000000000000000000008000800000000000000020001000000000000000800000000000900000000001000000000000000000400000000080000000000000000100400000009400000200000001000000081000040002000200000000000000004440000000000000010004000000000000000000004001001008040000000000000000000000800000000000000000400000000000004000000000000112000000000002000000000200000080000200408000000000000000000000100000000040000000000200000000000000000001010000000008008400440000000000000000000000100000000000000000000000000000000000100000000000800000000000000000000010010000088000000000080000102001000000000004000000000010010000000000000000004000000080000000140000280002000000040000010000040008040000000000800000010000000080001000002000000004000000000010800080000200000000000000400000000000000000000000000040000000000000000004000400000000000000200000000000000000040002000000000000000000108000000010010004800009004000000000010000000200000000000001000000400000000100000000000000000040000000000000000000400000000000000000004404000000000040000000000000000000000000000000000810c00000000000400000000001000000008100000000080000000090002400000040000081000000000008200010000004000000008a00001060400000000200000004100000000000020000001100000000000000000000000000000800010004000004000001000000880002000000c022000001040026401a0000000008020000000000c0000009000000000040002802800100000100000000400000000000080000000008001100000008000000000000080000000000002200000000000040000000480000000050000200000000000040200100000000000080000000000000100400200000000080000000000000000010080000000000090000000000000000000000000010100004000000008000081000004020000000400004000010000000000000000000000020020000000000200040000000000001000000000000000000020800020000400002300000000000011000000000000020000080006000000000000000000000040000100000040020002001000400000002000080000000008000200000009400000000200000140080200000000004000810000000002100800400000000100000000010010000800000000004000400308000000040000808000000000000010000000400000000040001240001001000200810000000000100004000000000040040000020000a00000000080000020000030000004000000000800000000000000000000000000400004600000000000100000000000004000100000000001000000840000002020000000000008000000000001d0000001000000000000000000000010000000000000800008000000401000000c4000000014000000000000000000000080000000400000010000001000000000000200000012000000000000000000000001000000000000004000000000000004000000000800008040000000008000000000000000000000000000000000000000000000000000000000000004000000000000008000040010040000000000400100000000000040000000000008000200000000010000000000010000000000000004001001000000040000002010004000000000000000200000000004000000000800100000020003000200000000414000000000000800008004004410000020000000000000004000010000400300000000000081000000000000020008010000100002000004000000000110000000040000000000000100000000200020000000000000808000000000000080000000000000000400000000000000000000008000000000000000000204080000200400000000000010000000000000820800004000000000240008040000000008000000440020801000000000000000010000000020000000000000080100000000010000000000000000000000020800000000000084000000240040000002008800000000000100001000800040000000800000002400000000800410000030000000080000008200000200000000000060000000000020000000000400000202300000000000000000100000000000000000800800000000000000002000010000000000000000000020000000000000400200004000000000000000000000000004000000000000000000000000400000000000000001000000000000403200000000080008010400008401000000001418000000010000020018000000000000000c00400000000000000000000018021000000000000000000000400000000000000006000008000000820800000000000000000000008001140000000000000000100000000010000000008000000001000000000000000008000000000082000000002200208000004000040000000000000000000000011000001100000000080004020000180000800000020000000000000800008000000000000002000001000000000000000040000000000000000000201000000000000004000004000000000802000001000400000080000000000000100000000000040000000000000000008004000009000800000000004010008080000000000000000800000000000100000000000000008000000004001400000000110000020100002000000000400000040040000200000000000000020020000000000004001000000000400000000000100000000000800401090000000080002040000000004009000000000000000000400000080000000000000000000000000000000000000000000400000002000000000200100001401000000000000000010400200000000010000000000000001040124000000004000000000000000000000002004000000001000000000000400000000000000000080000000000000000000000000000000000000020000008400000000000000000304000100000101000000000400000080000000002000008800010400000400000000000800000000000400040100000002000100000080000020000100048000002000102000000000000000000010010000000002000010080000800000000200100000000040000000001000400000000000000000800000000000000000000000000000000000000200000001000000a0200000000210001000000000000000000400000000200024000000000000001004000000000100400000000000000002000000002000000000000008000000008001400010000800000000001000000020020010040000000000000000001004000000000200000040000000001000001000100800000000000000000202006000000800000100040800080000000000000000000000004000002002000000080000000000010000020000000000000000008400002000000000000000000000000000000000080000084000000000202000000000006800420000000140020008000000000010000000000000002000010020002400000000000200000000200000000000000000010800800400200000000000000010000008000000001400200000000000000000000000000000000000002000080600000040000000000000000001000000000200008000000000000000000000000000002000000000080000000008000000020000000800000000010000000000002000000400000000004002000120000000000000010000000000004020000000000c000000000000000c1000000000000200000000000140008010000000401002000000001000100000000204000000000002000000000000080000000000000010000000000008040000000000001000000020808104000000000000820000000000000240000000000002822080000000000400000800000000000040000002200000000400000000000400000000018000000000000000030000000000000084200000020010000800040801000100000000208000000000000000000000000220000000000000000000000004000000000001000000000400000080080000000100000000c000000200000000000000011244000000000020000000000000000004000000080000110000000200402000000000000000000088000000008000000080000000080580000000000000100000000000004002800000000000000000000048000080003000100000000010020000000000000000000000000000000000800100000000000008011000002000000000000000100000000080000000000000002000000000000000000004000000000000002000000804000000000401000000000000004000000000000c080000000000000408000400002000000000000002400000800000002000021000001038000400000001000004000000008000000000000800000004000000002000000400000000000000040000000000000000000000000800000000000000000004800000000000000000000400000100004000922001000080a00000000001000000000000000400200000080000000000000200000400080050012001000000000040210000000020000000000100010000004000000010804400000000008000000002000800400000000000000000000080100010001000000000400000080000300028000000000000000000001000000000800100040200102040000000800400100000100000020000000000000000080000000000000000000000008000020000000080840000000000000010000040000000000000000000000001000040400000000002000009000000004000000000000020000080000000000808000000000020004008001000000010000000000022800000000000000001080000000000000000000020000000000000000000010000000000010000400000000040800040020000000200800000000000001041000000000080000800004000000000000000000000000008000000000000000000200080002003000000200010018000010002005000000022000010000000000112000000100010000400002000000000400200000000008000000008000408000000000010040000000000000000000000000004000000001000810000000000002000000c00000000000000800000000000002008000000000400000008000000008080000080008100000000021001000000000100200000401000000800000000800100000000000000020000000004800000000000004000000000000000800000000040000000900000000000000000000000000010000000020000000000000000000000000000000002000800000000000000000000020000080000000000800400400008000000000000000000000082200000400400000020000000000000400000000000000010004000000000000400000004000000001200800000000000000000008000000000000020000c000002044000000000000008000000000000000800000000c00020400000011080400000010004005000000000800000080001800000000000000000000000000000000000000058000100000040004000000000100600000000020000000000000000000000002000000000000000000000804000008000000000000024000000000000400000080000000020000400040000000000000000000040000000248010000800003000000000000000040050020000010000000000000100001200002000000000000001000000000800000000000000000000080000000004000200008002400040000008000008100000000000000000000000020100000001800000000000000000000000000004000000000000001000800000000000008000000000002000000000000000000000200000000000000000000000400000000410000200000000040000001020004000080000002000000000000000004000008000020000004002000000000000000000000080000000000000000004000000000000010000000000002000000100000000000001000030000000004000000000000020000000000000000000000000041000000000020000000008000000000040100000000008008021000020000040006010000000000000000000000000000200000004000000000000010000000400002080844000000000000000000011000000000000000000000000008000200002400000002000000000000000000000400000000000040000000020010000000000000020404080010000000000000000080020000000000000080000000000410000020000000000010000000000000000000001000000000000000010000000200000000008080100008024020000000000004001000000000001020000000200000000000000000000000000000000008000010100080000000010000000000000000008000000000000000004000000000000000000008040000000004000000000000000000000000000000000000000080000000000100000000000200000100000800000000000000010000040000000008000000000000100000000000004000400000800004000040000000000080000000000500008000200800000000002000000004000002000000022000000000000002000040000000000010000000000104000000000202000000004020000081000000000008000000010000800000000000000040000000200000000000c0818000000000000000000000000000000000000000010000016080000040000000000008040040000000000000010400000c00000020000002000000a08000000000040000002000000000000100240000400000000800080004000102000020110001000020002000004008428200000c000000008000000400001000010000800100001000000000410404200000080000000010000000000100001000000202002010001000000000000000004000080000000000000000008402000201004008018400004000000010000800020000000080000000000000101000000000000400010000010280002000000000240000000000100108000000000020000040000000000000000000000000000000108000000000000000000010020000000004000080004000000010000040000000000000000000000002000200000008010000000090000000400000000000200000000000000008000001000002000000000000011010000820042000000000600000000000000000101000000008000106000000000000800000040000000000000000000000008c000008004801000000000002000000000020520000000000000000010800400000100008000000800000000000000000000000010602080002400009000000001000000800000200000000000000000000001040101080040044500000000200820000000000000000800200000000002000800000000001100000000000000000100020000000000000000000000400000000000080010400000000204000000000001180000000300000000800000000000010001000000810000120100010000000000000002000004000000000000000000000000000010000000000000040020000000008000000008000000000000000400200020000000000000040000000201000000000000001000000000000000000004000000000000000400000800000000000882000000000000401020000100000004000000000000000000000000140000000200000003000000101000000000000200020000000001000000000000002000040000401000000000000000010000020000000009000000000000000000400000000800000080001000020000000400000000000000200000000000000000200000000000000000000000000080440000000000000010200000010000040002000000000020100000000020000000000020080000008082010000000005200000000000400000000000000100020800000004000000000000410000000040002000000000800000000000040000000000000000000000000000000008000000000010000010000000000008000000001000000000000200000000000000000020024000000800412000040180000000000000000010000000004000000000400000000010000000000000000000000000482000000000000000000000000000008000000400008060000000004004004000000000200000000002008000008000000000200000000011000004000001010000000000000000000000000000000000000800000000000400000000000400000200000000000000000102020000000000000000000000000010008000000000000200100000000000e0000200010c0800000000018000004000040000c00000000000004000000000000000200000000400000400800000000098000000100002000008000000008000880200041000000000000000001000002000800000000000000000208000000001000000000000a00100020020000002000000001000000000e0000000008000000000002000000000000000000000040080000800010000300000001044140000000008008000808020000000000000000001000000000000000000000400000200000004000000000000010000000004002000000080000000000000000002001408004000000000020000000000200000040000400000400300000000020220000802000000000000000480000000000080000000900000002000008400000000000080000000000000000000000000000001000000000000008000400000100000000000000008000000000000002000000000080000000001001020008100000000080000002200000000400000000040000008080000100000000000020000000000000000000000000000000000000004000020000000000000080000000000000008022000000004000000000000000040000040000000000800000000040000000000201010000000000000000004000400000000000040000048008000000800800000100800100000010000000800000000000000000000000000000000000004100000000200000000000100000400002000000000100000200000000008000000040000000000000400000000000000000000080080000000000000102000400010001200200080004000000800000000000100040000000080801000000000000002004000400000000000800000000000000000000000000003000080000000000000200000000000000000004020000000010000000004000000000000000000200000000004000400068000000000000000000000000080000000000000000000042020c00200800008020000000001403000000000000000000000000000000000000000000008081040000000000000020020002100000000000000000000000800000040000088000020100000000000020100000000000001080000404000000000000201008000000000000200400000000000000000010000000000000020100000000408000000000000000000400100000000000100000000000000000020000000000004030a00002000200000800400001000000000000000000011001000000000000008200080000000000400000000000000000000000020002000200008004000040000000000400180000000000020000400000000002000000000000000000200000000000000000080000000008400000840000000000000000100004000000000000000040000080010000140000000000020011100000000000000100000000000400000010000000004000020040000001000000000004000000202000001001000000000000000110000000000000040000000000008000000000004020000001000200000000000000000000000000000002000000000000000001000000000020000800000000002000000000000000000000000000000000000000000000000000020000000010800008000010000000040020000200000400000000000020000000000000000000002004040000008000000001800000000080000010000000000000000000000020100000020000080000000000010000000002000000000008800000040000000000004004000000000000000020000000000000000040002010000000008000000000000000000000000000000000000a0000000000000000080000002000000000400000000100000000080300000000000001021000004000000010000c200000000000000000000010000040000000000000000000080000000100000400000000400000220000080000004400000000000000000080000000000000000000000000000080000000040000004000000002041000000000000100000010000020000000000400000041000800008000000000020000000000008000000000000020000000000004000040000800010400000000000100080000040000000000000000000000000400000000000000011010020022600010000020000008010001000000000020000000200008000000000000828000000002004002400000000046000010000000000000000000000000000000080000000088000040400000004000041000000040000020000000000000008000000000000000200000880009000000000000000000800000000000300000000000000001200800004000000000100010000000000002002011000000002000000100100000080000400080040000080000a00000200400040000000200000000000000000000000800200000008000000000200000020000000800002000004100040008000400000082000000000000000010000040000000000000000020011000064000080000000020010000800000100000000201004000000800000000000001000040000000000000000000010002000000000002000000000000020000100008000232000000404001008000100000000000000000000011000000001200000020000220000000000000800000000000300000000000800000000001000000000080000200000000000000000100000000000000c000000000000800000000000000200000000000041001000000000054000100000000010000000000002000020000000000000001800000080040002000000100000400080000000000000000080000000000080020000101000800000000200080000000000800000800000000000000000000080000020000000000000000000000020000000020200000008000800000000800000000202000000000000000000000000000000000000000000000000001000000000000000000000400100000000000000000000000000000000000040100004000000000019000000000001004000000000000000000000000000000002008020000000a02000008020004000000000800000080000000000001000810000000104004000000800c000000000000842000000004000000000000000004000000800000000000000002200402000000800000040020140000480000000008001000800000000000000200008000020000000000000000000080000000000000000010000000002004000010000000010000040000002100008000000000000001000000000000000000000142000080008000000000000002000020000000000000000040000000029000000000020000010000010000800000000000000000000000000000000200040000000000100000000000000001000004000000000008000000000000000040000010000000000c0000000000000000000020000000000800000000010000001000000000000000000020200000000080000000400000000000001000000008000220080000001080000000000000004000000000000000000000000000000002000001240008400000040000000002000000210000000010400000000082000000030000000000000000020008000040080000000100000004010000000000000000001000000000000000000040010008000010100000040200020000200000000080000000000000000408008101000000000000000000000010000000000000000008004000000080000000000000000000000410000080020000000000000000040000000000020000400004800000000022002000000010000000000000000200080004000000000000000000020102048000000000001000000000000040000000000000100000001000a21080000000000004020000000008800000000000000000000000800040408000002000202001000400000800040000000000800040021008000000000000000000200900000000002002080400000000400010000004008000401000000000008000000000000000000020900040020000000000400000001000000000000000000000110000000000200010000400000a0008000002440201000202002000008000000000000020400002000014080000200008040000000000008000100000000080200000020000000041000000004010100000000000020010000002100000000000000000008000400008000000000000000000008000000000400020000000000004000000000000000800000000440060808020000004080000000000000000000000000008090000000000000080000000008800000000000000000000010008000040000400040000100000000000020000000004000000000000000000010000200104008000000000000000000000000000000000022000000100000000021000020000000000000340000000400000000021000000000020004010000000000802001000000000000040000000010000000001000040100000000008000000800600000000000000000000000000840002002000000100000000800000000000000000100000008034000000000001000010100800000000000002000020008000000004200100000200010000000090002000002000200400800000040000080000000000000000000000000000200000300000c0000000002000000000000008000280000001000001000000000000404000000000000020000080000000008000000001001000000000000000000000000000000801010000000000000010000000000000000900000000000000008020004000000000800000000000000000480000000000000000000000000000002000000008000000000000000000002000000000010400002000000000000000400000240000800000000000000000000800000002000000000000000000000040000100040030800000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000008200000000800020000000000002000000000000000002000000200000400200000000000001000200000048010000000000000000001000000440000080028000000000000800001000000000010200000000008004000000000000000000004020000000000000000000110000800400000500000000000480008004001000000000000000000000000000000000010000000000002000004000200000020000000000000000000002000000000400000000008000000000800000082000000000000400000040000008200000000000000800800000200100008000000090004002001000000200000024000000000004000000002000010000022000000100210000000001000000100000000000000000004000000000000000001001200000000002000100020000000000000040002000000001000000004100000000000000400010028000080000080000040000000000000001000000000000004000000000000000000008042210000080100000010001000000040082000000000000008400400020081000000000000000000000000000000000000a00000000200000000000000804000000001100000408000000000004010200000006120000000208000040000000000005000000000000000000004000200c000000400000000000000800000000000000000000000000000000008000000000000100000000000000100040000040000000000000000000200000000000282000088040000302000000000240100000100010000000000000000200000000000000000000000000001001000000008200400000100000020000000000040000000004000000040040010040100100080000000400a0000000008000000000000000008002000200000000008000010000001000800000000002200001008000000018000c000000042000080000008020000400002021000000200000000000000000010080000400000000100000000001000020000000004000c00000040808040000000000024000000000004000000004000120080000000000010000800c00000000010000000000000020000000800000000000200000400000404000000000001000000085420300080000800000010000800000400000000000200000002200010000000000000000000804000000004000040000000000001001000000040000000100040000000008000000400000000000200000020000204012000004080000000800800200000000400050000100008000000000404000400000080004004000000000000000000000000400100000000400004010000000000000004000000000100000000000000000100002400004000000000000000000100000000002002001000002000000001008000000002004000000100000802000000000000000010009000001000000000000000000000000000000000000000808000800000800000010000002000000000000400000000000400000000000004000000000000400000000000000000400000000000010000002000000040000000000080000000000000000000002001000000000000000000000000000000040000002000000000200041000000000008004200000000000800000000000000000020000100000000200000400000000000080000200000000000000000000080000000000000000010000000000400000000000000001000000000000010000200880000000000000000000008002001000000006002000020000000000400000000000008000800000040000081008000001000000000000004000000000000800800000140100020000010000400000000000000000000000000000000000000200000000000c0004000080000002000004808000000000000000000000000040000011000000000000000090020000000008080400000001000000000000008000000000840020000000000004400020210001000000002000000000000000000000000000000000020120000000400004000000842400000000040000001000000000002000000008000000000000000000008000000010000000400000000000000020000000001000000008000004080000800000010001100000002000000100a20000000000000000000000004000000000000802000000000000000000000000000000000000000000000000200400000000000441000000008400004000000200000100000004200800000001008000000000000000022010000000000010000400000000200000020000000000000002000000000000000002400010000000000100600000000000400000000000080008080008022000000880080000000000000000000000000002000000000440000400080000180000000000020004000000002002000110004010200000000000000800000020040100000008000000000001000000000500000000009050000004000000000200000000020a0002002000000000000000000000000000000010001000000080000044000001001200100000004000020800001801000000000008000040200000020008888008006004000200800000020000000000000000000000000010080800000002000020100002008000000402008000000080000008080000000044000400000000100000000010000000040000000008404000000000400000000000010000000800000800000000000800000000000000000004000000000000000040000000000000080000400800000820c010000440004002200000000000000000000000000000008000000004000000000200010048020000002000000000001000000000010080000040400000000000000000000000000000000000800000002c000028000002000004000800000000000100a00000000061000440001000000100002000000000001000000000200000000800000800000000000002000000000000400000000200000000200008000000000000000000000008000000004000104000000001010800000000000004010000000000000000002000000800001000000800000000020402842002808000400800200000000001401000000002100000000000000000000000000200008000080000000000000000200000000000000000000000021000000100000040000000001000100000000004020008000000000000800000000080002000440010000400808000180802200000800000000000000000000000004000000000000400080000010001000000080001300080002000000010001000000400000200000000000000000010800004000000040802000000000004000000000000000800000000900000040000000008000000800102000000400000000000040000280200000000040000010000000c08000400010081000000000008200000000200000400208800000000000000000004000000000000000200008000000000000004200000000008000100080000000001000000200000000c0000000000000000000011010000000001000804000000000000000000010000208000000000000800200200800002000000040008c02000000000000008080000002000000000000001804000000080008200010001001000020800004002000000010000000000000080000010000000000001000080400000000000000000000001000000000000000040000000048000000310000000000000a0050008001010002080000008000000000000000000000000002000010000400000000040000008000008010004000000004000000001000000000000004000000000100820000800000000000000008000000000000200000000000000000112100000200004000008800000000000000000000010000004020000004000000040000000000040410000000000000000000000000000004010000008c0004200000000040000020000000000000000000000010400000000000000000000000000000000000001200000020000000000000000000010000000080100000000400100000000210000000000000201000002408000000002000000400000200000000000000900010004000040000000000000000000000000400100100010000000000000000000000000000000000210000200230000001000002410000000000042000040000000000008084000000200000000000000020000020000000800000000000000000002000000040000008000000000021000000042800000000000000000000000000001080000000001000100000010200000400000000000000000000020400000048000050000000000000000080001000000000000000000008000040000020080000000040800104000000000000000000a0000800400001000000001000000000000280000004000001000010000040400000000800201000000002000a000400004000020100000000000000000000004900000200000000000000000000000000100000010000000000000044000001100000040000000000000000000000000000000000000000020000200040040080000010004010000000400000021004002000000000000000000000000000010020020010000228000000000000080000080000000000800000004000000002200000100000000000010400000000000080000000000002000080000108008000000000043028000000100000220000020200024001000000100400000000000000010001000000000000400000000100000800000000000202000080002202c00000000800000000120000000000000000004000000000408000020000000000008000000000000000000800080000000000800000000000800000000000100048000000000200000000000400000200100000000002008000000000000000000000801080000000000000000080000000000000200000000000040000000800040400000000020100400000000020000000080000000000010000000000000000000000000000040020020000000001020000000040000020000000000000008000800040300000200000000000000400000008000000000290000000000000000000000100000000000800600000480000080000000000000000004000000000001000002000100008004000000000000000000000000000000000000000000000000000000000000002000002080000002001000000000001000000000000000000001000000000000800000000000400000800014000028000090100020000000000000000000800000040000000001000000000000002001000040000000000000000000080000000000000801000080000002000000000001400000000020000000040000000000000104000000000801000200800000040010000000000000000000000000000000008020000008000000000008000020000003000000000000000000000020001000020000000000000000400000000c000000100000000000000020000000000000000000010022000000000000008004400000001004000089001000000000000000000000000000084000000000000080000100000040000000000000040000000000000040000600000000100000000400020000000040000000000020000080000000000000000008000000020800040000000020040000000000000100082200001000002000020000000000004802000001000020000020000010008004000000000000000000000000000020000000012000000000000040803000000018000000000000000000000800000200000000600200000000000000000004000000004000800001000000000008080081108000000000400c00000000000080000000000001000000000000000060000040400006000000800000000000000000000800000004000002000000000002400000080000000000004000100000000004002000800000000008000000000121000000000000000000000000100810000004000102009000800000000400080200000000000020408080800800000000200200000000040000000000000000000000800090200c400000000000010800000000002800000000000000a00400000002000000000820000000000000004000000000040000000000400001080000000000000000000000000000002000000020000000000200080001000000810000000081100000c000000000000000000000080020000048000000000000004000000000000000000000000000002000000800020000000000040004004000000000000400000000000000010080000020802000000200000000000810000000000000500000000000000800002020001000000402400000000000000000400008000000010000000040000000000000000000000000001800000c000000000000000000000000000000000000009004000000000000080000000040000024000000000000000000800000000000000000000002000004000100100080200000000000240010000208000000000000100000002000020000000008000002000001000000000000008100004000008008000400000000400000200020080a000100240000020000000004104000000000000000000000000000000000040000000000000400000000000000040000000400000000000000000000000080000120200000088000000000000404002000800000000000000000040000400000000104030000000022410000000000082000000000000000000000000000000000000000000000000401000000000000000000100000000001000400200000000000001000808000400000020000000000000000000000002010000000001000000000000020000014000002001800140000000000008000000000010008000000000000000000002400000000000000000000018000000080000000002000000000040000000000000000002100000000000000000008000084000000000008060000000100010001000020000001804000800000000a002000000000040008000000000000001000000008000004200000020000099000006005002004000000200100000008000090000000000000000000201000000000000080000000004004000000000000000000000000002000000000002000088000000000000000000000000080000000000804000410000000000000000010000000000000000100000000100401000000200008000000000800000020000100000000000000200000000000040000000000000000000000000000000000000000800000002000000000000000000400000088008402000200000002000000000000000000008000000840000000100000002001440000120000000400000b00800800000000000000000000000000000200002000080000810008000000100200000a00000008000000000000080000000000000000000010000100004000000000000000000080000800009200008000000000002000080021000040000201000100000248022000000000200000000000001000000002000020018000084000120041880200000480008040000090080000000000008200000002000000080000209000000200001000000000008000000010001020080000400004000004800010000400002000000002000400040020080000000000000400200080000000000010000000001000400080100044080480000420900000000000020000820001800040000000000000000000000080000800000000000000000000400020000000000000080400000180000000000000000000000080000000000000010000000010000200080000100000000a0000000000004020040008000004000010840009020000002000000000400401000000800000000000100000000000000000000000000000000040000008000000002000800000000002000000000020000010000000000000000000000001200010400000004000000000000800000000000000000000201402000000000a00000020000110a00000000000100000000000000088201000000000400044000001880000800000000200000800400000800000000008000001000420000000010000000000010000020040200400000200004001000000000012200000400002000000000180008000200000200000000000040000000000000000000000001018000000000000000100000200000020040000000000080000000000840000008000040040000000000000201000000008000000900000002000001000000000000000000000400400008000000000004000001000080000000000000000000001000000800010000000000000000000080001000c4000000000000000018004000000000000000000000000040800002000000002001000000000004000000000000000000000000000080000000240000100000000000000000100002001000c000000001004c00000204000000000000040000001080000000002000a00000000000200000100000000800000400001100000080000002020000000004000000000000000000000010002000000400000000000000000000000400000000000000008000000004000000000810000400000000000000000000000000000000000400000000000280000000000000000000000080000020000000000800000000000008000000c00010020000000006000005000100000040000800000000000000004000001000000000002000000000080008000000000201800040000040000000400001000000000000000000000000200400000000040000000000000012000000000000000000000008000000008000002000000400410000a0200000000000000000000000000080000480000000000201a2004000000030008040000080001000000001000000208000000004000010000000000000000000000000000080000820000000004010030000000000000000000000000000000000000000000800010000000002000000000000000000000000000000010000000004400110000000001000000000000200800000002000000000000000000100000000000000000000000000000000004001000000000001004000000000000800000000000000000000000000000000000020002040000000300000000020002000000000010010800000000000000000000028001000000000002004000000000000000000000800010006000000000020000000000004000000020010000000000000000000400000008000000000000000000000000000000200000000080000002000200000000000000200000000800010000000000000000c400000062001809800000000080200000020000080000000000200002000088000080008200000000001000000000004104000000000000000041000008000000000001000000000000000000000000000004000000000000000000000000040000000001004000001000800000000308002000000000000000000800000000000000000400040420000080000001080000000000201020000000000000000004000000010200000008000040040000000008004000002040000000000000000000000000000000000000008000000000000000000000000004000210000000000400000200010280000000000000041000800000400000000080000004010000008002000040000000c000000000000000000000000000080000000000800000000000000000000000000000020000022000028000000000000000300020000000000000000001800100080000100000100000040004000000004000000000000000010000000002020000000001000000103000088000000008040000000009000000000000020000000000104000000000000008004100002000000000000020000000000000018000000000040000000000000004000000010000000001000000000000000000000020000000000001000000000000000000080000000000000000000000000004400020800000020000000000000000000000040000000000000000000000000000004000200000000000040000008200000001000000020080100000000000000000000008000000000000000100000000000000000000000000000000001000000000000000020000000020000008008080000080420000000000000000000000001000000000000000000000000000000000000040000000200000000000000000004000000018008402000000000002000120000000000000000000204000000000000000000100000000010040000000000000800000000000000000004001080000004000000000020002000100000000000000000000000200004008000000802000004020000040000000000000000080000000000000000002040002000000000000000000400040000102000004800400000000400000000000000000008000000000400000000000020000800440000000000000002000400000001000000200000000000000800000000000100000000000880800004000000002000000000000800000000000000020000000000000000000002001000200100040000000000001800000000000000010000000000000000000000000000200218000000000080000000000000000c000090000810000000000080000000000400000000002000000400200002000000001004100000000000000000001001000010200011000000001000004080000004000080000000800000000000000000000000800800000000000000010000000020000000000000000000000080000000400000000000409002000000000202000200000080000000000102000200000000002000002300008000000010000082000120200008000000000000000040040042000000000000000000800200030000000020000058004000000208000000000100004008000400000000000000000000004800000000000030000000000002000000000020000000000000000000000006402000000000000000000000400800000000000000401000000040002000000000000008001000010001100000000000010000040000000000000000000000080040000000080000000010000000002000000000000010000018080100048000004020200000080000000000000100000008000000804000000000000218000000000002000000800000000000000000000000000000000000000040000000000000020000000000000000000000000800001000000000000000000220000400000000004400000000000010000020100000000040000001000000008000000000c000060000000000002000080000000a0220000000000081000400000410001000000000180014000000000000a000000000000400000000400000000041080082480000000000080000000200000000800000000000000000000008004000000000000000000000000000020000000002000000000000400000080040001000004084800400000080480480100000000000000000000020001000000001000200000014020100000000000000000800001000000000000000020000001000088000800000000020000001010106001000000800000200000000008000040004000000000000001200000100020000800840000000000000000001000000000000000000000000080000000000001210000000000140000008030a000000000040000000000000000000000100000000000040000000000000006000008000000080000000004000200010000020021000000000000080000100020010000008000002001000000000000000000000800180000000000004000000000800005180000020000000000000000000000000000000000000020000000000006000000000400000000000040000001000020000000000040400000004000000018000008000000000100000041000002000000100201000000000001880000004000500000200010000040000002000000200000020001004000010002000000000100000000000000410040008002081001010200c002000900000000000000000000000000000100000000000800480002000000004000008000000008001000000000000000000040000200000010000010980000000000100000000a0000004000000000000000000008000000000000000004000000000000000000000400000000000000000000000000000008000080000020010000000000804000000000000020000000008000000000008200008000000000000000040000000800000000000000001000000002000000000080000000000000000000000000000000400000822000000000002088200000000400000000040000008002000000008004040080010100000000000000000000001000008000000000000040000000000000000000000000000400000500000000000002000000200000000000000000000000000000000000400000000000010000000000000000000001000002010000080e10001000080080000000400004000000000000000000000000000000000010104000000000000000000000000000000000000008800000000000048000000000000020000000000044000200500001000000000080000010800001000001000100040000000000000080000000000040b00000000804040000040248000000012800880000000000000000000080000000000000200000000001040000000000040000040000020000000000000200400200000000040000101000204000000000040800000040000410000800001020000000000000400000000000000000000080020000010200000080200004000018004000000000000800000000060000000800100100000000408c200100000000800000200000000000000000400000000800000000210000000020000000000000000000000000004000000000000000000100200000000000000000020400000800003430000000000000000200000080004280000000000000002000400008000008001000040004000200001000400000001000004000000008000000000000000000000000000000040000000000000000040480200000400000000000000000008000000000000000000048040000001001000000000000000000104004000000000000010000000031002000000000080004000000411000000000008000010000000000800000100000000000000000000800000000000000080000101002000000000020000000008000000000000000000000000040000180000000100000a01800a2080004200000000002000800000100000002000000000010400080000000000000601000000001040000000000001080000400008200000000041022800200000004000000800041000000100000200008004000020000020000000000418900041100000000000000000000000000000100080100800000000002000008000000000008200000000000000000000000000010000000000000002000000800000004000000000004000420000000000000000000010000000000000000000000000000000000000010000000000000000010008000080080000004000000000000000000040280000002020000000000000000000000000000000000000100000000000000001040002000010085000000000000800000000000080000000000060000000000100008000000000002000000000000400000040000020000000001000000000000000000000008000000000208000000000000000000000880000000000002000000000000400000000000000000000400004000000020000400000000088000000001002000000000000800001110000000000010000000001030000000000000c00000000000000000000240000000000002000000000000200100000000000000000000000002200000000000001002080000000004000001000000800000000200000000000000400000008001000000000000000000000000000020000040000000000200202040000000800000000200100000001000000000000000000000000100000020000000501000700000182000000080000000608300000000000000000000000800000000000000000000008000000000000000200000040000000000000000000000000000000000100800000000000088a000000000000020000000001004008000000000000040000000000000000100000000000800000042000000400000000000000000000000000000800000000040000000200000100000000001000000020000000000000000000000000000001000800000200000000000000020000000040000000040100000000080402000000100040000000000400002000000080000000000002000000000002004000400000000000000000000000000000010000000000100080000000000000080000000000000200200000888000000000004000000000000000000000000040000000000000000002000000000040201000000000002000100000020080000000000080200800000010040000000000000000000000000000002002000000000000000000000021002000000000000000000000200010000000000001000000000100000000000000000000000000100000000100000000000000004000100000000000040401000000200000000000002000000000000800001000c81200200000000004000002000003000080008400002000000000000020000000004001000200000000000000400000200000000000001800000000000028000000004400000010040000000000020002010000000004040000040000000080000000000820000000020000080000000000010000800000000000000000001000800000000400000000e00000000000000024000000000000800000080404028000000000000800c020000800000000004080020020008040000000000020000000000000100000000000000000000000000004020000000000010088000000002010000000000010000000000000000000000400000000020000000000000000000000000001000000008000001000000002000000000000080000030000000000400000000000008000000020000200080008000000000000000000080004200000000000000000000000000000000000000000001000000004001000000000020000000000000040040080000000000000000000000004000000100000000000000000000604001000000010200000001000000000000000400000000000000000000000000040039002100000080000000000000000000000000000000004000000000000000000000000000000000000000e020000000000000008000020000000000000000020000001810020001000000000000004000001000000000001000000000000000c01000000000003000000082000600200080008010800000001000000006000000200000000200000000000000000000000040000000000000000020020000000000000000000000400000000000000000800000000040081000000000100100000000000000000040000080000000000001000400000000000000040000800000000000000000000000400000002010000080000000080000c00500000000000400000000000004000000020000000000000000000000000200000000001000000000000200000040000000000000000000000000000000000000000000100000000001000000000800020000000000000000000000000010000400000041000000080004020000000000082000000008200000000000000000040000000000000100040400000000000000000000000000000000000000000000000000000002208000000000000800000040000180040400000000008a0040000120000000010000000000002000800000070000000000000000000000010000200000000100040000800040000004000000000004800000000000000000000000001000800810000000000000000001000040000008000500000000000008020000000000000024000000004000000000000001000000004041100080000001000880000000000000000004000000410000000002000000000040008000000008001000002000000009000000000000000010000000000000000000000000000000000840000000102000002000000001004400000010008000000002800000000000000000000000000000040000002000000820100000000000000000000400000000001000000000000000010000000080000000000000200000001000040800100800080000000000000000100000000080800020000100080000000000000c000000010200002000000010000000000102000800000000004806000000000802400000000000000000000004080000000000000200000010000040000000000001400000000000008000000000400810024000000000000200080000000000000002000000004000004040000000000000000000020040000000000802100000000200020002000020020000008002400001821000000000000000020000000040000000000000400001000000000000001090000000000000000000000280000000000200000040000000a00010400000100000000040000000000800400000004000000010100000001800000008000000000000080000000400000000400000004800080000000000204100000400020010000000000002000000000000040000000120000000000000800000440200000000010000000000000000000408010000100080000040000000c00018000006000008000000000020080000000080000000000000a00000000000040000100020000000000000008000080400000800000004000000092000000100000000002000010082010000020000000084000000000100000000000002000000000008040000000000020100000200204020000000800002100000000000000001080000040000000010000000200000040040000100000020000100080000400000000000000000001008000000002000000000040000000248001090000000002001000000000000000020001000000000000000000000800002380000000080100000000000800000000000000000008000421000000110008000010000c400000010000800000000000040000001000000000080000000000040200000000080140008000000000000000000002000000000020000080000000010000100004000000000084410000000000002000200004000000000800000400040000000200000200000000000000c000000200001180000000000000000000000000080000000000000000040001000008080000000000000200000000000040000010000200004000010000400008000440000000020208000000000000804000000000000000000000040000020000020200004000000100080010000000000000000000000000000000000000000020412000000000200000000030000000200000000000000004000000000008000000480002120022000000104000000000000000002000200000000008424000001081008400008004000000000000800010400000400000400040000000000000010000000000000000004000000000000008000008000000000080000000000000000000000000010000000004004080002000000010000000100002002040000000000800000100004000000000000000100000008000000002008000080200000000000040000000000000000000000080000000000400040000000802002020008000000000000000000000000000040000010000800000000000000000020001008000100410000000000000200000000000000000000000000000000000400002800420000000003000004000800060000000100000000000000880000000000000000010001020000000000080010000200010400000400020000000208000200000040000002008040000000020000000000900000001000001000800400002000009000020000000084000080280000c002120001000000400000040010000000000000040000000000400000101000000000000044400000000000c00040000040000000000000008000000400000100000000000000000000000102800000000008000000101020000000000021000000000000000000000002200000040000000010030800000000000040200000040008000000000000001004000000000000000010000000002001000000000010000000000000000200000002000000000000200004000000000000001000000000001000000000000000020000000100008000080002400000000200480a0000002000000000000001000000002000000008000081010012000400000000050000200020048000400000000000000800000000000000200060000000100800000000004110000000000000040000000000000000000000401200000000000000000000008004000000000000000000000000002000000000100880000000800004220000060000010000000000002000000000000000000000000c00000080000001000000000000220001000000020000008000000000000000001000080000000000000000000201001000004000000000000000000400000000000009000080000000000000000002010000400000000100000000000000480000000000000100000000000040000000000000000000200800400000000000008000000010000000000001000104000000000000000020000000000020000000000001000000000400000000000000020000000000000000000080400000000080000000000000c0200080000001000000008000000200020800400000000000000000000000200000200100100000001000000020000000000000004000000000000100000000000000401010000040080000000000400000010080100000000000000000001000080200000000480000060011800c00004000200000600000000004000000100004001140000000800000140000000000022080000000000080800000300000100000020000000020000402000800080000004000018024000000003102800000000020000000200000000000000800820001000300000000100000001000000000040100000000000000000000000000100100010008040400000000000080200000c10000000492008000000000000000000040000000000200021000800000000000000010000028040000010000000000000088000800000000000000000000000000000000000000000100000000000000800000000000200000000000000000000000000000000008000001000000000400000000040020004002000000000000000080001000100000008000000000002400200100000400000001000020020000000000400000100000040000000008000808000000000001000000082000000000180000001000000000000000000000000000100000000040010000000802100000008000030408000044000045000000000041000588080000000000060001010000004000000000001000000800010000080000400010000200000000000140100000000000000001000008000200000040020000000020004000000000080000000180000000000020000000040000000000000200200040000020020000000000000000200000000100200800000000000000000000010000200200001040100000000008018000004000000000000002200000000000000810000000000000000000000002000000000010000040000002000000000000210000010040000000000800000000000000000000000000008000020000000000000000c8000000220000100000000000000040000001020000000000000000000040000000000040000000000010000000000000010000100000000008080000000000000c0000000010000000000002081000800202000000000000000000000010000000000000000300001000000000000004420000000000800000000000000000000000101000010004000400000000000080000000000000000000000000000001000000000000000000008020010110020000000200000000000000800000040004004004040400000800000040000000000204000808000004000200100200002000000c0000000a06000000000101008008004400001c0040000200000408000000000200000000000008000801050008020000000080004000040900000000000000000000000002000844000000200020040000010000000100000000000020200000800000000100000000000000000000006500000000800000000000090404c000000000010002000000002000000000000000900000840401100000000000000002000000000000000000000000900000000200008100000000000000000000000000000000002400800080010000000000220000000000448000000080000000000040002002010000000020000400000040000000000000000000000000020001000008000000004080004000000800000804000020004000000000000000000800000005000000000100010000000000004000200010000400800080000080200100000400011000000002400002000000000040000010008040012010008000400040000000040000000000000120009000008000000200020128000000000024400000000000010000000000800044024040002000004000000404000010000000000002000090000000020002000008000080a08220000050001000010010100000000000100000000100600000000410040000402801000000048020280005008020000004000404040000000000000001200000000000004000000200100c4020000000000004000000010100000000000010000004000004000000000000000000000000400010006010000800000000000800100000000000010000008000002000001100000000020100000040000088000000020000000400000a0220000008000000000808020000001000024001014000004000200000000048000000000010400000000000001800000000001300000000000000800000000000000000000000000000008000000400000004000200204000000100000000000000000004600080002000000000000010000000004091000000480000000010600a000400180050010001004000102000200000010000800000600000000000006100000000000000010008000040041000000000800200000000000801800000000100104008022000000800004000000000000000040000000024000000000000004040001c004000100008888000030008000000000011000000000040000800004000200000000011000040000002024000100000000800000000400080000002001000000000410220000000000080000040008010200400c1000006101004002800020600001000018080008004000010200000c0020000000000004000000000500000000080000000300000014800860010000040000182040008000090009000041000241000000002040000400000008000000400001001000002400000000000140000080000002000100001800000a00000000100000400000000001000002041000000100000100000000100020000000000400000000180083000004200000482000000800000600010000001a40000000000000000000010000020000202000000000000040000000000004200008000800080020010000000000000000000000028080800000000080000000002011000000000000020000201000000000000400010000000001200001100000204000004001000000000800000000000220000000000100008800010002402000000100088020008000001000005000000000000000000000000060000000000000000001000000400002000000020080008000000000011000000000000040000100400208024000001000800000000a0010000000000000200000004000000000100010000484400002000010000000000000040000000c0000000000000000c000008800003000000110000004000020000000800000000000000000001200000000000004402010008000100000000008000000020000000000000000000000001000000000000084000000000000202040020000240000220000022000800100000000002001000040040402000000000000004000000000000000000100000000000000000002000000000000000000000040000000008000000800000100080000000000000800000000104100000000000000001000000400004000000000000001000001002009000000000000000002000020000008020000000000000000000000000000800000000000100000000000200000000004000010000000020000000000108084000000000000400000000000800000010000004000000000000040000100000000000020000000200000010001000000000008000020000000040000040000000000000000a000000000000000000044000080008000100000800000020500000001000080000001004050081000000820000000040000000200100040000000000000000000000440800040000000002040000000800c000000000024080000000000200200000040000000001200100000000008810000000000100000000000000000000000008000000200000000000008080000000200020080400000004100200000000000080000000000000000000100000000000000000040200000000000000002000000000002000011000000001000040000200120000040000000000008000000000000000000000000000020002004000200081000100800010000040000000000004000000008000100000000000000000000000000000000000000000000000000001000000010000000000000000000000000004000000000000100000000000000000000040800080000b008000020000000004000000800001000004400000100002040000800004400000410000010040480100006000100000000080000000000000200000000000040000000000000000000000000000010000200100a0000002300000000000000000400000000000008008028800000000100842008000000020400800400980100108000100000008000000401008000000080000000080000000000200100000000000080000000200800000000040002000000004100400002000000000000800000000000000000800000000000000100000000010000000000000000000000000000020000002000000000002000000000400000800200000000000000100000000000000000800181002200000000004000000000000a0000000004000000010000004000000000100000000000000020000000000000000004000001000000000000000000000100080000000800000000000008000000010000000000800000000480000100000400080000000000000010000100000081000000800202000200000000002000000600000000000000010000000200000000001000000000000000000000000400000200000040000000020200000000000000080000020000000000000002000800020000000008100080200000080410000000000080400000000000000088001000080040000000000000000000084000000200000801000008800000008000100000000000000000000000000000200020802000000020000008000000000010002000000000000000000010000000400020010831000000000000000000000200100000000000000000010000008000000000020000000000000000000000000084002000640000000000000000100000000010000000000000000000000201000000000000004010000000000880000000000000000000000000000000000000000000000000010000004400000000000000000001000000080200000000000090000000000081000000000000000000040040000020404000000000000000000000000004000000100000014000000000000040000000008000000000000000200000004000000000000000020000001000000000100000480000000000000000800000800000000010000000a0010000100000200000084042040010000000140002000601000000000000002000000000400000000000008004000200000020000000000004000000010000000200000000800000c0000000000010000020080800000002000020000000000000040044000001000104000800000020000000000000000100008210000100000000000000402000000020000008000000008001000000000000000400020000000400000000000000000000020000000002000000000000000000000000000000000400000000a000000000000000800000010000000000000000000000000200400000000200004000000000000000000000800000080000000000000020000000000000401000000000800010040080002000000000000200200000000000000200000002000000000000000000000000400080008000020000100010000000003000100000080104000c00001000004000000000000004040020020000000000000400000000100000c02000180000002004000000000410200001000400040000000000008000000000000000006140100000001008000000000801000000000000000000000800000100300000000802000002000000000030000000000000002000400000400000001008000000000204000000800000000000000000080000000000000000000008000000001000000000200100000020000040000000000000100000400000020040000000000000204000001400000000000002000000020000000800000000008000000000000000000000008100000400000000000120000000000000800000000004000004000000000000010004000000000200000000000200000000010000000000088000000480000000000000000000000100208000000004000000202000000040048000000020000000000004000000000000000040000008000000000000000000000800000000000020000000010000040100004000000008002010000000000002400000002400000020000000008000040000000080000104000000000000000001000000410000044004020040000800000008040100000000000000080000000000000000800000000000000000008000000000000000400400000000000000080000044000000060000000000000000008000014000800020001000000000020000000000004001100000002000000000000000004080000010010000000800000000000000000240000000000000000000000000000000800000000000000008000003000002000000000000000100000000004020100000000000210000400000080000000000000000001400000200000400000400400900000100000000c04400000800080000000000000080200000000000000000000000000000000400000000200020000000040000000000000100000010000020000080040000000000000000000004000000000020000000001200000000000020000000005001080042600000010020000000082002000000000000800a0008080000000400000000000004000000020000800000000400000000200020000000000000100000020000000000000000000000200000000000000000004000000000000000000000400000040000300000000000000006000000000000004000000000000000020024000000000010080000000000010000040800000000000000000010000001000000040200000000028002000000000000200000002402000000082000004400200000008042000000100104000000000000000000000200001010101000000001000000000000002000000000000000000200000003000000800000000004002010000020000404002400004801000000000000080000000000000000000000001000000001000000000000000002000000000000000c000000000200000000000000000000004000001000001000000000000000000010000000000080000000001002109018000000028000000010001100000000000000800060000000000000000000000000000000000000000000000000000000000010000000001000800000000000000000400010000020000000010000000200000040000000000000004000000000040000002080040000000000000002001200004010000020000000000001000001000000000880004040000008080810000000000000002000000000000800040000000000000000000000000000000000002000000000020000000000000000100000000000000800000000000000002000041000000000008180000000c10000002000000000000200001208000010000000000000422481000000000000008000008200000000100020000000080400000010000080000000000000810000100000000200200500000001800080000000000000200400000000000000000020000000b020000001000004000000000000401000000000000000001100000001800080500000106004080000000c10000000000000000010840000000044002020000000000401010000000000000010010040000000000000000000100000000000000000000040000008800000000000080000000000040000000000002008000008000000004000000000042010000000a00002000000000000000000000001000000000000000000000042000200000000000020000000000000000000010000100000000000000000000100000000000000000000000000000000000008000c0000600000000000000800000000000020000000000000008004000000000000000000800a2000000000010000000008100010400402008000000221000000000000200000000000000000000080000000800000200200000040040000000000000010000001000000000000000100000100000000000000000000000000000000000800c10000000423000000000040c0000000000000000008010000000000008040000001080008000000004000200001100801000000440200000004020000000004014800000000002110000000000050000000000000000000200100004000000010000400000000000200000000000000000000000000000000000000000000000000000000000000000002400000800000800000020000000000000100000020000801000000000000000044000000001000000000000400000000000800000004000000000000000000080000040000000000004010018000008000400000000000002000000000000000040000000000000000020000000008000400000000100400000000001002000000040000000001000020000000200000420000001800000000000100000000000000000800020000000002000000000800400000000000000000000000002806080000000000018000000009000008000000120000000000000000400004200000011000000000000200400000c0080000000008004000000010020000000000024000000001000000000000000000000000000000100010000000000002000000000800008000000000022001000000000000000001000000600000000000020000008000100000000100000000000000000000002000000000001018000000042000008000020000000800002000100400080000000000880060000000002800020040000cc00020000200000010210000000400000000040000080000200000000040000008000003000000000000000004800004048000001008002000200200000000000000000000044000000001000000000400004000040000000010000000000002000000010000c000000000002000000000000008000240000001000000000800000000000000000000000000000000800000000800000400000000418000000000005000000000280240000100800000000000008000000000000404000000040000000000000000088000000000000202000000000040000000400022000000000200080808000000010000000000000000000000000080000000000000404000000800000000001000000000000000000000000000000000000000000000000000000000000000000400000000100040000000040080040020000000000000000000000001000000010000208000001000002000000000000000000000000000000000001802000200000000080080000000800000000000000000000000000000800000100048022000000400000400000080000000000000400000000000000000000020000000000001080000000000000000000008000000000000000000040001000000000080000001000000200000004020000008020000000000040000010000000000000000001000000000000000800000000080000040000000000000000000000000400000000000000000000040004000400000004000000000000000008000000001000000000000000000000000040000000000000400000010000020000200000050010000000000000200180000000000000000000000000000000010000000040100100000000001000000000000000000200004410100000001000000010000822482000000000000000000000020000c0000000000030008400000000000000000000600020000000000000000000000008000200000400000006000030002400004000000000240000000400000000041000000000000001000000001000044100000020010000000000000040100004000000000082000000000020003000000600080000000000250000000000000000000800000000000081000000080800004200000018000840000000004000000000000000040000000000002700000000000020000000040004000080000000000000000002010000000000000000010200000000000000000000100004000000002080000000000000000400000000000000020000000000000400000000000000000400000000000000000000000010000080008004040080000000028002000000000000000200000008000000040001000000004100000000080024000000000001002000000000000080100000800012000000010000008000000000011800020080000082000000001001400000000002000000000000000000000002000000000200080000000000000002002000600009800001500104008000000000000000020000000000000000000000000020000240100200800400884000800000100000000400000000000000010020000000000040080002000008000020018800000000001000000000000000000000000000800000200000000040000000000000000012000801000000000000400000000000020004000000009000000400000000000000000400000000000000000000001000000000000000008002000000000000000000000000000100010000000000000000000400000000004000000000002080001000000000000000000400000100008000008000140000002000000000400000000000010000900080000000020080000000000000000000000000000000000002001000000000000080000000000400008004000000000000000000010400000001000000000004000000000200100000000000012000000000200000800040000000000000000040000000000000000001000000000000014000000800000820000800000101000200000000000000001000000000000000100000200010000008000000000802000000000080000100400400000002000004000000008000000001000010100000000000000040002080000000000000000000004800000000008000040108000228000010000004000000003000000010010000400000000040204000010004000412000200020002000000200000000000000000000000040000000000400000100000000020000c0108000000008001001000000100000100000000000040000001000000000404000000000080000000000000000000000080000000004800000000000002049000000000400020010000000001000000000000000002000000000000000000000401000000020800100000000200600011000004002010080000810000000000000000000800200000000200010000000000800000000002900420000000100000012000202000006000004000000000000000044004010000000020004002000001000000000000004000104000000c00400000000000000000010040000000000000000000200000000000001000000000000000800080000000000000000008040000000000400100000000000000000200000080000004000000000000000000400000002000000000010080200000000000000000000000000000000000000000001900080000000000000000000000001000000000000000800000020000000000000000000000000801000000000000000010000000000040080000000400000000000000000000000000000000002000204840000200000000000000000000000000000020000c000000000000000000000100008000200020000000100000000000002000000040040008000000100001000001000044040000010000080010000000002802200110800000000800000000000800000002000000800000600000000000000008000000000000000000000000801000004802008004408020000000800004010100000000002080040000000008000000020001000000000000000000000000800800000000000000800000010010000000008001000000000000000000000000000200000002000004000000200002008000000000000000000000000000000004001000010000010004000002000041800000000000000000000000800004004400000000008100000000000000000800010000002000000000000000000000000002000000000000000000000000000000c00000000000002010000000000000000000040040000002000000000200000000000000000000200100208008002000000004000000000090000000000000000000401000000000000000000000400000000000000000000000000010000400080000000000000000000c000000000800000000042000004000100000000000084000a000040008000002000000080008000200000000000100000042000004000040000000030000020001086000100021000010080400000002000280000800008840010000020000020000000000000000000000000000000000000000000008100000010000020000000000004002000000000000004000005002000000000000000000000008000000000000000002000180000000600000000000000000000000000400000000000002000000000000020008000000100000480000000c000000080000000000000040020000002000000001082000000000010000000001000000000000020000000000200080000000000010000000040000804000000010000000000000000000000000000800008000000000004000000010000000000000001000000000000200080006000040000000010000800000002000080040000000000024400000000008000000000000000002800000000020000000000000000200000100020000800000420000100408000002200000000002000000000002000002000000000000000000000000000000000000000000000000000000000004008000000000000020000000024000000000000000000090800000000000011020000000000000002000000000001000000200000400000000024609000000200000200000000000000000000000000000800000040000000008000800810000000100802800000010000000002000080000000000000000000000000800000001100000000000008000004100000000000000000000000000000020000000000000000002000000040000000040000000000008000000800000000000000008000000000020000000000100001000000000000008000000004000000000000000000200000000000000000000020000200000000000800040410040000000000800000000c0040000000200000000000000000040000200001000001008000000002400000000000000000000000000000000000003000000000000010000008000000000000000000000010000000000000000000000000001000000000000000000200200012400000004000000000000000020000020000000000000030400000000000000010000000000000000200200000000000000000020200000000004000840010000000900000000000140020000000002200001000000000000000000000000004030000040000100000000000000000020000001000100000000000000010000000000000000000010008000000000100000008001000000000000000000000100000000800000800000000000180000000000000000000002000008000000040000000800000010008000020000000000480000000000080000000000000000000000000000000000004000000001200080000000000000000000108010000000000000400800000000080000000040000000020000400000000000200000000000000000000000000100001000000018040000000000048100000002008004080000000000000000100000000000000080004000400400000400000000000000000000000000000000010000000000000200040000000050800000002000100000004000000000000000000000000000000000000000080400000000000000005040000000000000000000004000000000080000006000000000000000000800000400000010000000000000100008000004008800000000000008004200000000a000400000000080000100000000800000000000002001000000000000000000000080000000108000000000000000000000000004000000000018000000100000084080020000020010240000200000a400000000000080008001000000200000000000048000001000000000000000000000000000000000000000000000a000000800008000000000000020001000000004000000000000000100000000000040000001000000000000002000000000000000000000081000008000000200001000000040888000010000000000000002006000000400400000020408000000000000000400000000000000010100000000002000000000000000000000000000000000000000000000000000000000004000000000010040020000000000200000000000800040000040000000000008000800000000000100000000102000040000000000000000000100000000000000000000029000800082000880200000a000800000400c00080000000002000000000000400040000080020004000000000001000000000000008200200080000080000000800000000000000000800001000000000000000000000000000000000400000000000000000000000000000000000000001000000000000004000000000000000000000000800000000004000001000000800200000000004100000000008000000080001000202000000a0000000000000000000000100080000000000020000000010000000000000050000000000008000000000000000020020000000002000000100000000001000000000000000000000400000000000000200000000000002000000000000000000000200000000004000000000100020000100000080020000000000000000000000000000100000000000001000000000010100000000040800000002000000000000000000800000000000000090000000000004800200000000000000000040000800200002000000000000010100000000000000000000000080000100000004120000000001802000000000010000000000080000000000008800000000000001808000001000000000000010002000000000000000000000000000800000020000200000004000000000000010000000000100000000000000000000000002000000100220220000000014000000004000020000000000000010000000020000000000000000000200000000102000000000010000000000000820000000004000004000400000000000000000000000000c04000000000000000000000000002000000000000000000081000000002000000000000008000000000801000000000000000000040000000000000300410000000020000000200008000004000100000000808000008400000000000002000000000000000004000000000000000000000000000000000000000000000008000000000000000001000010000000000000000000000000000800000000040000000000010000000000880000000000000000000000000000004000000000000800002000040010080000010030000024010000080000000000000000200000000000400002000000c0200000001000020001200000000000000000802000000000100000002400000440000000000280004000000000000010000200000000000000000000000000000000000000000000400000000080004010002008000000001000000000000000000000000080000000000000000000000024000004800000000804000000000800000008000000000000000000000002020000800000100000000000020000000000200000000000400400000400020000000000000000000400000000000000000000004000100000000001000000000000000000040000000000000204000000000000000000000000000000000040440000000000000002000000040002000000000000000000000100000000000000002010008080002000000040c00000000010000004000000000000000201008004000000000000010000000000082000000000000000080028000004000000004000000800010002000000012400000002000008800000000010000000001000000008048000020000020400000000004400000000800001100040000008200000022480000000000000000000040800000200004400000000490000000000040000000000000100000080000020000020010000000040000000000080020000000000000240000002002400000800010000004000000000000000000000000400000000000001010000000000004000000100000800000080000000000000000008004000000000000000040000000100000000040000000000000100000000000030008000010400000000000000000000000000100020000000008000000004000000000000010000004000002000000002000014008000000030004000000000000100000200000000000000000000000000000000000000000404000000084800000000000010000000000804000000002000000000080000000000000000000200080000000008000000000080400000400000040000000000010000000000101000000000000000000000000020000000000000000000000000000000000000000080008020000000000800000100000000000200000000000000008800000000000000000000000000000000000000808042000000000000000000000000000000008001000000000000000200000400000000100000001000100000000000000000080000200000000000006000000000000c00200000000000004100010002000010000000000004000000000000000008000480002000000000000010000000000000040000000000000000000000c10001000080001000004001000080200800000000000000a8800000010008000000000000000010004002000000000000101000000080000000008000000000000000800000000080200000008080000000082000200000800000050040000200008000002000000800000000000080000000802080048000000000000400400020100000200000000000000000000001000100010010004000000000000800000000000000000000000000000400000000000001000000000000000004000400000101000088000000000000002000100000000000000020200002204000000000040000800000000100000001010020000000000024000000000000001000000000000000000000000400000000000000200000008000080000000000000000000000000000010000000000000000000000000000000000000003400001000001000108000000000000008100000020000000400000000000085001000000000000000000000000000000000210000200080000020001a88800000001100002000000000000400000010000004000000600000000000000000000208000000c00000000000000000042000000000000008200005000001000080004000000000080100000020000000010000180000000080010000000000001200000000000000000000000100080400000400000000000000040000000000008000000000000080080001000000000004000000008000000008000002020000000000040000000000000100000000008020000000010002000100000000000400000000000000080090000000000000120000000000000000000010000041004000000000002000000200000000000000008000400000020000000000410040000000040000080048000000001000800000000000002400000000000000200200000000000000000000000000000000000001000000000000004000000000010810000000000000000000010000040012000000000000000000000000200400000008020400000400000000000400010000c00100000040004000000000208000000010000080000000000004000000040000000000008202000040220000500000040008000000001100000800000220000010000100000000000008004000009000000100000000000000000002000000004200000000000000000000001000080400100000000200000190000140000000000000c0000000000000000002000002040020000000000000008800004004000000800000008000000000400080000000002000000000000000000c000000010000000000000100000000001040220000000000000000000000000000000020000002000000000000880000000000100204000000000004200001010000400000000040000000000008000002000000000200300000000000000000000004000000000000400000400000000482000104000001000002400000000000080200002000000000000000a00200000020000000000000100000000408000000000000200000000400000000004001004004000c002000208000000009000000040008100000000000000000000004201020000081200000000000000000c000401000000000088002021100008400002009001020100c0002400400000000480000020400000020000001000040008000200040000000000001300000000010020000000000040010000000008000000000080000000000000001000000001000000000004000020002020000000020000000200000000000000000000000000000000004002000800000000000000100000000000000c0120000008008004000000000000000080000000000008000000020000000000000020040000000000000000000000001000840000000000000800000000000000000001040000020400000010040000200000000000400001008400400000000020000000000000000000000000000000010000000000000010000000000000000000000000000000000000000000000004000000000800000000180108000000000020000000000000000400040000000000010080000000000000040000000000000000000000800800010000000008000000002000060000000001004000000000000000200000100000000080084000000000008000000000000002000000000000020010000020000000000000800000000000000000000000000000000000080000200000200000420000001000000000400000000400010000000000000000000100000000000000080004000001004800000140080000000000040200000000000000201040000040000000104000000004030008000000000001000001000200000000020200200002000000000000000000000000000000100000000010000210000000004400050000000000008000000000020000020060000080000080000000000000000000008002004200000200000000020000000010000080000000000010402118000000000000000000000000000008400000001000000000010200000000000000a0400800000010000000000000100200009020080000000000000000000000000000000000000018000000002000000800200000000010000200000000000120000000000000000000000200020001000c40000000000001000000000008000000100000000000000000004010808000800000000000001000001000048000c000000000000000000000400002000002000080024080000800000000000008004000000000000002008000001000000100000004600000000000803000000000000204000000000000000100000000000000000000020002000000000034000000000000000000000000100000100000002000000000000000002000001000000008000000400001000000000000010000000c000000000000011400000000002000008002000400080000008000010000000000000008004000002001000000000200104009000008000008000000000000000d001000000000000000000000000000000000000002800800000000002110000000000008000000000401020800001040000080000000008001000800010000000000000400000000080000001000000000000000040000000000000000080000010001000200000040000000000800000000000000000000040800000000000000000000080000001000000080a08000008040000000000000000000000c000002008020000000000000000000040010000000000500004000000020009820000000000004000010000010801000800000000000000000000000001000006000000000000000000800000000000000000000000000000400000000000000040000000000000000000000c00000020000004040000000200010006000000000008000000000000000000000000000080004000400000000008000400000818000000000100000020000000000000000200000000004001800860010040100010000000000000000000000000000000200121400008000000004000000000800000100010000000000000003000080000204000010241200010004040400002000000000200004000000000000008081000000100000000000000000000200040100004004000000c00004010000080000014000000004002001000000000000008008000000000000000800000004000800000800000000000000000000010008000100000000000000000400080000000010000100000400000000003000080000000080020a000000040080400000008200400020000000000000000004010400000000400001000000000000e000000000000000000000000000008008000000000000080080080418000000000000000002000400000000000000014000400001400000000000000c0000000000000000000000000000000800000080080002000000000600400000800040214020000020000000002000000000000000400000000000000001000000000000020600000000000000400020000000000000000000000000000000000000300200000001000c000001000001800000000000000000000200800000000001800400000800110000000000000000000000800004100000000000000c200000400000820000880000006000000000002000000000004200000080020000000000100000200000000000000000082002000000400a000000000001000000000000000140000000000000000000400000001000000800000040100440002000000000000000000000000a020000210000108020000000005100000000200c00002102800000200000000000810001000000002000000080000000000000000000100000000440000000000000000000000000050000000000000100000000000020800000000000100000000000100000000080000000000000030000000000008000000002200000000000100000200000005000000040000000080000080000000008000000040000008000000002002000000000208810000000001000000000000020000000000000080000000800010400040000020000004000000000000000000002000000000000000840001200000004000a00000400000004000000000000020004000000000000000010400090000000000400200000000000000001000002000022000000000000000000000000000000200000001004000000000000000400000000000000000100000002400200000000000000000080001000000000000000000400040000000000100084000008002400040000000080000100040000000020080040800000000000010020010000000000000000000004000000000800000400000040000001500000000000200000000000a8000000010000002000000401000000000000000002000010000000002880000000000040000002000010000000080002001000000000000001000000180000404000008008800800000400200100000000000000000000000000400220020044000000800000000000140000000000000000000008000000000000000000000000000800400000080000000000000000000010000000000000000000002040000200820000200000100002000000000000400000400001000000020004000040000000000000021000000000000004000000002000800400000000000000024000000000000000200000044000000001000000408200800000000000180004000000082000000000080080080000000040000000000080004400000000000000002000080200000040000000000000100000000000020000000000000000000000000001000080280000000000090100000000000000000002000100000000080000000000010000001800800000000000000000000000000000040002000000440040040002000000000200400020200001000882000000000000040002000000000108100000000000020010000000000000000000000000000000000200000000200020000000000004000000080000000000000000000000000200000000000000800000030000000000000000000000000000000000000000000000200400000018000001804000020000201008004000000000002000000080000000000000000000010000000002000000000004000000400004000000000000000000000000002100020000000000408002000020000000000000002000000000000100000000020000000004000008000000080040020000040000000000000000400000000020002000000000004008000000000001000000200000000000000000000000008200000002000000000000008000804000401000080000000020101004000000000000002000000000000020200000000000020000002000000100000000000000000020000010008080004a00000010000000080000040010004000008000000000002000008000000040000000000000001000004000000000000000000000000000000000000008000000010000000000000000000100000000000c0000801000008000008100000000400000002000000000000000080000000000000001000800200000000000000001000000000100004000000010000800000000001c0000000010000000000000020000000004000000000000000500800000000000000100400400c000000000000000400004000000000404000000000000000000200100040000000000000000002000400000000000000080000000008000000000080000000404110000010440000040000040020400000000000000000000002100200000000020000801008000000310000000000000080000000001000000000000004008000044004800000800000000000000000000000000000000000000000000121000000000000080000000000019000000000000000000200000000000020000000000020000000000000000000910008020000000008000000040000000000000020000000002000000000000004002200000100000000000000008080000000080001000000020000004000000000080800000000000000000004000400000000000000000000000400000000000000100000000010000000002000000400001000010040000080040004000000000200080000000080800000000000000000004000000000400008000000050020000800040000000800000160000000000021000000002400000080080000000000000040000000000000002401008800000000000002000000200000400800000000000000800000000000000100180000000000000000000000200000002000000000000000000000000000000000000000010000000084000002000000004000008000100000010000000004000000000010400000000000000000000000000000000000000000000000000000000200000000000000800240000000100000000000000000000000000100008010004000000000008000000000002000000000000000001400000000000000000000000000000200100080000480000000000000800000000000002000000000000400000000000020000000002010000108000000001400000000004000000000020010000000004000010002000000008080000c0004000004104000100000000000000000000000000000010800000040000000000000100002000000820000000080000000000000000000000000000008020000000000100000000200008000000020008000000000400000000000000000000000080000000800000000000000000000000080240020000008004100100000400000002000000000000000000800002000004000020000000000000000000000400801000000000000000002000008000000001000000100000020000000000001000008000004000000000200000000000000000000210000040000002800000000000000000000100000000004000400000000000080000080000004008001000000000008000000000010000000000000000000000000000000000000080100000020000000080000000200800400800000800040002008008000000000010000400000000000000000040000000000000000000000000024080048000000000008021000000000004000000000010000000000000000000000000000000000000010000020210000000001000000000000000000010000002000000800100001004000000000020001000000000000000001010000002200000000400000000000000000000200000000000001100000024000000000000000100000000000000000000000080000000400000000000000080000000000000000000000000000000400000000000000000000004000000002000100000000000200000020000000080000000200000100001000000008080000000000000000000000400000002000000000000000000000400000000000000000040000020000000200000040000201806040000000000200000000000100000000000100000040000000000000000000001000200000000000000000000000000010020000000200000088000040000090000000000000000001001000100000000008010040000000000002002000008000000020020000000000220000000000000000000002100010000c00008000000000100000000000000000100000000208008400000000000000000002000000008000040000040000000000000000040000000800000004000000000000010000400000000000010800000010000004200010000001000000240100001000001000240010000000000000000800400000040000000000000000100000000000000000020000001000004800000120000000000000080020000802010000000001000000000000000000010010000000000000000000000000000000000000040000010000000002001020004200000020000000000000000000000000400000000000000000000004000000000000000000000200000000000000022002080000801000000000000000000000002000000000000000002000000000000400400000000001000000000000200000201c10000000000800000000400002000104094000040000000000100000200000000000000880000000010100004000001000800000100000001a0000000080000000000000081100000000c080400000000000000000000400000000040400080000400000080000041002000000000200800000000002400000000000000030004060000000000000100000020040020000000002400000000000100000200000000000000000000000000004404400000000800000000100000000040000000082000020004100000200000004040000a000000002001000000c00001004000004000000000000100000000000000000000080000000000000000000000000002000000000100000000000000000041000000080000108000000000020000000001000000020000000000000000000000000004000200001200008000200000000010002001000000008000000000000080000020200000410000000010000400100000000000000000000000002200001000000000000000024000000002000000800000000100004000000200000000000810000216000000020000040040000000408000000000008005000000000000100002000410000000080001404000000000880000000000000000010000004000000400000040000400000000300000000000020000040810040080008080000090000000800003000000000000008000041204000000000000002000040000000000000100000000000024004000400000010000040000002000000000000000000000000200000200000000000000000000000000000000000040040080000000000000000000000002000204042000000000000000001000000000210040000000000000080000000080000000000012000000000000a00000000002000000000000400001000000400100000200100000008000000000040800800400004080000020020000000000040080000000000000000000000400800000002000012000080010000040000000000008000000000000000080000000010000000000008000000004000420000000000004080000000000000400000000000000800200000000200000000000000000800100400140000000000000000008000000008100080000100040800408202001004000000010000080000400000000080000000000000000400000000800008204000000000000000000000000100000000000000000000004004010000000000080000000000001000000004002000000000000080100000000000000000000000001000828000201000000800120000410000002000000004000000040000101440000000000009000811000100200000440000000000828800000000000100000000000000000800002000001000010000000200000280000000200000800000000001000000000000020000040000000000040000000000020000403080a00000000000040000010000000000000020000000040000188000000020098000000000800000400000008000400000000000000080000000000004201000000000070000000000042000000100000000000004000100400000000000000000008000000020000000000000000000000000100000000000001000000084000000010000010040000840002000018008000000000000020000020000000000000008000000000000000000000000000000000000000000000001010000000000000000400000200200000000000000000000000000008800020000028002800000000040400000000000000001001000008000008000000000880000004000000000080040000000000000000000001000200000000000000000004000001000000008000000000000040000000000000000000400000040000000200100000002008000000000000000088400000000004000000000000000000000401004000000001004010000000000002800000008200140030000000000000000000000800000000100002000000000800c00000000000006000000000040300000000000002000000000000400000000000000000000000000000021001002090200000000000100000000000000000000800000000a00000000000000000000000000000000000008000000020100000000102000000002001400008000000090000000000000000400000000000001100000000000002000020000200800000002000000000000000040000000000000100000000000080000000120000000008020000000200000000000000000000000000002001000000208000000000220000000004000020200000004000080000004000000000000000000000000200800000000000000000004010002000000000000c00000000000000000230000000004042800000000600000080800040000100000200000000000800602000000010000200000400040000000000000140000000000020400300000000001081800004000200100200002000000000000000000000000000000010008080000000000100000000000024000000000020000000000814008010000001000000020000000000100200000000000100005000008000000000000024000004000004000002000000000020080200000000000620802000002040000001040000000004002008000000000000000400000100000000080000000000000001002040000000000048900000010001020000000000000000000000000c000000000c00020000000001044000000000004000000000801016000000000000000000000000004040000020000000000000000500000004000001040000040004200008040000000000000000002100000000000000000000000000000000000000100000000000000080800000100800000400000000000000400020400000000000010400080000000000000008000000000001200001000001000008000000000000080809000000000000000000000000000000000140400000002000000000010840000000000002000000000020400000000000000000000000000080200040400002020002400020410000000000000044000000800008080001600000404000000080000100004800000000000900200040000040000200000210100000800000a2020010040010000008000000000140040000000100800000000020802000002100000400000000000000000000020001000000120000000020000200000000000000400000000000204000020200000000000000010000000020000040000400008008040000020019000002000000050800000000008000000000000000020c30280004000000000000000000000000000042000000000440000000000100000000000000400000080000080020000000000800000001000000000000001000000000000000000000000000000000000000000000000000000000001008001000000020000800000000000000000200000200000000000000000088000100000020000000000000000000000800000000008020040000010008090000010800000600200000000040001010000000200000000040000020000080020000000000000200000000800000000400002804000000000401200000000000001001000000000000008000000002000100000000000000000000002020010800400000000040000100000000000000002040000004000001000000000000005000000080000800020000000000002012202000400028000a0a0000001001810080000020000004004000906000000000800000205000800000000804000480840002a0200200400080010800800080000100100000000000000040000000000c0100001000000000040000050000000000000000000000000000000000010020000000102001000002000000000000800000000000000000000000800000000001000000000000004000021000100c02000000200000400400000001000000000000000000020000000000004000440004001004000000002000100000000000000050000010100000040000840080008001000000000000001000008000004000010000000000000000000002000000002000000000000000100000200000020400004000000000000000000000000000000000201000400000100100000208000000012001000000000000042000020000001021000000000000400000000000400000080000004020808000000080090000010000010040440000010008000010000002000200000000008030000100081000001004000000000000000000000000000002800000000000000000100080100008000000000000000008004000009000801000082004020000000002800000801010000000000440300000010000000000042010000000000001040000000008008010101800000008000100000000020000800100004000000000004000000000800030000400000002000400040100000000200000000000000000000000010000000000000040002000000008000000010000000000000000000000000000000000000000000000000000000000000000210000000000400000080200000c0000000008001000000800000000100004000003004000010000000000000040000000000000000000002100008004000802000000040002008000000000401000000000002000000000000000000020020004000000000800000100000008200800a00000000000040000000080000000000000000001000000000008000000000000000010000100020000020000000000004801000000400002080040000000408100000000000020000800000005000800000000008002000000000000410000004188000010600000000010001008400200200210000000d0000000000040000040010040000000800040000000000008040000000008000000000000000000000000000002000000000000004008000000000010000000000002008000004000000000004000200000400021000080080000008000000022000000000010000000000000000010010000100000000000020000100000000000008000000000000020108000000004010060000000000804001000000000440004000080004000840000000000000000000000000020000002084000002002000000080c00000000000001000008000000000002000014000000000000000008020000000000000c00000000800000000040000004000000000000000000000040000000100020000000000001000000100000200000084000000000021000008085000000000000221020000000041004000000040000100000800000000800008000000010000000000800440000000000008000000404000240000001000000000000a0000000000000400000008000000000004000000000000120000000000000020000100000000008100000000000000000000000020000000000100000000000010000000002600000000040220000000000000000000000800040000000008000000000000000001000000000040280000000000000001000000000000000040002800000008000000000000000004000000000810000000000002000000000000404008400000480018040000000002000000000000000000000000000000010000082000000010000000000420004000000008000000000200800009200000000000020000000800004080000000020010000400000010000004000000000000000000400000000002001000800002000200000000000200000000000000000000000000011000002000001004000040000004800040000208800001001000000000000000000000000000206000000000400002000000000000000000000000000020000000000000000100000880000000000000004000000000000000000040000000000000000000000000000800001000000400000000008002010000000000000000200908200040400200000002003000000000000200000002040000000040800040000000000000001800800001000000002000000000000680080000020040000102000080000000012010800000000210000000000020000000000040000000010220000004000008000000000080000000000000002002000000000000800002000000000008400000040800002400000100020010200020000400000020000001008000040000200020200140c0000400080000000400010000800000004210002000000001002000200000200000000000220800000000400800000000000100000000000000000000000020000000000000000000000000000000000000000000000000800000040000000000000100000000200000000000000000100000200000000100000000000800000000002000000400004000000000000000000000000028000060000000000000000000000000000000000000000004000000001000000000000000000400020010040000100000000000002002000000000008000000002001001000000000000080000000000081000000000000000000800000000010002000008008000410000000000000008000100000000000000000200000000800004000008004000010000020000002000024040000000004000800000080042002000000000001400000008400000028000000000010080000000000011000200000000200000000000000800040000000100000000000080000000104080014000008400000200001080100080000020000000000040000000000001000000000000020010000020000000000000000000000008000000000000004200000010008000000000040020000000108004000000000000020000400000400000000000000000000008000000000000120000000000000000800000800080000000000000004000000000004004000000000000000000040000000000000000000000000000000000800000000000100800000000100000000000001000000000000000008000000000000800000000000000000000000004000400000000010a40000000000000000010008010000008100000000000000200000020000000005010001000040000100000000000010000000020000000000000000210000000800080000000002400000000000400000004081004000000000000400000000000008000000090000080000000000200042800000000200004000000000003000800040000001000400524000401000020000000004000030000000800000048000084010000200000000000000800000001000500000002000000000000042000000004000108000000400021000000090000000000100200000140100000004000000000000020000000000000000000410000000000001a000000000000000000000010000000000000000000400000000002002000000000000000000000000000000800000000c02000080008000200000000800000001010000000000000000000008000000000000000000008000000000000000000000800000000000100000000000200000000000000002000000000000000000000800000004000100020001000000000000400000000400080000000000000000002000000000000100000000000000000000000000008000000400000000001000100008000080010001000000000000000008020010210000000400000000000000000080000000040011000000000000400000000000000000000000000004000080000002000c00000000000002000000000000400000000082000000000000000000400000000201000008000000020000000000010000000010490000000002000010000000800000000000400000000000000040000040000000000000500000001000020000080001000000020000042000000000100000001000000000000010000000010040000000100000000000000010200000000000000000000000000000000000000000000000000000004000000000100000040000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000030000020040000042000000000008800000080000000080000400000000000000000010000000000000000000000040000400000000006000400000000000040000000000040000000008000000000800000000000000000081000000001000002000000452000040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000200000010000000000080000000000001002000000020100000000000000004000000000000000000020000000040000000000400204000800000000000040000004000400000012000000000000000000008000402000a0010000101400000000020000000000000001040000000000010000004000000000140000000001000880020002000000000000000000000000000200000000001000001000000000000000000000000001002800000100000000000000000010020000000000000000000102000000000000000000000009000000008000002000000020000000080000000000000202000000000050000000000000010000080000000000000000000000000000000000000000000010000000000000000000000c0000000000000000000000000000000000000000010800000000040000080000200000000020020000000400000000280000000100080000004000000040000000000100000400000001000000000004000000000010000000000000000008000000000000000000000000000000000000000000000000020006000000800000200000100000000000000002000001000000000800000000000000020000400000000009000200000200000d000400000000000820800000100000010000000420000000100080000800008000000402040004040000400800000000000000000000004000000000900050000000000001000000000000000002000000000000040002000000000020000200000000080000000000401000000000000000022000000000000800000000000000000200400000000000000000000000000000000000000000000000000200000000000000000000104000010000000402000000000010000000000000000000000000000000020000000012018000100000000400000008000000000000000000000000000000000000000000100000000001000000000002402000004000000280000000000000000000000000000800000000000000000002008010800000000000080000000000200000000000000000006000000a000000000000010000020400000440000004800000000000000000004000000018004000004000004000000400000000010100010000020000011000400002000000001400008000000028023000000000008200000080000000000000200201000000000002410001000000000140184000000008000c8021100200008000000000000000000000000000000100000008000000011000000000008040000000000008000000000000000000000000000000000000000080000004090000000000001000010004000100000000000012000000000010001000000200002000002002014000000000000000800040020000080000000000100043000000000400844400020080400800000000000000200000000000100000000000000000000000000000000000000000802000000000000000000400000000000000004000000000000000000000000000800000080000080000200010001000800000000000000200200000000020004000004000000000000000000000080004044000000000004000100000080000000000000004000000000000000020000400000000080000000000290000010002000000000000200000000800000000000002002000800800080000000000000000000000000000100001000000000c000080010000800000000100000000000000000800000010004000000c000100000000000000200000400100000000000009000000004000000000004000040000000000200000010000000002004008008000000010000000000002000000000000020000000000000002000000000000800000010000020000000000000000000000000000000000000001080000000000000000000000000000000000000000000040000000000000000020000100000000002000000010000400000000000000000000000000000000000000000000000000000000000000000000000000000000010000800000000800000200000400000000100008000000800000000002000110010000000000000004800000010000100000000000000200100400000000000000000800000000000000000000400000000000000000000000800000000000000000000000006000000000000000020000000000020000400000000000000000000080000400004800008004000000001000010000000000401000000080100000010002000002000200408000000000001200001008004000040000000000000100000000120022000000000400000001000280010000000048100000000010000000000000000000000000000000002000000000000000400000000000000040040008000800000000800000010000004000000000000000000000000000000008000000004004100000001000001000000000800000000000000000000000002000000000020000000000000000000000000000020200000084000000000004020000810001100000000000000000000000000000000800000000000022000000000110030000000002800000000000000000000000002000000008100000000000040800800000000000000008000001001000000002000000088000000800010000000009000000802000800000000000008000020004000000000000010000400a000420000400020000000000004000009000400000000000000060000000000022000000000000000000000000000000000400000000010000008002200001000400000180000000020010008000000000000800000000000080000000000000000000001000000000000140000004020010000000042800000002000180000000800220010000882000000000000600000009000040020000000000222000000000000400000000000001000808000000200000002200400000000000800000000000000001000000000000000000000000000000000200000000000000000302008000000010000020000000000000001000000000004004401000000800000000000000000010000000000000000004000202000200000000020000800000000000100001800000080000400000100000000004020c0004200000008000800800008000000000020000200000000080000000000011000840000000000000041000000000000000000002000000001404000202000000000000000001000000040000000000000000000000002000000000000000000000000000000000000000000000002000000000800000202000000000100008000000000408000000040000008000000400000002800000000000000040000000040004010000000000000001200080000010000800000010000100000000000000000000000000000000400008000000000000810000080200000000000001000000000000004000000000000000010000000000400000000042004100000000000000000000000000002088000000800000020020000000004010000400000000000000200000000000000002000000010002000000000040090080080008000014802000000000000000000100001040000000004004000009000400c40000000000000400000000000002001000000000000000000000000000000000000010000000000000024002000000001000000400000000000000001100000000000000000000000400800000080000100000000000000000000c2000000000000000000000000000000100000000000000000000001020000000000001000100000000000000000000000000002000c100000000000000000000000000000000001000000002004000000400000000204000800080000000000800000000000002080000100000000420000000000000000000400000008000000000000000010000400000001000000000100000200400000000000000000400000100400000040000008000001812000000000000000000010000000000002000020000000200000000004000000018400000000000020800000000000000200000100000000000000400100000000080000000000000040000010010000000000000000010000000000000800000000000002020000000000000180200800000010002000000008000000000100008000000000000100000000000400800000000000000000030020000000000800000002080000000000000200000000000044000040000002100000010000000000000040000000000600000000002000004000000008800000000001000000000000000000000000080040000200000000000001800000000000010000000400000000000000000000000000000000008000000000800000000000001020000008000000020010000000000008100180000000030000004000000000200000040100000012000000000000000040000080000200020002040000000000484000000000180408240040300000000000000000010002000800000000000000400000004000000400000011020000000002000000000000000000000000000000100000000000044000000080000000010000000010800000000000000000000004000000001000000400100000000000008000004000000020000000000204000000000208001024001000000000080004000000000000880000100000000400000400000000000080000001002000400000001400000804040801040000000008000000000000040000000200000000000000001800000002000000000000020000000020080000000800000000040000200000010000000001000008100000002000000020000000000000000000000000400000000400000400100000000080000000000000000000000000004000000240000000200800200000022800000000000100000000000008000000100000400040000000000000000000000000000200400080044000000008000090000008000002200000080000000000000020010002000000004000000204200010000000000002000000002000000400402000000000004802000000002000000000800100000000018400000000010000000000010000000000100020000400220000000000000000000000000000000040000000000080114002000000a01040200000040008000000000000000000000c000000001000000000800000002000000400001000000000000010004000000000800050000000002002000000000400000000000000000000000000000000100000000000000000000000040000000200a0000000000000000000020000000800000040000000080000001088000000000000000000084000000000000000000200004000810000000000000020000400000000000000000008000000000000000008400000020000100000000000000001200000400000040000000000800000000040000000000000000000000800000000100002000000000000400000000110000000020000000000000000004000000000000000000000000000000000020000000000000000008002000000000000000006000010008000000000c000000080000002000100000000000010000000000000002000200000000400000000000000000000000000000000000001000000000200000000000000000000000000800100000000100100210200000000000000000000810000000020000080000000002000400000000008100000008000000004000000081004000200000001000000000000004000000000000800002000000000000008000006000001080800008040100000000000000000000000000000000000008000000000800000000003000000000000400000000000200000000000008200800000000000000000200000800000000008000000000000000000000001000000000000000000000000200000000000000000000020000000081000000000000000000000000000020002010000000040000000000000004000000000000000000000802400000200000180000000000000000000000000000000000400000001004000100000004000008020000800000000000200000000001000000800000000020000000040010000008000000001000000400000000000200200020000000000000100000000000000000020000080000008000000000000000000000001000000000000100000000000000000200000000080000100094000100000020000880200010000000000000010000000002004000000010000000000040082000000000000001040008100200001000020000000004004000000000c000000000000000000000000000000004000000000002000000008000010800000000002004000000000000800010000000020000000000000011000001000000208000000000000000000000000000000004400000000000000000000000000000000000000000000000010000000000204000000000000001000800000000000000000000000000000804000000400000000000090044000000000000000000000000000000400001000800001000040000000200410000000000000004010000000000008000002000000080400000020000080000080000000000010000000400200080000122000000000000000000000000000000000000000010000200000800000000002090040000000000000000008004000000008900000000000020000000002004000000000000002000020020000000040000000000000000000000000000000000000000004000018000000000000040080200000008020000000000102080000000000800020002010000000080000080000000000100040000000000012000000000000018000100000000020000008000004010000001000000104000000000020000000000080000000804000000000001a500000100000020080004000800400000000000000000000080000000002000000000000000000000000001000000000000200000040000000000000100400000000020000000000000000000000000000000000000000000000000004000000000000000000000000080001000000080000000001000000042000000006000000000000000000004000010800000000000400000008050000000084000000000000000110000200021000000000200000000800000800000000000104010000080002800000000200488000000040010080000800000000000000000000000004000000000800400000200000000008000000000008002000000000000640002000000800000000000000000000000401000000000200208000000020080000000000400000000400240000280000000000000801000000000100000000000010000000000100000200000000400000000004180000000000028000000000000000000000050000000000020000000000000000080000000800000000000020000000000002000000000080000100000000000000004000000000000000000100010001002020000000000000000000000000000000848000000000008000c00000000040000400018000000000001000000000000800000000000000000100000000400020000011000000000000000008000000000000000000000400000000000000000000000068000000021000004880000000000000000000000000000400000000004000000010000000001000040000000000000000000100080000000000200000008000000000000020000000000204000000000000000000008000010008000000000000000000000000000000000080000100040000000000040000000200000000020000000000000000080000000000000800000041100000040000000882004000000002080000e00000000000000000004000000000004000000008000000000210010000000040000000000020000000300000000010000000000000000000800000000000000000000000001001000000000000000080000000000010040000000002104000000000000000000400000000000002000200000000000000000002000008000000020810000000000000020000200000000000000000008000000480000000000000000000008800000400009000000000000000000240000000000000000000000000000000000000000000000000000020000000000000000000000000000000002000800000000004000000080000020000000000000000000080000000000000000000002000000c000400090000000000010000000000800000008420000000800000000000000000000000000000804000000000000000000000000000000000040000000000000000001000000000008004000000001000000000000000000000000000100000000000001801200004000000002000040020010000000000884000000000000000000080000000000000000000000000000008000400000000000008002012800000000000008000100004010000000000800000000400000000000000080000000040000000000001800800000000020000200000010020000804000000000104800000000
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1287127039 4 lowWeights highWeights (1286602752+i) || R86RankSplit.branch 1287127039 5 lowWeights highWeights (1286602752+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
