import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x2000000000000000000000224080000010000000200000400000040000000000000000000000000000000000400400000000000001100000000000000000400e0000000204000000000000000000000000100000000080000000000000120000000000000080000002004001000001001000000000001000000000080000001004000000000000040000100000000000000400000008201000000000000400000000000080800400400080004000000100000000000400100000000000000000000000000080040000002100000110004000000020000000000000000000000000210002002000000000000010000000000001000000002000001000000000000000000000000000000800000000080000208000000000004000000000000000000040000000000000020000000000000002000000000000200000000010000000000000002000000000000000000000000010000000002000000000000000000000000002000008000000000001800000000000080000000000400000000000000000000000000000000000000080000000000000800001000000000400004012001800002002000a00000000800000000000000000000000000000000000000000000000000000200000400002000000000000001000000000040000000000010800100000000000000240000000000000006000004000000001000000000000000000000002000000000800000000000008200400000000000100000000000000000000000002400200004000001100000c0000020040000200000018100000000000000000000000004040000001000800000004000000000000008080000000000008008000000040000000000000000400010000000004000081000000008000800000000000000000000000000000000001020000000000a01000000000000000000000000000000004000000000200000000000000004000000000000000000002000000000000000000050020002000002000000000000000000000000000000000002800000000200000000000000000000000004040000000000000000001000010102000204100000008002800000000000000000002000000000002000000000000000000000000200040000010010000000000000180000000000000400000000000000000200000000000000000080400000000000000000011000000400040000000080000000000000000000000000000000000000081400001000000000000000002020000000010000200000018000020000001800000000000010000000000000000002000000100008000000000000022000000000004000000000000200000000000800000000000000004010000010000000000000408200400a0000000080800000000000000000000200000000008401400800000000000000000000010000000000010000008080000001000000002000000000000000040000000000000000000800040000100c00000101800000000020000060000000000000000000820000000000280000000440000000004000000000008000000000000010000000000300040040000020408000008000080040000000000000000000000000000080000000008000008000020000000000000000010000000000001080000000000000010000000000000008000000000000800000000000000010202000000001000000000000200020040000001000080000002000000001080000000000004000000000000800002000000000000000040000040000004000000000000000000400000000000200000000000000240010000010000000000800000001340000000000000800000200020100000000010000848000020400080000000000000000800200000000020000000080000000000110000000000090040000000000008000000000000000000000080000000000000000800000000000000000000000008000010000000400600000000000000000000000800000010008800000100018000000000000020000000000804000000002000000000010000000000000000000004000000000880000000000002000000000010000000000080000200000000001000400020800100010000000000002000002000000000000800100005000000000000000000008000000102088000400000001000000000002204000000000408000000000009000000000000000021000400a0000000000008008000000000000000000000080000800000008000040000000000000100000000001020000000000800002000000040010008480040000000000004000004000000000400020080080000002000000000000018000000000000080000000020000000040000000000000800800000080002008000000000005000000000000000000000040002000000840000000000400a00000100000040000008000000000000000200002000100400010000400000400000005000000000000200000000120200000000000000000040002000000000000004000004000000000410000100000000040000000002008000c00000080400008020000000010020000000800000000200400000000500040002000001004000000801300000000000000010010000001000000000100000042000000000000080010008000000200000004000050000000040040000000004000000200000000000000010000024000001008000000000000000008004000000000028002000800000001800000000000000000010000000000000400400000200000400000080800021000000002000200000000400000000200000000000000800000000000180000020000020000000000800000000001000000000100000000020022000040004000000008080000100000000000000008006000003040000100002028000080020000000000000004000000000002000000040130008004000000001000000000000000000000040000808008000000800000000400000000000000020018040000020000000004480000000100010000000000002000000000000000000000000200202020200200000004200040000200800000000000000008000000000000050020000100000240000000400008000000000000000400000b10100000001000000012000000000000080000000020000000000000000000100000000000000200200000100000000000000000000000000000000000008000002000000000000400100028000000000000003000020000040000800000000000000000000000080000000400000000000000008000000000000000000000000000840000800000200000000000000b81000200000100000040000000000000004028000100000000000008000010000000000000000000001000000000000000000000000000000020000000000400004000000000050000000000000000018000000000010000800000000000000004800001000000000010000000000000400000000000000000000000042000040000000000000000000000000000500100080080080020000000040000010000000000000000000020004000000000000002000000002000000080000000000004000000008001000000400000000000000001000000000000005080000244200800001040000218000000000100c1000000800014004000208000000800020000000000000100000000000000000800000002000000002100408000800800001000000000000300000000001809000000004000000000000000000000000000000000080101004000080200000000020040002000000000000000000000820400080000000008000200000000002044000000000100000000000002000000000000000000000000000008000400000000000000000008000000400000400002000102000000000000001000000000000000080008002000000003000000000000000000000000000100100000400000000080000000000000000000001000000002000000000000000000020040000000009000000802000800804000000000000040000008000000000000000a000010000000000000000000008000000000000240c0010000000010002000020002080000000002001000000000001000000000000400001000000000000000800000031010000000000000000000200002300000100000000800000000000100008000000000000020000008000004400000000004040004001000002000000004010000000000800000200000000010000000000400001000000000002000000000010400000000000001000000000000200000000001000800000000000100000002000000000004000200000000802000000002000000000000006010000000004000006000000000040480000000200002000000140204000000000000000000000004100000000000000800000000000004000010000400000000000000000000000000000000100020100000000280001000800000080204000020000014000004001000000000000000060800010000000100000800a0002010000000200000000000000c0000000000098000000000000204c000000000400140000001000020008000000040000000000000008000800000000000000004000000000000000080004001040000000000800000800020800000240000000100000000000000010000000000000000000000a0041008002002000100008000a00820400000200080000000000000000001000001000000000000004100002000000800420010040000080000000000200800000002000000000000000000000000000000000000840010000000400000000000008010800000100000000000000000010000004000082200000000000000800400000100100000000000000a0000000000000000000000000000000000080400080110002000000008000000000000008000040000210000008024000000000000000000000000000000000000000000000000c00400010000040000000040000a0002000800000420000000000000002001800040a0000000000002000000000800000000000100000000010000040100000000000100000100000020010000000000000000000000001000000000000040000000080000000200000220000000000040000000010000000000000000002200800c001000000000000000000000080000000400000000000002000100000008800000000000000008000000008000000000000000000000000000000000802000100100000000800000020004004000010008000080000000800000100500000000000000800000000000004000080004000000020000000000000000000400000400000000008001000000000600200010000020000000044000000020008000000800000000000000010000000008080000000080000000808000000081000000000004000000000000000000080000001000000001000100000000000000000000000008000000002008000200800000000000002000000000000400004000004000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000040000000000000002000000040080000100000000000000000000000200000000000000000000000000000020000000000000000000000300000000002800000000000200200000000000000000000000810000000000000000000000000000000000000010000000000400000000000001000000484000000800000400001004000080000000000000000100000008000000400000100000300000010004040000000002002100000000080020000000000100000200000001808400000000000808000000000040000000000000100000000000028000000000200300000000001000000000002000412000000008000000000000000000000000000000008000000000000000000004000000000000000000008000000000000100000000000200000008000000000000002000000000100800000000004000000000000000000000000000018040020000000000000800000040000000000400000000000040000000200000000210000000600000000000001004004000000200000000000240000000000000000000002000000000000000000000000000000012020000400002000080000000010010000000002000008400220000800000000000000000000000000001820000020000000000200009000000000002000000000000000020000000000000000000000000802000000400000001400001000080000000000800000800100000000b001000000000000000000400000801000001008200000800a0002000000000200000008000440010000000080000000000004200000000000050000040000004080000000000010000000000002280000000000000000000000000008800000000040000000040000000000800000000090000000000102008000000000000000080220000800000100080000800400010000000000100000000000000000000000000000000000004000000000000000000000000300000000000010000120000000010000014000000080000000000000000000000020000000010000000000000804000000044000001000000100003000010001000000000440000000000008010008000000000000000002400001000000000000404000004100000000000000000000000000000000000040000000000000004000000000040020040000000004000800000000000000140000000000002000000004000004000000000000000000100000000000000000800023000000000012000010000000010000000000000020000800880000000008008020000000000000080008000408000000010000000000000000800002000020000000202001000400000000000008000000000000020000080000004402300000000c01000080000002000000000000400000000000000000000000000000000000000400000000000000000000004000000002000000000004020800000000000000000000008400002000000000009000000800000004000000000400800080000100000000100200000010000000800000001800100000000000000000200000040000040000000000000400000000800080000000100000a004000000010000000000000020000000000000200002000000100000040000020000000040000000000000010000400100000000000000010000000000002000000008000000000000040202000000000000800000000040180000000201010022000000000000000000000c800000800040020200118000000000000000000002100000100400000000000000040002000000000000000800000000000000000010000000080000000200000000400100000000000010804000000800004000040400000000200000040000080001000000a00200000000008040000000000000001000000400080000000004000000000000001004000000000020010020000000002000008000000000000100000000000000000000000000000000081008000000000000026440000000000800000000000000040000000000820000001000002004001000000440000000040000000000010401000000000000200000000018020000000000000000000000010000100000000000000000000000004000000000000010080000000002002000004000000000000000000000010000000000000000000000000080200210000000c0000000000000040000000000000000010000000400000000000000000000000000000000002000000000000000000000000000004010000800000000000000004000000000000000010000000000000000100221000040100000000000000000000000000000000000000000400000000000000000000802000800000400000000000000400000000001000000000040000000000000000080000000000100000002040002000000000010000000000000000000c00000000000000000000004200080000000000800000000000000000000000000000000000080000000000000080000000100000000000000800000200000000008040000040840000000001000000000000000000800000008000050001040000000000000000008a00020000000000600000100c000000100000080000080000000000000010020040000200000040100000000000000000000008000000000000000000000000100000020048000400000000000080000200000020000000000004010000000000820000280001000010000400020000001000000000220000000000000000000000800040000000402000000000000000010000200000101000000008000000000001000000000000000240000000000000000002000000000000000400000000000000040000000000000010400000400088000000000001001180000000008402040000082700000a100000001000009000001080001210010001000800000200002000000080000008000020280000800000040000000000200000000000000121000001000000000000000000000020000006000000000000000000000800000140000002000040000000c000000000008000a00000000000000000000008000000010000000046000000608040018000000000003000000000000004000000000000000000000480000000000002800010000000000040040042000000000000000000000000500000000008000000000000000000000200200080400000040040000280000200200020a000000000801400040000020000000000000000000000000000000040000100000000000000000000080008000000000000000000000020000000000404008000000000020000000004000000010804001000000400000000000000010000000000080000200000000000000000000000080000000000000100004000000000000000020000001000000000000020000020000000000000010000000000003000004000250000000000040000000000000000000800000000000104000008000008000000000000000000100000000000000000001008000000000020040000000000040000000000800002000008000000006400000000000000000000080000004000000000000108000000000000000100000000000000280800000000000000000000000000001000000000000000040000000000000400000008004000000000800800000090000000000020000000000000080000000000010000004800000000000080000100000000010000000008000000000800080000000000004000010000000000000000c000000000004000800020000200001000000000000000000001000000000000000000000080000000000800200400000002000100000000000000000000000000000000400000000000020000000000100000000042000000000080004000000040000100000000000000400020000000000000010000000000000000000400000000000000000000000000000000008000000000000000000000000004000000001800100000000000008000222088000002002000800000000040000000000008001000000000000000000040000010000000000000000000000000080a0080000000000000200400000000040000004010000200001001000000080000000400000000000000012080082000a0000100080000000000048000800000000c00100000000000000082800004000000000400100004100800080000010020400000002000804000000000000000000080008000002010200000400000040010008400800000000001000000000000200000080000080020000000000000000000800000000000000020000000000240000000000000100000100000020000000000c0040000000004000000000008400000000200000000000000000000000000000000100010000000080000000100000000000000000000000000000000000000000000000020000000020000000080000000000400000000000000000010000000010000000000000140000000008008000001000002082100040000000000000000800000000000000200000000000000000000000000000000000001000004010001000000050000000000000000800080040000000000020010040400020000000000080100008020000000080000000000004000000000000000000000000000000000000000000000600008000000000000000008000000001000000000000000404001000000008800000004000000004a000000008000000000000000000508000000200000020c8060000000400100000000002002000000000000000000000000000000020000000000000180000000000310000800000000200000000010000000020000000000848000000000020200100004000000000000002000000000000010400000000002000002000000050000000000000060000004000000030200800001000040100000000000000000002000000008000840000800000000000000000000000004000004000000000200000000020000000020010088000c0000001000000000000000002100004004000000000400002040000008200000022000000000040000000c000100100000000000000000200000000010801080000000000100000000000000000000001004000000000000000004010080000000010400000000040000004502000010000000000810000000000100010000000000102800000000000000000100020000008000002001000020000000000004400000040010001000080004000a00000208400000080040000000000020000800800000000040000208100000010004004000000004400001000000000000000040000022400000000008000000000200122000800000004008000000420001000000000080000000000030000200000000000000000000000200000000000008800000400002100000000000000080000000000000000001000000000000404000000000000000000002080140000400000000090400000000000a0000000000000080000000000010000000000000000001000010000000000000000000000000100210000000000400040000008000000000000200000100000000000000000400000004000000100000000000080000004000000000800000000800000000020004000000000000408024000000000000000000000000000100000010c000000000000400800000000082020000000000001000000000004001000000000080000000000000020800000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000000400020000000000000000040000000002000804000000000000000100000000800002000000000000000000000000004000000800000000100000000000000000008208000000000002000000000200000000040000000000000000200010050000000480000000000040000000000002010000000000000000000000000000001000000000002900004000000000400000000000000000000090000000000100000000000200000000000000000040000000000000010040000000000200000000000000000000000000000020000020000000200800000000008062000000000000000001000110000800080000800400000100000001800080040180010020000002000000000000004000000000200840000010000000040000050000000000004240000000000008000040000000008000000000000020000000000004000000000000000000800000000000000000000000000000200000000000000480200008000400200000000000004000000800000200000090000000000000000200000001080000020000000000400000000000008000000100400420040000000004000004400a00001a00000501000000010000020000000000000000000000000400000020000000000008000000000000000000280000000004000002000000010000100000000040000000811008000000000000080000000002000000020400000a00000004001000000000000000000000400000004000000000000000000400100000010000000000000001000200064422000000800000028020100000001000401000000000000000000000000000010008000010000000000000140000000000008000000000000000004000200000000040012000000000000000000000000000000040010040000000000000000000022010000000000000004000000008000010000000000044000000000000010040000000000000100000025000000000040010000400c0000200000000000000010400000008000000000000000800000000000000000800000000000100000000014000000000001000002002000000000000800020080000000000000000000001000000400000000000000006000000000000000000000400000002000000010200000000000005802040000000100018000020000001004081000000000000000000080000000000008000080000100800004000010000010001000004000000004000000000000100000004400000600802001002000000000200000820002000000840000002000000000020000000000001000000000000000000000000408000010000140002000000004000400000000000000000000000000200001421400001800002000008100900000002020088000000008002000020000200000020028000801004000000100406b000000200500000000000000000100008000000000000000000000010001000020000000000008002000000000000020080000000000000400000001040000000400000000000800200000000000000000000000000000000000000000000020020000000000000000000010200000000000420000000010000000080020010004008800080000000020080004000080004000000000000001804000000001000020010000000080000000000000000000200000200000000024000004000008000000100000020000000000004100000010000000404800000000080000008000000200000000800000000000000000000000000008001000000000000000400002000000030008000200001001000000000010800000000900002200000101000400801100200000110000000080000000000040000000000000500a000000000200020000020000004000000000000000000020000000801000000000100004000000000400800100000000080000000040000000000000000000000001000000000000000000000008000000000084000000020000000000020000004000110400000400000200090000000000008000000050000010000000008820000802000001000000400000000004020000000000008000000000000000000000000000020400000000000002000000000800000100040000000000200100010000000000080004000008000080008000000200000800002000000000000000108400008000001820000000001804200000000021000008000000004000000400000800000080000000000000000001000300100000200400000000000000000008000000000000000000021000008020000004002000000000008000040404000000000000020010000000000400045080200000108000000000000000000000000000000060000000200000000000010800800000000100000000000000000000101000000000000000000000200048800000000000000000000000000100000000002000004200000080200000008000000004001000008020a0000000800400000000a00200000009000001800000200000080000000000004100088000801000000000800000040000040000080000000001001000002000000000000000000000001020000000100000080000008000810000040001002000200028000400000080000008000000000800000401000000000000000000400000000000000002000200000000000000000008000000000000000000000000c00200000000000040000000001000420040000000000006080008804220001001000a028003000900081000000000000000000000000000000001024000000000080000400040000000001001100000000200024000000802000000000002008000000000441000000000000000430004000000000200000008000000040000000400040004000000000000000040400000111000000000080000000000000000000000024000000000022020000000002082200006000010000020000000000000000000000000000000000000100000000000000000000c0000000000000000080000004000000000000000002000000020080408000000044000000080000040000000008000008002002002000000000004000000000008000010000000000000000000000000000040000000000000000008004000000000200010000400000002000000080000008000201020000000000000000000000000004004010000002000000000000000000000200000008000000200000000000008000000800000820040400000004000110000000000100000080000000008008040000001000100000000000000000180080000000000400008000000000200000000210000000000000000000000000000402001204400000080002110000000000082000000000400000000000000000000000000000001000000000042004000100000000800000000000004001000000000000000000000000000000000080402002000000000000000000800000000002000000100000000c0000000000800000000000000810000000000000001000000002000220000000100000080000088080010010000400000001400400000000400080000002002000000200000000000020088080000014000000800000000000000000010000440020040000000000000000000000000000000110000010000000004000000000000000080000000000000000000000000000000000000000044000000000000001410000000000000000000000000000000004000000000000200000000000000000000020000040000000080000000600400000000120000000000004400000000880080000000000040040000000000001001000000020002000000000000008000400000001001000000000000000000000000000240020000000000420010010000000000000002000000000000000000000000000020000000002000000000000004200000001000000000000000000040000400000000020010000000020000004004000010804400000000828000000200000004000001000000000000000000000000004002000000000000000900000080000000000000000000000020000002000000000000008000000000001000000000000008000000884000000000000000800000000020040000020000000200003000000001010000000000014000000000000010000800000000000000000400000000000000000000000000408000000802000140010000000000000000000000000000000000010080000008000002000000000000000040000000800000000000000005002000000000010000000000800000000008000000200010000000000000000000020000001000048000200000a000000000000000420000040001120000000000000000000020400000000008004000000000000000000000010200001000000010000000204000000000000000000020082000000800000001000000040400040440000000000000000010000001000000200000004040040021001800040000080000000200010000000000000000008010100040000010000000000200000000000000000802000000020000000000000200000000880000080000000000400000810000000000040080000000002000000400001800280000000202000000000002800000208101108081020000008000000050000001000000000c00000000000000000000040040000800000100000000001020000000000200000002000040000000000000040000000001000000000000002200000000000800000002000000400400000000000000000040100000000000802100000000100000000000080000000000008000020000000000000080440020000030000002001004000000000000088000000004000004000000000002400c00008000400000800010000000004200c0000020000000000000020000000000000080000000080010000000040000040100000100000000000020000000400000000040080000001000100000010001020480000000000000200000000400002000000000000100000000002000400102000004100100040000000002000000000000800c00400000010004000000000000000000000000000000100000080800000040040000000010400000020000000000000020010003000000000000000000020800000000000000060000002000010000000002000000000000000000001000000000000000000000081000000010000000000000000000000800004000020000000204000000090800000000000000000000800000000000000000800000100002000000001c0000004008008000080040002001000000000000000100020000000000000040000000080000000800000002200100000000000000000000000000000000000000000000000000800800100000000008000e3020000080020000001200000000000202100000000000000200000000000000000040000000400040200000008022400000000000100800000000000402020008004080800080010000100010000000004000000000000004000000004000000000000010000000040012000800000000020040001010200000000004000400000000020000000000000000800001004001000000000200000100000000002000010800000000000000200001000000000000000800000080000010000000400000040000000100000000000000400000008000080000100005000000044100000200080400000180000000000000001008200000000000000044000080002002000000040420000200020000000180000000000000400c000420001820000003000000001220200080800084000000000000800000000000000000000000000000010810000100000000000000000000000000008000000400000000000000008000000000000020002000000004000000200000000100000000000000004000000600000004800000000400010020000000000000100000000400000000200000010410408800000001010100000000210040000000000008002000000000000000020400080000000000000400000001000000000001000000040000004000000100000800080000000000000020000000000000000000040000000040000000000000000000004000000100080000000000110020001000000000001000000080000200000000020000020000000000020000200005000018000000000000000000000000000010080000000400040000000004008040000000000001004000200000000000000020000800000000000100080020000000080000000000001000000000000000000000020080800000000000000000000000000008040008000000000000000000000000200000000000020000000000001000000000401808000400000000000000810020000009400790000000400000000000000000000000180400000000002000000010100000000000000c0000400000008040000002200000000000000000041000001000000001000401000000100000000000000000020001004600000008000008000000000000000200000004000000000000080020100000020000800400000000000080000600000000000000000000800002000000000000000000000000020000000000000000002000c000000000000000000004000000000800000844040000010200000002000010040000808000000000801000000000000000000000000048000000001000800400000001000041004001000010200000400400000840000004000000000000000000000000000000800000028000000000000000000000008000800020000000000000404010000000000000400800000400000800008000000000000002000000400000000040010000002010001000402000008000000440041000002000008004000400000000801000b0000000000000201008000000040000000000000000008000000000001080000000400000000000008002000000002002000040000000000041000000000000001400400000080400000000000000000400000000002200000900010180810200100000212000800020004c00100400000108000000001000040008000000800000060020000000004000200008000000000900100000000100001000000040800000000000000100000000000100000000000000000000000000000000120002089000000000000000400000000400000000000000000000410000800000000000000000200000800000000000000000001000000000000000080000000000000000000080000000100000200000000042000000000002000000000000000000000000000000011000000000000000000021000000000000000000000000010001000000000100000000000800000000000000408000000240200000009004000000000004010000000000000000000008000000000800800000000100800000000100000000000000000020000200000000000500208000000401880000000001200000000000200800000000004010004000000100000004000000000000440000001000040000000000000020000084000020000000040000000000000800200004020020040000000000000000000000001004000004000000000400c000000000000004000000004000000000100000000c00000801000000000400000000020000000000000800000100000000080000400000000000000000100000000004000100400000090000000000000a10000000000040000020000020040000008000000008000020800002020000000020004000020000010000000000000008000000000080000000000000000000000040000080080000000000000000800020000001002000000800000000000010800000000000400000000000000000000000000000002000010000000000004020040200000040000084080000000000800001000000000040000000000000000000241000280000001000100000001000400000080000000000000000000000000000000800000000000000000000000008008000000000000002000000000000000000000001000080000001000000000020100001000000000004002000000002000208000000000010460000000000008000000400000000801020000094200040000000000010000000100000050000200000008012000800000000000100000002000000000004000000000000000000001000000800000004400000000000800000000000400000000020000000080000000200000200000000000000800000000000100000000000400000200000002001000000000004000600000010300002801000000000000000000000000000000000000000000000020200010110000000080400000000000001000000002000000000000001500000000000000400000212100080800000000000120000001000000000000001000000000000000000080000000800080000000010000020101000100000000000000000000000000000000000000400020000000000000040040080200400000401000000000000000000000010000000000000450000000400008000000000020000000000000001000000000000000100000000009000200100000000000400000400008000000000000020000000800008000000080000004000000000000000000800020000000030000000000108011000000040000000000000000000000000000200800000008000000000000000000100000000000000000000000000000100000000000000000000000000001000000000000084000000110000004000000000000000000200004000004000000000410302010000210002000020080000000000100001000000000410002000000081000000000000000000008000040000000100000000000001000000000040004000000000100800004022000000800400000400020000000080000000010000040000000000110000008000004040000000001009802000080000001240800000408080000000000002200000200010048000040009001020000000000800000000000000000000000000000000080000000000000100000000020000000000000002000000000800040000000000080000480004001000000200d00020000040000000802400000000040000100800000000200804000200000000002002808000000000110000000002000000000000012000001400000428000000200001020000000000000000020010040200000000000000001240800000000000000000000000008000000000100400010000000402000000000080000002000000410004000000400200010000000000002000000000800000000400200000000000210200000000000000000100000000200000010000000000008000000000000004040000000000200004000000000008000004000000030000004000204000400000c4002000082100200010800000400000800000080000000020000020040000000000000100080000000220000000a00870001000000000180000000000000000000000004000002020000000000008004008000000000001040000002000000000000024020001002800000000000000200000000000100000000008010020000002000800400400000002001100000000400200400000000080080000000400010004000804000000000000000000400000020000004000000000000020004000004000000000000000000000008804000000000200400400000000000000200010000000000001800000400000000020001000000000080200000400400001000000000400000000000001000040000000202000000000000800000000000200000800000000000000000000800000000000000000000000000000000000040000000000001000000001000000080040000000000000000c00300880000000000008001000002002000000000002000000042011000000008000000020000000000000000010000100000000081000008000000000000020040040000004000000000000020024000040000000000010000000000000800000000020000000000000000400000000000040002002000000000000000000400000000000000000000008801000000000000000000002000100000000000000400000000010004004004000004010000400100002000008000000000000000000000010000000000000000004000000000000000000001000001000100040080000000000001200000000000000800000000020004008100000000c020010400820220000000000080000040000020000000000000004200000080a02000000010200800000800020100000800004080000000000010000000000000480000000000080100000000040000000000000000000000000000000000000080040000080008000000000a800000000000400000400000000000000000000000000000100000800000000000008200110000000000000080000000004000010020000001001000000000000300000000050080000000000000000000000000080000800200020008002001000000000410000000000040000000000002000000000004080000000000a0000000000000000000080000001000000000488100009020000800000004000200000000000000000000001000000080000000000008100080000100400000000400000300081000020000000800000000008000000001000080040000000008100000000041200c000040000000900000000000000601800000000001000000000000240804000000001004000000000000004000000040000000000000100088000000000000100000000022000001000000000000000002000900000000000000000200000040008000008000000000001000000000000008008000000000000000000000000000000200000010000000000000001c000800000000000000000000030000035000000001401004880040021000820000000000000000000000002014004000000000040000a00000008000000000000000000000000000000000000000000000020008000000000000000000000010000002208000200082802020000000200000000000000000000000800000000010000000000100000000104000000000002000001000000090000200008000040000000220000000000004000004002000000a080000001080400000000000000080000000000010000000000000004000081000042000000000000100000000000020000000400100000010000040000000000000100410000004020040000000040000200000000000000000000800201000000001002000008004004808012000000001000000080000000005000000840000000400000020900008040000110000000a0004000004000000000004000480000000000400000000010000820000004000000000800000400000280000002010000800000008000500010040020001820000014000200000000000000000000000000000000000400001200000000000400201000000000001000000010800000000000080000000000000000020100080000000200800000400000022000000000000400020000000000000000102200000100000400000000000280000000001000000000004010000202000000000000220000200001040000000048000100000001000002002800001000008000000000000000000000104400000800000000800002000400400008010000000000001040200000000000400000900900000000000000000000002000000000003400000000000000000000000000000000020000000008000010000020000001000000000000000001000000040020000080000200000000000004200001102400000018200000004010000000000010000100040000000000000000001080001800000000008020000000000020000020000004000001880000080000410004040000001000000080008200000000000020010020000000000000002401000000000008008000000045000000000008000000004010020000000000004000000000000001002000500200000008040001000041000000000000000002200000000000002000008400c0080000000000000002000002002000014000000001000040010000000008000000000000040000000000008800010000000000000208000000002002020000008000104000000000000000080000420000000000000000000000000010000000080000010000000010000050000800000000400000000000000000002001004008000002000000020020000000004000010000040020000000080000000000001000000000000004000000000080800000000000000000000000000000001000000000200000800020000000000000100000000400000000000000000010000000020001800008000000000800000000000004004000000200000000001000800008000000000000000000080000000000410000000000100000000400040000800042000000800000084000401020000000000000000000100400000000000000000c0002004000000000400010020000002002000200000048000000000060000004000012100010000000020080000000020100000000000000200002000000000000040010080000000220001000100001040000180000000800008400000000000008200000000000000088080020010010201000c800020400000100000002000000100004000000000400000000000080000080040020400010000400400100000008000000200000000002040008080000000300000020003000808002000000100000000000000000008000000001000000008000200010000000000000800002000000400002000000804000002000000000000000004000000110000800000000140000004000000000000000084000000000000000600000402000000880000000000100210000c000800400000000000001010008000000004000000000000010402040000802000000000000009082001000000000000010020000000000000004000000010000000040000000000000000208020000000040000000000000000000000000000004000040000000000000440000000000000001030220000000000000000000020400040000000080000000002010000000000080000000000800010000001000000000000000000001000000000000004001000001000820000000004000000800002040000000000400000000200020000000000000100010000000000400100000014018010000008000000000000010200030000080000000000000000400000000000040000000400000000000005080002000000000000080000008000000000800000000001010000800000000000000010000000000004100000000000010000100008002000000000020000000000004000000000000000080002800080200080000000a0082000020004000000000000200140000000000000000000002008001000000100000000000000000000020000000000000080000000008030000000000000000000008000420000800008100000000000000002800000000000080080000010000020000002402000000004000000000000000000000000000000100000002000120000000000004000000000000000040800000000010040040000000000002828000000400000100100000000000040000000000400000000000000000004020030001000000032000004004000000000040000000040000000000010010000000000040840000000008008040002000100000000000000040000004000010000410000000020001000000000000200000000000000004000000000000880000400000081000000100100000c00000000100010000000000000000000000000000200100000001040221000004000000000000000000400000000000800000040002000000000000000000000000800000040008000010000800000000002000000000000000100000000000000000400000000000000400000000000811000400084080000000000000289010000080040000000000000000000008000000000008010000000000080000040008000002000101200000000028200000000020000100200000000000000044000000100000000000000000000000000000000000800004000000020080000000000000200100000000000000000008000000000000002010400000004080040040000000008000000000000080040000040000040000000008000800000004000020000000000100900048002000010000000000024004000000000052000000000082000000000000800200000000000000022020800000100002000400000001000001000000000000800000000000000000000081000000000000040000000200400800408000000000080000200000000020001000100000000000000010000000001000000000000100000000000000400020000000080000000000000000000000000000000000000000000000300800000000000000000000000000000020000000000200400200008000000000080200000000000000000001100000000800010000004000000908000000200000000040000020000000000000401000400000000000000002000000000000000480100100000000000040000000000000004000000000000000000000008000000000000000c002008020400000100082000000020000000000000000000000400000000008000000000800004000000000200000100080000000000202000000004000800000400000100000000000100000040000000040000800000000400000000000000000008000000800001009000000000000041000000004000000003000000000000000000000004000000608000050002000800002000000000000040000400000001000000000900000000000000400000000000080000080000000000000100c080200040000400000000000000000020000020000000000100000a00000000000003000000000000400001000000000020100000000000000000080000000010010020000000401802001000010000000200000041000010000048000000800000000100000000000200000000000106000081000000200000000008000020000000002002000000800010300000400804000000000002000800000000000000000082000020000900000040000000080000010000000000000000400080000000000c00080001008000020200200000000040000000000200000820010000801000040000111000000000000000000000000000000200000001000100200300000008000000002002000000000000000002100000080000001600100000a00080000c040000001000900200000000000000802000000800100000000000000000000010000000001000004000002400000000000280080000002000200000000000000080000400200000010c1000200000000200000002001000000000000004c010002a0400000002000000000000000000000000004000000020400040000100000200008400401000000000080000000004080000000000000000100000000000000010000000000800040808000040000100000004500000280020020000000000120001000000000000000004800002200800002000000000000000000000100800000000000002000500800440c108010000000000102008000020001020002000000000000a400020000000020004080042004000010000400400000000000200000000000000000002000001100000000000000000000000002002808040000000000080000400000000000000000000000004400008000000400000040080000000000000000000400000800000000200440000000218800200400200100090004000008000000c0001000000240100000000800020000000002000000000020400200000000000000010000200001000000000000020000040000000000100000000008000c1000008000009000000000005000000000000008000000001001000200020200002000000000040000000002000000000000000004080000008040100002000000000400010000000080000200000000000000000000010000000000000000000000040000000000040000000020001000000000020000000000040002c00200000000000000000001020000040100000020000000001000000000080000000000000000000001010000020400000000000000000000000000000000000000020000040000000008001800404000100000001008000000000000088204002040a000000000000800000400000000000000001020420010040000100081000100000000000020000000000004004000000202100028010000801000002004100002000004080000000000000040000001000400000408000000108000000000002020080008000000200000c400000010002000004000000008000004000001000440100300200080100000000000020000000800080000000840000004200000000000104844010000100100800001000000000000000010008400020000100400000200040000000009800800024000020180400000008010014000000300040001000000008000000040000000000000000000000000200000a0000000080000000000000a0080000000004040008400004000000000060000000000000000000000000000000000000000210000200000001800022000000100000008000000000000020000044000000000000100000000100000100800000000000000000000080000050000000000000400004000000000800000000000000000000800000002002a000000400000000000000000000000000000048100080000800000001100000000000004000000000802001800000c00000080020000000000000000000800000000000300000100010000000a1000200000000240000000000000000000000010000008000100040000820000008000006800000000400200100000008020000000000408000400040100004080200000020000000002800000010000401000a000440820000810088100000002180000000000401500000000000080000000000080000000000000011001000080000000000040000800000021041000000000000000000000400000000008000540000000200000080000000000002000000800000000000000000000080000008100001200000200c00040000000080000000000000040000040022000000000000000000000010001000001800c00000000000400400120018000000000000000000000001200001000000000006000202000204000002800004000000100000001040000000100000400000000000000002000000000000000030000000000000000000000200400020010008800000010008100000020084000040820000000408002000040000008000200000000000000000061000000281001000008004000000000010000000000000020000100000000000040800800005000102440100010020400000002000000000000080000000000400000001000021000000000009200000000080000040050000000000200001000000000000000100000200010004008040000008000000a400000200010001200040108000100000000000110040001000000140000c000000080020000000000000008008000004000000008000000200200020080040008004001001100020000000900044000000000008000401000000040000800480800c0000000800201a000000000410401000000000000008040020000000004000004000000000000210120000000002000800000019000000000008000004002800020800044000080300000100000000000041100000000000030000000010010000000008040001000001008000000800400000000023000000000008480000000000020000000000004000000060000000040000000000210080000000000280000000000000000000000000000000004010080040001010080000000000000000000000000000000003008000020000000000008010010000080020000000000104000000801000000000000004000000008000800002100208000000010000000024000008000000840000000800000000000000200000000000004100000100000000000088000000000004100000002000000000000000200000000401008200000000008000000000000000080000000000000000401000000000040000000000040000000800100202040000004010000092000000000000000804000000000040402200000000000002000000020000000000800000000000000000022000000000001080001002400010020004020000000000880004000000000000000080000000000000000000020000000000800000000000000000001802000200008020000020002000400020000400000000000205000080040000201010002001000002000000000000000000000000000004001001000000000000000000000000000800000000103000200410000000000000004000000000000010000800000600000000008100010000000800000004000000800000000280000000300000000001002c0000000040038060002000102000000000020000000000000000000000000000000000000000201020000000400041000080010800000220000800000c000020000000008000002000010000000000000009800400000000000000002000000600000011000000000040004010404800000800008082400004000000440201040000000000000000004000000000080001020000000000000000000000002008000100000000001000006040000040000000100000080000020020000000000000000d000014000000000000000000000000140000080100000000204401404000000000280030000000000012010020000010008000082102000000010000400000000804080000c00000400010000000000000000100000000000000000200200100080200400000000002800000000000102000020000040080000040200400000020d000821000100200000000000000000000300000002002000800000002800102000000909000001402001400100000001020000080000000400000000000000000000000020000004000000000000000000000800200000000400000806010010800100000000000000080000000000018002000800002000002200100400100008000001000001000000200029000400002040000000000a0000000008000000080000020000000008000c000000020000000000000280000100200010001000200000800221004000000200000010000000840006001000000000000000000c080010000000070000401000006000000000000000000000000000000440020000000210000002000002002000004010008000040000000000603000000000500000000000000c02000002000080000080000000000010000000001200008000000004c00000000000101004800000000200000000000000000000000020000000000004000008000000000000020000000000000004400000000002000000400000000000010000800000010000080401082000000000000008000010001001000820102100000000001000000000000000000000000000080000001200004001800001800001004080000100800800000000000200000000200000100000000014000000100000020000000000002001000000040000020081000000008000a00880001020040880200005008001040000000080004200000000000000000020200004001000a2000000000000002000000002000000080000000000000000000080010004000000a000411000008400180040400000080008800000048000000000002000000000000008000000400401000000000000000004000000200000010000000000186000000000000800100001000002000000002810000002000000000440100001000800100204000004020400000800000000000000000000000000002002000000000000000000200008004012000800200800000904000040000000000200000000100000018000000004000000000000000000200000000000000040000010100000000000000000000000400001000001000210000000000000000202800000000000000281000000040000000000000000000000000008000000000010000100c00000000020080000000000000001000040030008000000008000200000040020000000000004000000000803001090000002000000000000400000080800000800000080000000100400000000000000004040000000200000200002040000000000000000400000000008000000010000000440000000000000000000000000000000000002004000000400000010000040000002000000000004000000000008000200000000000000000064000000000c008000000000000001000040000000004000040000004000001000200010020000000002800000000010080200000000000000000004800000000000012008006000000400000000200000000000000000000004280000000000040000000000000000000000100000400020400000001004000000000000100c00001040000000000000000000000004800010088000020080000000240800000100000000100004802002001404080030000011044000000000240110a00000808020040000011000800000008024002100000000900400100010000000000000000008000000800000020000000000404080200080000000280008a000001700000480000000000000000000004000000000400400000000000010000070000000000000000000000c0000008000080000000000080000800000000000002001090800000400000000a0040002000000c0000000002000000000000050400800000000200040000000000001000400000000001000000000000000001200000000020000004000000080200000020010200800000000000100000000000000280000800000000202000060800000200000000000000000000000000800001000000000100400040000000000000200000000000000008000400000210000001084000000000200200000000200842200080000000002000a008020030000400000000000800000000000040000000000000008001004000000000304010000400000812000040000000001800000000000000000800000000004000000001000000040000000010a210201000000020014008000004000210800000000082110008840080000080020000200108004000140000040010000000000012000020000000040001080000008000010080000004000100200001000000040000000020000800000005040802000000018000400000000000000000010200100040010000000000000000408000000800000000000040010000000000080002080000000000000200000000080440000000020000001000000080000000000010000000000000000002000c0000000080000000010000001000000000020000000000000042004000000000080200000000044000040120000600040000400000880040000000000001000000002000000000000000100000000200000080000000800000000000100000000000080040000000000000000000000000020000040080200008060000000000000001300000000020200002000000000000000000000000000400220000000000000040002000000000000000000000000000000000000910400000000000440a40000020088000000000000000000200000800010000000000000000004000000000000000000020000200000020000000000080000000000400000000000000000000006200000010080000200000100000000010000800004000000000000000000080000004000000008000010900100020000040000040020000000000000000001400000000010000000000100000002400800000000000000010000000800000000000002040100080000400000000100000104000000800000000080000000200000000040000000000000100000000040120000800080000000008c0400000000004200000000000002000000000000000000020080000000010400000002020001000000009200000000406200010008054000000000004100000000000020210008800000002002000000000100008000000422001010400000008a00000000001000080420000000000000002080000000000000030000000000000000000002000000020000000020000000000000000000008100000000000021510000010000080000000000000000000000000000000000004000000000000000002000001000000000000000002000000020000000000000010080042000100000000004000000308000000000000000000000009000000000000000000000001000000000000004000000002400000000000000000000000200004000000000009000000000000000084000010000000000000000100400000020000400000002010880000002001c0000000000000008000002000008000200410000001840000000000002140004000800420000000000000002000000000200000008802008200020000000000000080020000a0001200000000000080000000400000000020001800000000024200000000200000000000000000088000000000000000821400000000100400000001104400000000000c0000000000004000000000000001000022000200000000000000000010000000200008000000000000000100011052000001000045000000004018808120000000000000800004c0000020000010000000000000000002000000000000000020040000c020020100000000008000400001000000080000000080000000000c0000001000010000000004000000000000800000000004000000000000010000000002402008000100000008000000000000000000000000000008020000000000000000000000000000040000010004000000001000004000003000000000800080000c000004000000000000000010000008000808000000000000000000000000004000000000000000040000800000000000000000000000041000000002002001000000008000000000100000000000000001000000800000008000000000002001000000400000800000000000000400000000000000000001000000002000000000000000000000000000000000000040200180800001000000010000000000000000004000000000000000000112040000000000400880000000090000001000000000000002480000000000000000000000000000400000011000000000000000000206000003000000800001000000500000000000400002002000008004020000000000000080000000002000000000024000000000000000000000088002000000000000008040000000100000000000000000000000000000000000802040000090000000000000c000200100000000000010001080000000020000000002000002000001000000000000000000000400880100100000042000000000000c0000040000000000000000002000000000004000000000800041800080000000000000000000000001008240000600004008020000000800000000001000000000001000000080000008000000004000000000000010211001000002101400000020040401000000000100000000200020000020020004001000000700000000001001000000000000000000002000000000000000000000000000000020000000000000000000040000003000008000000000000002000000000000000000000100000400000400000800000000000000038000400000000000002000000004200100800008000800000000000102000000000000080000004004000001080080000000080200000000000060091000000000000000000400000000000400010000200004000000000008000000000000020000000000004000400000000000002000000208000008080020000001000000000000800000000000000000010021000000000102101080008200000000040008000000001000041400000800000000000002000000000000400002004000800010000030000040000002002000000000000080000800000000002002000800800000400000000000000000008000001000000400000000001000200000000200000000000000800000080004200400200000000000000000800000000000000000000000000000000000091080000200008000040000000000000000000002000000080200800000000100020000000010080000000000100000000000000600100000000000000400000000800884020000000000000000040000006001000000000010000000000000100010000000000001040000000000008000001020000040000000000000000100000000000000000000000004000000080000000000000400004000000000004000008000000020003000004100002008000000010001000e0004000000041000000000280000000000000004000000009000800040020000000000100000000000024000000000800800000000000008000000004014081000000001000000000000000000000008002008800800000000000000020000180008000000000041000000040000000010440000000000001001000000080200000000000800000000800002000000000c00400080000900080020000002000008000000400000000000001040002000020000400000420000000000000000000000000000000010001000000000000000000000000000000020000000042200100000000000010000004040000000008000000000000400000000000000000000000042800010000004000020010000004000000200400000000000110000000000000008000000000000000000000000400000000002008080010000000022a000208008000400080000000300008010000000000000000000000a010a000000004000c00000004000000000800000000040002000000000480400108000002200000000000040000000000100000800040000000004000080000001004000200000400000050100000008000000001000000000200000000000000000000000020010000000000000000001000001000100040000000000400200000000082000000000010100000000000000000202001050000000000000040000000080080400000000000000000000000000020000000200000180000000000010000000080000020004000000000000000000000000000000000004101000000401001020400000000000000008018000004000000000000080000004000100000000000000000000000000000020000000100000040000002000000100000028000020000001000000042000500000000080004080020010000000000000000004000400000000000000010000000000000408852020000008002000008000200000000000000800000000000100400000010000000000008000802000000100000000000020000000000080000002000000100000042020000020000000000000000000000014200000000008000080000000010000200000000440040000000008000010000000004000000000000000110000080040040020000000000000000800000000010004400001000000030001000000c00000104010000000400000000000001000000c000002000800000000000000400001000000000000000000000020000000000000c00000000010011400000000080200024000000000000000800000200000000010000000040820004002000010000000000000180000000000800002010001020400000002000000000000008080010000001000401800080000008000000000400001000000000000002080010100000200000000020000800000000002100800000001000000040000082002001000200200000400000044042000032000002000000000000000110000000818000040200000004020000800000000040000002200000000800400000004000200000012000000080000208000000441001000004080804000100000006800001000000000000010040000000000000000000400000800000201000042040080200000000000000000000008100000000000400000100006011100000400000200000080020000000000000000002000000400000000080000000000008004000410000000000401040080000000018000002010000000000000000000090000000004200000100001000818000000006100060000000000004000040000000200010340000000000020000000002020000000000040080000000000010400080000000002010004000000400040010080008000002000001800000008000000000004100080000000000048004000020001800000000080004010004000000000000000080000404010000040040000000000000c000008000000000000080000080000820000000001000080000000004018000000000010000000000102000800000000000000040002000010000000000200000010000200000040000000040200010410020000000080000000000000000000000000000000002002000000000000000000080000010000000000000000004040080004001020020000000014000000000000800080020000010000001000000000000040000000000000000010800000000200000008a20000080000020000000000004000000000009000000000000020800000000004000000000800000000000000000000000000000009040805000900000002000000000000008000008000000000040000080000000000000000000000000008000000000000008000000000040000004000000002000021000900000a04040200000004000000400000110000000100002000002000000000000010000000000000000000000000000000000000000000000000040000000000000600000020000000000080000000000008000000000020000000000001000020000000000000000001001000000000040000000000010000400040000000000000000000000c000000000028060000000000004000000001000000000000000400000000000080000004000000402000200020000004000004000400402000000800000000000000000004000900020000000800400000400000081000000000000000000000002006000200000008000000000001000108000000010000000000000000000000000801000000001001001000000000000008180004000000000100010000000000000000000800000000020282004800002808400010080000000002100200000000800040000840000000000002000000002001c00000000200000000020800800000000000010000021000000000000200000800000000800000002000000001804000000000000000000000000001000400000000000000000002010002000100000000008000a000000010800000000000080004008000100a00000004001000100001410000800000004000000000100c01000000000000000000000000400000000000000000020000000000400000120000000000c800000000004000000000000008000000800000000022002000000000400000050400001000000000000200400004002420000000800000010004000100000000010000181000800000002000201000200008000802000001044100000000000000000002000000000000801000400000002000400000000410800000008000000000900000020008008400000000020080000400000000000100000020004001000000000020208000102000140040000000010100000000000802000800001000048002200400001020410000000000000000000000000002000000800000000800002000000000000400000000020008000100000080004180000000002010008000000000000000000000010000000810000000080008000000000280040800100040000000004001080000400000000020001000000000000200000200000000000001000000080000004400410000002000200000000000000000000000000000000800000000000000002000000000000000000000000001000000000000400000000000011000000200000200000000000000000000000000000004000000000004000000000040000010000080000000000002080000000400000000040000000400000000000800000200000000000000020200000000000600800000000001000000000000000800004040200000000000000000000004000000400800000000000000000004020400002001000881000000000010020000000010040000000000000010000001000000000000000000020000001000000080000000000000200000000008000000000001000200000000000000040000160402000141000000000120400000000000188200008000000400400020000080000804020000a0000200100800000040800000804080029001000000100080200400000010000840020001000000000000000000000000000002000000000240000001000000002000000010000000000000000200000000010000200000040000000000011802800000200000000000010000080040000000000000000000000000040000000000800000000000000200001208000000000000200000080020000000800000080010000040010000010000000000802400000000000000020050000000010000000000000000000000001000000000004000000000000000080000000600000000000000200008000000040002020000000100008000000000001000004000000000000100000020000000000000080001800000002000002008004000000404000008000000000000020000000000000404200000040000082000002000002200010008000020000001000000a00000810400000800000002002100000c00050000400000100000000000000008000002000000820001000000104000004000000008000801200001004002100010040000000800000400000000000001000000000000080020004000000000080000000008000010000000000000000000000020a0000201000108000100800000000100100000000100008000020040001000000800100000080002020000000200400000000040000040800000000000000080000000000010000000000800040000008000000010000200000002000000000000000800000000040000000000001000000800180000080000000400080000028080000080000200000000060000008000000080000000800010000014000000000008110000024014002d0000000006008000000008800000800000002000002004010000000400000080000000000000000000000000002000000000000020000040000100008000008000000000005000000000002200004000002020002000000000000010040200100000000400020410048000001000010000000000000040400000100008004000200400000000000880001000000110000040000004004000000002000000000000008000000000c01004580000002000008000002408000000802000000000100000010400000400001000004080000000000200000000000020001000000008000000288200020000140000004000000100800000000000800000008010000000000000000100080008000000200000100000000802180000400100000008000000100000000004000002000880000101400000200000080000040000000a00000020000000100000080000000000010000008000000040000000040040000000000014000000000800008000000300100000020000020000041000800200000002002000000000004000000000000000000000000040000400000020000001000800000000208000000000000000000000022000002001000080000400400010000000001000000000400200000010000000000000000000004000000000000000000000000000000000020000001000000000000000000804200000200000008000000002000000002000c400000000000020000000040004000001004000000000001000000000020044000000004000800000010000040002000002000000008001000000003000408000800c00000000000001000000010000200200080100000004000010080080000000100000000000000000201000000000400800200000000000000000000000000000020000000000000800000000000010200002000010000000000000000002000800010000000000000000020000000000400000000000000008002008000000000000020080000000000020000000000000000000000000000000000000008040000100000000200000000000000000000008000010000000000000000000000000000000018020000000008000000000100400000000004000000000000000000000000000000000000000004000000010000004400010000000000300000002000000000000000000000000000400040000000000020000000000000000000000000000000000000000000000000000088800000000000000008004010008008000001000000000000000000012020000000000000000000000000020000080000000000000000800000000104000200000000000000000000040000000000808000000060800000200000000000800010200000000000000400800040100000004000400010000000080000000000000100000008080000000000000c080000000000400000000000082000002100102040800000002000100080000010020000000108000020000000240000000000008002000000010000000000000000000000010000000040001042000000000048000800100000204000000000204000000000000004808000800100806000000800000400000000000000000008000000000000000400000000080000408400000000005000000000000220000000000000000000000000001000000000000000000100100000000000000000000000000000000000000000000000040000080040000000000000100000000000020000000000002000000000000000000000020000000400000000000000008000400200000000000040010000000034000001800000140000000008208000000000000100000002000000000000080000000000008000400000000000000020020000000000000000000000000280100000000000000000200000000000000000080000000000000000010000080400000000000200004000000081000200000000000000000000000080600000000010000100001000000000000400000000000000000000000000000280000000000000200080000008000000000800000010001420000100000082000000000000040022000300000100800080000060000200400000000000001004000020000000080001000000040a000000000003400000000000608000000402001000000000000002000000000000000000010000800000000000000008200000000000000000000800000000040010000000100000100100008000000000001000000000100000800020000000000000000000000000000000000000000000020000040000000004000000200000000001000002000000004000000040000000004000400000000000000000000000000102000002000002080080088008000000001000002000000000000000100800020000000004004400000000080000102100000000000000000000001a000000000000200000000000000000000004000000000010010000900000000000010000000000001000002000000000040401100000800000000000000010088000004000000000080280080000000000000000004001100000000000001008000000000000041000000800000100000018000022000002000000004000400200000000000008000208000005010000000000400000120080040000008000000211000000002000000000000000020000080000000000000040000000000000000001000000000c00004010000000000800044000001000008000000000000004000020010000000101000001000000000000000000800000000000130000000100001000000000000800000000000000400001000000000001004000000080400000000001000000102000000800000000020000002200008000400000000000000001000004000000004200001000000000000200000000000000200000000000000000000082400100000010008000000000001000000100000000000000400000000000080008000000001004000000000000080000000000000000200000000000000040000000004000000000090020000000800004000400400000000000000000000010000000200100100000008000000000000000000000000000000020000000000000000080000000000000200080000000040000000000800001000002000000000000000010000004000000000004000000040000800000000000800000004000008040200208000020040020000086000000000000800000000000000000800000400000000000000000000400002000000000000000000000000000000000000020004000100000000000000000000000000000000000000000002000004000000000000000002000910400040000000000000000004000000000000080000200000000000000000000000000000100000000000001001000002000000000001008000000020000000000021010000000000000040000000000000000000000000000000200020000000080000004010000000000000000000402000000000000010010001004002000000000000040000000000000000001010001000008000000280000000000040001000000000000000000000000000000010000000020000000000000100000000200000040020020000000000008000040000000220000000000004002004024001000000200000000000600800000010001000800000002000002002000000000008009000000205005000000000000400800000000000000000000000000080010000000010000200000000040000000000000020000000c00000000000000800000400008000800004102000220000080000000000100000000020000000000004000000000000210000000040002004080000100001000040024000000080000000020000000008000000000000401000000000000004080000040200000000000200000000000400010000100000001001008000000800000000000000000000000000000000200002000100040004008000100000010000000000002800102000000020000001000000000000200000000000000000000200001000000008010000040000000040200000000408000001000000002000000000000001100000008800000001000000000002000000000000004000002000000000080000000000000000000000000000000000040002000000000000000010000000000002000000000000400000002000000040000000002000004000400001000000000000000000000000000000000021000080000000000200000000001000800000001000100000000040084000020000008008000092100000000000220010000020000000000000000000000000000000080000000000000000000049000000000000000010000000000000004020000000000002000000000000000000001000000040000000000000000800000004024000080000000000000800000000000000000000000000000000000000000000010004000000002000080000000000000002000000000200100000004000000080000000000000000000200000002000000000000018000010400000000004000200000000000002000000000000820000000000008000000000000021004200000004000000000000000000000001000000002000020000000000000000000004000000000000100000080008000000000000000000000000000000000000080000010001000000200000000080000000000000006000000000000002000000000800000000000002000000001000400000800000400000100000000000002000000000002000080000000000000000030210000000800180800000000000100000020020000000000000004010400040000000050000000000008000000000000000000000001000000000000000000000001000002000000000080002000000000000400400000000000000008040000000000000010000000000000000000000004000000000000000004000800000100000000000000000000004000000000000000000000002000000000011000002080000000000000020000000000000000000800000000000000000002200000000000000000000000000000000008200000000000000000000000010000000000100080004000000000000026004000000000000000000000000000002000001000000400008004000000000000000000000080001000000010200200000080000000000000000000000000000000000000018000000000000000002000400000000800000000000000005010000000000000000000000000000000000000000000000a0000000080004000000000200000000000040000008000000000000048000020000000104000400000020000084002000400200000001000400010000100080000001000000000000100000000000000000000000000000000800040000004000401100000000000020050000000800000000000000000000000008000000001004000000000000000000000000000200088001080000200000000000000020000000000000000000001000100000040800010000040002080080000100400000000000000000000000000020000000000040080004000000110000000001000000100000000000000000008000000000002018000000000000020000060000000004000000000004000000000000000002000000000030020002000000241000000000218000000000080010010000000000000000010040000000000000001000000000002000000000000000000800000000000008000000000000000000000000000220000000000000000001000000000000010000000000000000000000000000000080000000000000002000000000200000800000000000000010000008000000010000000001000000000000004001000000000800008000200000000020000000000004000000000000000100000000000000000000005000000000204000000000000002080000000000002800000002000002080000000000008040020100021000100004000000000000400000080018001000000000000200080000000100400000000000000000400000800000814040000000100000000000000400000000080000000000000000000800020000000000000082000100080010000040000000000000100000410000020210000000100000000010000000000c000000000080000000400000000020000000010000000000000003000000040004000000000200020002001000a90000000000100000000000000004000000000000000000000000000000000000000001080000080000000000000800002000080000000001000000000101040000000000004401020000000000000000000000200000100000000100000000200000000000000400000000080088000000000000100000000000000400004000100800000000000004000000000000000000008004000000020000400000000000000000000000000000041000080800004000000010000210000000040100000000088004000080840000000000002400600000000400000000000040000010040000000000000000000000000000000000000000000000000000000200001000000000000001800800004000000000000400000800040000000080000000400000004200040000000040000040080000000000000000080000000000000200000000000010000000000000000000000020000042000000100000108000000040020000800000000010000000000000000100180100000010600000000040000003000000000000000000006000000000000000000000800000000000000000000010000044000000000000000402000800000000002003000002000000000000000002000040000000000000000000000000000000800000008000000000000000000001000000400000000000000000001008000100000000000000204000100000000000000004001001100000900000000000002000000100000400000000c0000000000009080002000000000300000000000040001000100000440000000800000140000000000020000000010000000000000000000000000008000000010000004000000000000000000000100000000000000000000000000200200000000000000000800000000000000000000000008048000000000000000004000080000800000022080002000000000000020000040420000280000000000010000000120001200000800000000000000000000000000000000002000200000010000000000000000000000400000008000400000000000000000000000000002000000000000000000000008000000000000000000000002000000000000000000000000200000000000000000000000000020011000000000000001000400000180000080000800000000000002000000000000000000000000000000000000000000000000000000000040000210000001000000008000000000000000000000000200000080001000000080001000080000000000000000000000000004000000100000000000000000000000000000000080000000000000000020201000000000000000000000000800000000000080000000000001002000000040000000000000000000000000000000000000000000004000000008000000000000000000000028000020000000000400000000400800000000000080040000000000000000800001800000008000001000000020000040000000000000800200800000000000000000008000000040000000000000000000020000000080000000001008c000808000800000004000000000040100000004000202000000000000000000040000000010000000000000400000000000001010000800000004800000000080c000000000000000003000100000000010010000000000000000000000010000000000000001000008002200000000000000000000040002000000021000000000000000000001012000000000004000200400000a00020000000000000000002000000000000000008000000000000000000100000800000000000001000000010000004000018000400800000100000000040010004000000000080010000000020000000000000000400000000000000000100000000000001000800000004000000002000000000000040080040000000010000000000000000004000000400000000000000000000200000000000000000004000000000408000001001000000820000000001000400000020000000000408000000000000400010000000000000000000000000000000400010800000002000000000000000000000000000000100000000800000000002000000000000000000000000000100012000000100000000000000000000000000020001084000000000000000000020080100000000020000000002440000000000008000008044000000000000000000000000000000000000240000400000000000202000000000000008000000000041000000000000000000000a00000000020000000000000000800000010400008000001380000000200000000000000002000000010000400000000020002000000000000000100000000000000000804000000080000000000001008000008000000000000002009000000010100000042000302000000100000008000000000010000000020000000400000000000000000000040002002000000000000000000000800000200408000000000800001000000100000100800000200000080000000000400000000010000000000000000000040000000200800000000000108002000000000280000000a000000000200200000000000800180400000110020000000000040000000000008800000000000004000000000000010000000200000000000a000100000040080000100000000004000400000000100000100000000000000000040800100001000000400100100001050000000800040000000080000004080020000200020008000000000000200000000000000000000000000040000000040000100000000000102000000040000000000600000000220000200000200088200000000010000104000000000000400004004002000100000000400000000020000000000008000000000000000000000000290000000000000000010000200000000040040000000018000000000040000001000000190080000040020008000000000000000000004000004120000000000008000801000000000000000000400000003000003002000000000000000000002800000040040002000000000000400000000000000000100006008000000000000000000040100000018000000000000000000000000800000000000000020004000000000800000000800000004000000000000000000020100000000000000000200000000800004000200000000001000000020000000000000000000000800000400000000000041000009004100200000000010000000040000000200000000004000000200000000000000000000000000100080008000000000000000000000000200000000000000040000000000000000000000000000000000008000004001080000002000020000000080008000000000000000000000040000008000000000010040001000000884000000000000050000000000000000002000020000000080800000000000002000000000000400000000000001000002480000004020400000000800000000000004400011000000000001000400000200008000080000000000000000000000001800000000400000000000110000000000100000000020004000000008080000000000000000000008000010c08000020002000000044000000200020040000000000000000100040000400000000080000001000000000000001000040002000000800040000200000000000000820000800000180000200000100008000020000000000000008000000000000000000000000004000000024200000000000010100000000006108008000000000000000000000000000200004000000000000000000000000040080000000000000000080000000000000000000000008000000008000000002000000000008a000000000000000010000000210000000900000000001000000000008000008000000000000000001008000040010000020000000000004000000002000000000200800000004000000000000000100000800000020000000000000000100002000400000400000000800080004000000000000002000000000000000000000000000000000000000002010000000004008000000000001000000800000000000080000000000008000000000000000800004000000010000000008001000000080000800200000100000010000000000000000000000004000000001000010c000080040820084000000002020020009000400000200020000000000004001000800000000008000000020800000000000000010000000000002000000000000048000000000000001000000c0000000001000000000000000000404000000000000000001000000000000000000000040000000040000004000008001000000000020200000001000000000000200002800000000c000000000000004000000000000000000000000000000004800000000200010000000000012008400000000020000a0002000004000000000000000000004001000002000000400000000000000000480000000000104001000008020000080000000000000000000000000000000000600000000080000000000040020010100000100000000000030000008000000000000000000c000000000010002000000000200000000120000001000000000000000000000000000000000000020000000008000000800000100000000000008000001000000000000000000204000000200000000020000000004042000000000000000000000020100000000104000000100000020100002000044000000000000001000000000000000000000040040000008200008000000000200040000000004012000000000000000000000004000000000000010100000004282300c000000400000800002000000000000000000000000000000004000080000000001000006000000000004400000000000000040000010000040000040000400100300000000020000000008006000000000000800000000000100000000410000002000020c00004000020001000010000008000002000000002800004000100000600080000000001801000100000300000000000100000000010000000000000220020000000c000000000000030000000000004000000000000000800000000000000000044000000000002000000200002000040000000000000000000000800000000000000000210000220000000800100000000000000100001100000000202000000020000000080040000100000000000000000000020000000008100000000000004000000000000000000000000000200000000000000000080000000001000001000000000000000000000200000000000000000000000000000000000090000000800000000000a00800000000000000000000000000000000000000000000040000040000000000000000000020000000000000000004000000040020000100080000080000000000010000000000000000000000000400020000000000000000000800001000000000000000000800000000000080000000000000000000000000000000000000000400000008000000010000000808020000000000820000000000202000800000800000000001001002002000080000000000080000000000000000000000010a000000000000004000000000000000000100040000000000000000001000000000000844200000000800800000442000000000000000082000080000004001001000000000000000000100008001000020000000080040000200010000000000000000200000000000000000000000000000000b101000240000000004000000000001a000000000020000000000000004000000000000000000000000000000400010000000000000000020000000000040000000000000000202000c000000000000000000020000000000000000000000000000000010000000200000840000080000008000000000000000000000000000001000000040000000000000000001001080000000000000000000048000000000008000004000001000080000000000002000008400800000000001040000000000000001000800000000000000000000000000000000008020000020001000000201000000400040000000000001900000008000000000000000000000000200000000000000000200001100000000000001009000000000008000000000000400000000000000a000040002000020000000000004000000400000030000044000000010000000001000000000000004000000004000800000000008400000000000000000000000100000000000000002000000004060408000011080009000000000000000080000002000000800000000000000000000000000000000000001000000000100000000440000000000001000008000000200090000080000100100010000000000000000000000020480000000000102000000000000000000001a000000000001000002000800000080000000040000000000000000000004004000000000000200000000000000000000000000800000000000000080000040000000000000000000000020000000000000480000000400000000020020000000000080000200081010080000000000000000000000000004001000400000400800000000000000000001400000020000000080100004000000020000000000000000080000001000000000000000008000000100000000004000110000088000020000000000000000000000000001001800000000000000000000000000000080000100000000000000000004000000020002000000000000000000000000000400000000000200000000000000000000000000000200010000400008080044000000000000000001000100000000200010000000000000000000001002040800000000000200200000000000000000001000010000000000000000000000000000000020000000000200000000000000000000000000000000000000000000000000000500000000000000000080000000000000000020400800000000000000004000000000000080000008000000000040800000000000000000000000000000000200000000000040004000020001000400000000000000000000000000000000000000001000000000000000000000000000080000000110000040000200000080001000000000000020000000800000400100000000000000180000000000000400002200000080000000002000000000088008000000000000000000000000000000000000000000000000800000000010000000000000000001000200000000000000000000000000420000000000000000204000000200000000000104080000000003000400c0000000000000210000000008000040001000040008020000000000210000000000000000100080004001000000000000000008000010000000000000000000004000000000000000001000000000000000000000002100000000000080000000000000000008004002000000000000000000000000000100001000000000000200000000004000000000000000000000000000000000002800000000000010000000004002200000010000000000000000100000002000000200100000000000110000020000080000000000000000000000000000040000000000000002001000000000000020000200000020000000000000000000000000000000000000000000000000000000000000000000201040080020000004000008000000000000000080000000040000000400000000000080000000000008040000400800000000000020802000000000080000000000011000000000100004000000000000020000000000000000108000000000000000000000000000000800000000000000000000000020000080000200000048000000000002000000002000000000200000200000204000000000000000000000400044000000008800000000001000000200000001000080002000008400000000000800000004020000000002000000000000000200000000000000000000042000108000000000400000000000000000024000000000000000001000040000000000801000080000000040100040000004000000000009c0020000800000220000002000042000000000000000000000000000200080004000000002000400000000002010000000000000084010004000000000440040080000000000000000001000000000000000008000200020000020000000000004000000000000000000200804000000000000000000200200210200000000010040000000000000000011000000000008000000000000000000000002000200000000401000008000000040000000000040000000000000100001400000000000000000000000000004000000061000000000880000002000000000100242010020000800006000000000000200000000000800000800000000000000000000000102080000000000008000800000001040000000000840000000000080000000000000000000400080000004000000400000001000000100000000000000040000000004800001010000802000100042000000000000000003001004000000000400900000000001008000000001200040a0120000018100020002000000000000200000000000000004000000012200000000000142000000000008000000020000000004000000000001000002402400004000008000000800000000000000000000000000010000000200300000000008840000000000300000400400000000020002000000000010000004000000000000000081000000000800000000800200002001000000000001000000060020140000804000000100400000000020040000000008000000000000800004000000000000080000000000000000000000000000000800000000000000000000040000000000000900000000000000000000012000000800000000000000000008000010000000000001020000001000000000001020000000000102000100000001200000400000100000000042000000000000000000001000020000000104000010000000c00080000000280200000000000000001008c000000020000000000040000000000000000002000000000000000004000000000000000000000001000000400000800000000000000000002000000002400008000000001001008200000000110000800000400400100000000002000000000020040000002010020000000004088000000000000000000000000000400000000091000000100000004010000000002800000000000000040800000000000000000004000020000000200000001000040020000000000040000000000000200800000002004000000000800000000004008000001000000000000000000000000000100000000000000000000401000000400000000002000000000000000080000000000100300100000000042000080004000000000000002000100000000000100000000000002000000400000000009000000102010000000002008000000201000000000000000400000000000000004100000000080000000000080000000002040000000040200000200000000000800000000240080000000000000000040000006000000c0000040002000000000001000001000200000000002000010401000088000000000001000000000000000011000800000000000000000000000000008000000000000000000004820000000001200000080000021000002001100010000000000400000000000000000000000000002000d000001000001024000404000004000000000001000000000000000400000000000008000000000020000000000000000000008800000400000002000000000000000000000000000000028000000000800000000000000000800000a04001000000000000000000000002000100010000000100001004040000000000000010000000000000200000204000020000000000000000000000000000000200000000000000000000000000048000000000000000000000001000100000000000000000001c0000000000080000000000010000000042000000800000300040000080200010000002202000000008040000100000000000000000000000801000000000000000000000014000000080000010010000200022000000040000000000000000000000000000000000800208000100004020010004000040000000800000000000000000000000000000080000000000800800000000000000000100000000000000008024000000080000004400000080000000040000000000004000000002000008000100000000000000000000000000000800080000101401000000080000000008008000000000000080000000020000000008020800000000000002000000000000421000000000002010010000040400040000000080008000000000000000000000000200000000008020000000000100000000000000000000100000008000008000080001004000010000020000004006000000004000000000000000000000000100000000000800000000000000000200000000000004000028000000000000000041004200000080000108000020000000000000010000000000000244000000000008001000000000000000000000000020000000804000004300400000000000000000000014000204400200000000000400000000000001000000000008200000200000804000004000000000000000020000000000000000000000000041001004008000000000c00001100000020000000080000008000000101000000000100000000000000000000000000000002100004000880000800010000080002002000000200400000000040000004000000000000000400000000002000200000010000000801000000000200000000000004000000000000000000800004000000000000000000000000002000000004000000120000000000000000000000040002000800000000008000100004000000000000000000000000400140000000200000000000200000000100000001000000000000000000080000008000000200100040000042000008000000000000002000000000000000008001000000414000000000020000040800000000000180001000400000002000000002002000000000080000000000000200220000001000000000404010000000000000080084200000000000000000000000000002000a00000000000080840000000000100001002000900000004000001000000800000004000000000000c000000000000002002000000000000000200000002000400800000200100000800000000088040000000000000800000000000080444020000000001000000000000200000100000000000000000000000000040000000000012010020000000800080000004000040200000020000040010000008000c0801000004200000000001000000000000003000000000010201000010000010000000000080040000004000000000000000002000000100000000010000000000000008000000000040000080100020000000000001000800000000000000000000000000020002000004010000c0000000014000000000000800000000400040001000000000004104000000200200801000000000000000000200020000040400800080000400100010000040000000000000000000000000000000000000008002010000000002000000002004000000000000200008000000000000000000000000000000044000000000000000000200088000000000000400002100000000802000000000000000000002010001020000800000200000804000010000000000000000002000000000000800000200020808020000002800000000010000000401000080000000004202000000400800c0000000100000002001820000000000000000100000000000000000000000000000000000000000000000420000001000000000100020000000000000000000020000000000000600000010000200000000000000000000000000200800000080000000100000000000000400000000100080000600000000000040040000002000008100000000000820000204000000000000000000000000400001000000800001000000000000000000000400000000000000000000000000000008000000080020000002000000800000000000000000020000001120000008020002000800000000000000000000000002000202000005000000001000000000000000000000000000008000400200100080000810000400000002000080000000400c0000000000020000000000004080000000000010000000020002004000010001800000208000000000010000000200020000001000000200000000010000800000104000200008000000002000000000002004002000080000000000000000000000000000000000008000000000000049000008000000004010000000000881001100000000000000080802000000000000000100000000000000000008940000000004002008000400000400000000010000000400400000000000000000000000000000020000001000000000000000002000000000000002100000000000000010000000000000008000020100000000000000000000000000000060000000000000000000000000000000000000000080000000002000200000008000000020210000000000800000001800002400080040000000000000020010000000240000000000000020000000200000020020000802000000000100000000880000000000000000102000000000000000020008200001000000000000000000000000000000000000004000000000000000000804000100000004004000000000000000000102000100000000008040000000001000000000000000000000000010000021000008000c00000000000000000000080000000002010000000000000000000000000000000000000000000000000000001000400000004004000000000000800000080000000000000000008000000000000800000000000000000000000000000000004000000020000100000000010000000000101000000000000408000000000000082000080000000000000200000000810060000100040020000000000000000020000000000000000000000000004000044000100000000000000080000008000000000000000000000000000000800008000000010000000000000000a0000000000080040001000020410000000000080000000000000800000000004000200000000000040001000000000400000000000000100000100000000000400000000000000000000400400000000000000000600008100000040000800000100000000000000000000100080000010280000000000000020000000000000900000040000000000000000000c000000000000080100000010000000400210000000080001000000800000000000000000100000000000000001004000000100000800000000000012000000000000400800600000000000000000000000000000006840000000000100600000000100000008000000400000000000080000000000000000090000808000010620000040000040000000004000040004000008001000102000000000000002000010800084280000000000002000800000808000002000002000100010000400008000000001040003000004000000000010000000000000008010000000000020200000800004000400000044000008000000000000000005000001000100000000000000c00000000000080000010000000040000000004400000000000000000440010000002003000002008000200000000002000010040008000000000002500001000000400200004800000040000800000400004000000000000010000000000002000000000000000000200000080000000020000000000000000000000000000020020010000000000010000000000000100000800000000000000000000000089000400000000020000100000084800000000000080000001000008000000006100004000000a00800c400000010000000000000200000000000000020000400000004000000000000010000001000000000400000000000000000200000000000000804008200000100010000000800040000000000008000000000000000200000100000000000000400000900001280000000000000044002000000000000000001400000000100400000800000501000002200000200000400000000000000080000000000000a00000000000140000000000000002008020000080000c000000000001800040000000200000000000000800000080004004400000410008000020480000000000000000000010000000000000000000080080004000000000000010000040000002000010000200000800000000000008000000004000800022002002000001000100000000000000000000000000000000000000000200001020000800000004000000000000a40000000001002020000000800410000000000000000000000008000000000004000000000000400000000000000000022000000000000000800000000000000000002100000000000000000000200000000000004402408000010001001000000204200000040000000000000800400000000040400000008000a00000000000040000000000000000400200000000021000804000000200100040400000000004000000000000000001000000000000000000080000000008000000a000000000000080000020000080000000000000400000001000041004002000000201010000000000002000000000000000000000c0000000000080200000000000040000000002000010000000000008000000000000000100a010000000200000020000008804000008000000200000000000040001000000000000000010000000000000040040000004008000000000000004000210200000000000000041002040006000000000000000000500000002000000008004000020000000000010000000000000000000000000080400000002000004000000004000000000000000200000000000200200000000020000000000400000000080080000000000000000000000000000000000000000000000000800000000000000000000000000400000101000000000090200000011000000000000000000000000000000000000000000200000000000000000000800000008000080000000000000000000000000002000000100000080010000000000002000000002000000000000020200000000800042400000008400000000000000000088000000000000000000000000004000108000200000000120000800000000000100000200000000000010020008a000000000000000002000000000080000210000000000000008000000000000000800001000000800000000000000000000001000000000000000000000001004900004000048000100000000000800600000000000000000000000800000000000040000000000000000001000000000000000000000000401000000020001001000000000280000040000000000000000002010000002000000000000020000008000002000000000040002000840040000000082020800010000000006000000000000000002001000000000008005000440020080801000000000000000800001000000000000000000000000004000000000040400400000000000080000000000000002001000000000000008080084000080010000000000000800100000000200008010000000000000001000000008c00000000000022000002000004200000040800000000000002001000020000000800001080800000000000000000020010000440000000000000000000000000000210000004000000004000000000400000000000000004000000020000000000020010000000000000000000000000000100000040000000000040000040010000020000000000000020000000000000000000000200000000000000000010000000000000018000000000000040000000000808200002000000000200000001000200000000000000000008004010000800004000000000000000000004000004000000000000000000000000080000000000000000001000880000000000100000440000000000c004000000004000000000000000000000000000000010000000800000000000000000000000000000800000000002000000000480000400800000020001001000000000250000000000001100000000080004000000000000810000000000800000040000000000000000000000000012001000000400001000000000400080000800000000000400000010000100000000000001000000000000000000000000000000010000000000000000000000008000000008000010000000000000000000000000000000000000000000000000000000000000000000000000000000000800002000000044000004000002000000001000000000010200000010000000000000000001000800000000000000000000000000000000001000000180000000000000000000108204000000000000000000000100000000080000000001008000000002400000000004000000100000000000000000800000000012000000000000020000002d000000000000000004010000000080000010010000000006000000000200040000000001000000000000004000000000080000002000000000000028000000000081980080000000000000000480000000000002200000002002000000000000800008002000000000200000000400000c0000000008010400800000000800000000000000000000000000000200100000100000000000800000000008000400000000040000000000000000000180000000000000200010000000040000000040200000000020000000002000000000000000000080040000000000010000000021001000004000200000000880000000000020000000000000000000000000000000002100000000000000000020000000000002001000000000400000000000080002000000010a002000000800440000000080000200000000000000220004000000000000000040000000000000000000000020000000000002000000000000000010000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000400000000000000000000000010000000000081000000000000000000800000400000000080000200010000000000000080000040100000000000000000000000000000000020800000000000000100000000000000000000100000000000000000100040000800000000000000000100000022040100000000000000100000012000210800000000000000000400002001000000000000000000040000000010004000000000000000040000000000000002400000000920000000000000080100000000010000000080000000000000001000000000000000080000000000000000080000008010000800000400000000000002000400000000000000000000004000000000000000000000000800000000000000000000001020000000000000000000000000010000040000000000000000200000000101008100000000000400000000000004000000000000000000000000000000000000000000000200000000000000000008000120000000000000000000000000000000000000000000440002000020000044000000000022000000000000000008200001000000000000000000000404000002000080000000200000000000000240000000000000000000000000000000000000000000000808040008000000000040080000000000000000000000004000000008014000000000800018000001000002000020000000000000000000000000000001080000000000000000040000c100000000040800100000000000000008000010000000024020000400034000000000000000000000000000220000000040000000040000000000000000004110000000004000001000800001004000000002000000000000400000004080080002000000004000008000000000041000000000000004000000000002000000000000000000000000000001804000000000000440000000000000000000000040000000000000000000008042080000000000000000200000000400000040000000001000000004000000000000000000000050000004000000000000000000800000008000002000000020000c80000000010000000000000000000400000000008020000010000800200000000800000000000000802000000000000000000000008040000080000020002000000004000000000000000000000000000000000004000000000000000000000000000000001080000000000000020000000000000000000000000000000000000000008000000400000000010000008000080000000000000101000000000000000002000400000000000028220000040000000000000000000000440008000002082000000000020000000000080000000000000000000020040000000000400000000000000800008000000020000000000004000000000040000000000200000008000100400000000000000000000008000000000000000000000200000000000000000040000000000020004000000040000010000000000042000000000000000000000000000000000000400200000008100200000010000000000000000000000000000000000080000000004010000000000010000010000002000000008000044010000000000008100000010000000040040000000000000000000000000001100000000100010000000000000000000000000000000000000000000000000000000000000000000000000002200000000000008000000000000200008000000000008000000000000000000001000000004000000c00000000000020000000010000000001000040020000000000004800000000101010000000400000000000010000000000000000040000000000808000080000000020040000000000000000000002000000000100000000000040000002000000100000000000020000000000000000008000000000400000000000000000000000000000000000040000018080000080000220000000000000800000000010100000000001000000000010010010000000400000000000200000000000010000000000100000000000080000020000000000000080002020000000000000000000000000000000008000000000000000001001000004000000004400040000000800800000000000000000000000000001000000000000000000000000000000200000000002000000000000002000800000000000000000000000000000000000000140000000080000800000000000000800000000000000008000000004000000200000002000000000000000000000004000000000000000000001000080000000000004001000000001000401020004400004002000000000000000000000000000000000000000000000000000000000080000000040000000000010000000000200000800000000002081000000000000000000000000002000000000000000000000000000000202000200000100800000000080000108400000000002200000000000800000000000000080000000004000000000040000000020000200000000000100084440200400000000000000000000000000000000000000000800000102000000000000000002000000000000000000800000000000400000000040001000000000004200000000000002000000002018000000000000004081800100001000000000000000000000004200000402800001000000200048200000020000000000000040000000000802000000000004000002001800000002000000000000022008000000000080000000000010000400000000000008008000014004000000004000000200000000000020004000001000000000800000000040100000000008000000000200000100000001800000000400002000000001000400000002200000000200000000000000000000000000000000000200000004000000000000002000004002001000008000400000002000800000010200080000000000002000002002000000000000000000000000000000000000000000000000000800008000000000040020000000000040000000000000000000000040002000002000000000004800000000000000040001000000000220001000000000000000000000000000000000000000200000400000000300000000000000000010000000000000000000000009000000080004000000000000000040000002400000008008000000000000000000000020000000001002000000000000000000000000000100000000000000000000000008140000201040000010000004000000040000000000080000000000080000000002000000000000000000000910000040000000000000200000020000801000000080000004000000000000804000000020000206000080000000100004200020000c0000000000008000800010000100000000000000000004000010088000002001000000000000100000000000000000020000001000000000000000000008000000000000000000002000040100000000810000010000002000000000000408000000000000000000000040002000000000000000000000040000000000000000400000000001000001000040000000004000400000000800000000000400000000000000004000005000000000000000000000000000100000002040004080000000010000020000000000000000000800000000000000400000000000000000800040000000000200080001000080000000000000008000100000000000004000000000220000040000000000801008010000000080001000040400241000040000040000040800002011800000000000002000000000000420000000000000080000000020010000000000800000000000000000000000000000200000000001000000140000000000000000c0000000000000000000400000000000100c000000000020000000000000000009000800000000000000000000400000000000001000000000000040000000400000000020111000000000000200002000000000000000012000000040000000204000000000000000000000000000000000800000000000000000000000000000000000400000000001400000100000004000000000004000000008000000000200000000000040000000004009000400001000000040000000801000000000000d00000000008000000000000080000002400000000800040008000000000000000008000000000100000080000008000000000000000020000000000000000200000000000000000000004001000000080000000010000000000000000000000000000000000000000000420020040000000000080000080800000000040000000000004200001000000000000000000008200000000000000081002004000000040001008000000000000008000200000004000000000040000000008000000000000000010000020000100000000084000000000000100000000000000000020000000000002040008000400000100000040000008001801000100400000100000000000000000000080086000000000000400088800000000004000001000000000000002000000200000000000000040008100008000500200000200020002000008400000000000000004000000008000000040000004000002020000000000000000010000000000002000000000020000000400400080000000000010000810000000000002000000000000080000002100000000002000000000000000040000000000000004200041000000400000120000000000220000000000080000800010808000000000000000000000000040000000000080008000000400000100008001000000000000200848000000000000400000000040000000000100000000000800000000002000000000000000000c00000000000000000000140000000000000100000000000000000000000000210000000000000000000000002001020800000800000900000000000000040000000000000000000000000000000800000000000000000000200000000000000000800000024110000000004010000100040000000000008000000000000004000000080000400400800200000060000040002000080000000000010000000000400000000000008000004004000001800000000000000000000008000000402001020000000000000008004000000001000440000000000000000200600000000000000000000000000000080000000000000000000000000000200000000001020100010000000000000000000000040000000010000000000000000010000000000000000000000080000000010000000810400000000000000000000000041000000000000000800000400000000000002004000000000040000010008000000000000080000000000000200004600820000000000000010000002010000000000100020810080000000080004000001000000000002000000000004000000000000000000000000000000000000020002000000014000000000000000000000000004000000040000000000000202000004000040000000008003000010000000800000000000000000000000000000001100004000000000000008050000000200022040000000000000000000040800020000008400000002000400100010040001000000000000000000000000800004000000000000014000000000102000000000000040000000000000040000000020008000004400000060081010001000800900000200000000000000000000000000010201020000000002000001200000000000080020000200000000010008100200000002020400080000004280000040000000000000080000800000020000010808000800000000000000020000000000000000000000000000000008080000000000020000000008004000000000000000000040000010000000000a00800000000008000000004000000000000000000000001000000000200200000000000802000804000000008000000000000000004002000000000000000010010000000408000000000080000000000000000000000000000000000000000000000000002000000200001004000800000003010000000001010000000000000000000040000200000000000000000010002000000000000000000000000400000000010000000200000000800001900000000000004400000000800800000000200000000400200000000000004000004000001000000101100000000040020058000000000000000800000000000000000000028080000010000800000000040100010000000020000000000000000140000400000100040000000000820010000041000000a00000000080000011000000000000000000800000000020000080080110000000004000000000000000000000000000000000000020000400008010001000000120008001000006000000000500000000030040000000800040000400200408000000100000000010000000000000002000000000210200000110001000100004400000000000885008000000000000020000000000004000000000000000000040000000000000000000001000000000000000000200001008100500000000000000000000004000400000000400400000000000000000000000000004000000000000000000000000000000000080000000000000020000002000000000000000400010000110000000000020080000000400000040000100000000000800000000008000000000008020000000200004000000000800000200084122000000000000800000800000108000000000000000000000000000000000000020000040000010004012008000001002000010002000000020050000000000000000000200002400000000180000000000000000000001000000000000000000000020200000000000008000001000200000000080000200000000000000000000000208800400000000008180000002200000400000000200080000000000000040002000000000000000800000000000000800200000200000000000000000004000100100008000000000000000000000100000000004000018000000010000000000000000000000000000000000000000200400200000040000042000000008000000400040000000000000000000000000000000000000000000000800000000000000000020000000001000000000208000000000000800010004000004100020000200000000000000000002000000000000000881000000002000000000000008000000000001400000000000000000000018000010000000080000200000000001008000000000000000000800000000000000080000000000000004000000008000000000400008000004000000000000000000000000000090014008000000000006020000000000400000000000010000000000002004000000100000000000000000004020040001000100000000000000000000000000000000000000000000400000004000040000000000020000000000000010000000000008020100010000006000001000008042080000000000000000004000000000000800200040800080000000001040000000000000200002000000000020408020000000001000000000040200002000000000400000000040000000000000000010000000000000020000000000000000004000000040000000400202000000000040000000000000000000000000000000000010000000800000000000000020008001040000000000000000100008000000000000040000010008000120001010000200000000000000040000008000000000000000002000000000004000000000110000000000000204000400000000010000000000002000100090000000100400000000000000000000801000000000000002000000400001000a0000042000000000000400000000000000200000100030000000000400080000000080000200100400000810000000000000220000010000000000000100100000000000000000000000000200000000000208008000000000120000810000004000000040000008000010000000000400280000000020040100000008000800061000001000000080080000020010000000000000100800408000000000000080000004000000000100001000000000000000010004000000000000010000000000502000100010000008000000080102002000208080000000000000400001000100600000000000080401000000000000000000800800002004000000000400000000000000200800400000000800040400000100000000000000080100000000000000010000000200100004200200400400420800000000000100000800000001000006000000000010000000000000002000000000800000200100000010000000000000000002000000008000000800000004000100000000000000c008004000000800001000000880000000010021800000000001000000100000000080004000000000000000000000000000100000000800000000000002010000080080410001800040002040000000002000000200000000000100000000082000000203000010000000000000000120000000000000010102000040000000000000000000000020008000000000108000000000000182200000000000000020000000012020220000000040081050000008000000000004000000000040080000000010100000000000048008000000008020000008040004000000800000008400000000000000001000040000000000404000000000000010000000000002000000440000040020000800000000000000000004008004000001010008000000000808000000400000000800001000000000008a0000880000000000000000000000000000000000000000002000000020200100000000000000000000200000000000000000000000000000000000100000000280000000000400000000001000000100000000420000000000000004000000000000000100000000000000000010800051000004000000044004000000008800020000000000000001000000000100000400008004000000000000000200000000000000000000000000000000000001000000002000000088400001000020000000001000040000200000080040000000000000280008208100040000000001010000000000000800000101000000040900000100000202402001000000080000000200010000000000000000000000100000000001000000080000004000008000000800000000000200000100000200000008000020000008220000020000000000004000000002000000000002080010400000000000000008008400000000400000000804000000000008000000000000000000000000000000000200000000000004800000000020300000000000000000000001000002000004000000020000080000180000000008100000000080044000800000000018000000001000008100000000000000000000008000000402000000002001080000100400200002010000000000000000400000001000000000004104001000000000800000008200000002000010000000000000000000000001000020001000001000000000000000000000000000000024000024080000000000800000000042002000900000000400000800000000000010001000000080040020000008000000004000500002000004000000002000000004001000100000200200090000400000000004000400400100000000006000000020000028000000000241000000020000a00400020000100800000000000100000000000000000100000000040004000000000000000000402000000002000000802000000000040000000000000000021010000800044000000000000020100800000100008000000200080000000000000000000200000100000000000002000000000000000000000200000040000000000000880000400000000220000000002040000200000200024000000000000180008000000810000000000000000100000000000002000000000000000200000000000004000100000200000200010000000001000000000010000012000080200000000000000000080000000200000000000000000000000000000000000000000000002000000200000000000000000080000000000000000000000000000000000000010000000000000000000480000000000800200000000000000000000000000000000000100000000000000000000000000000000400001000000000000200000000020021000090000000000000040000002000008000200000008000040000000000000000000020100000100000000000000000000020000008000000200000000000001000000000000020011001004002010008800000000800000002000000040000000000000000400400000000000000001000000800000000000000000000000000000200000400400000800000000000100200000410000000400000000000080000000000000000000000200000000000000000000020000000002040000000000000100000400080020000040020100010000400000000000080000120000022000000020004008200000000000000000000000000002000000000020000000000000000010000044000000000000010001000e0000008000400010000000000000000000080000020020000000000000000000000000000000000000000040001040000400004100001008008000000000000000000008008000000080000004000000000000000000000000000004000040000000000000040000000200010100000000000020000100000000000000000000000000000000000008000000000000002000000100060000100000008000000400000000000000000000000000000000004008000002000000000000000000080000000000010002000000100000000000000000000001040000008004004000000000000200a80000000000010000000000000000000808600010000000040001000000004000000000000004000000000000401000000401001020000000000200180000000000014000000010000080000001020400000000000000000000000000000800000000000000202000000040400000000000000000004018000000002000080800000300000000000012400000000000880000000010000100000000000040000000000000000000000000000000000100000000080080000000080200000004080140084000000002810000008000000000800000000000100008000400044000000000000000000000000100000000000000000002000000800500080100000000040014000000001203000008000000000000000004000000000000001000080402000000000000000010008000000020000000000000000000810000000000000400001100002000000000004000000000008000400000000000000000000000c000000002000020000080000004800000100840000000004000012040080000000000100008000000001000000000000002000000000106000402080200000030008800000001010000420001000000080000000084000000001000021000000000020000000200000000000000808000000000100000c00000000000202000000400000400000000000401000040000000000080000000400200004a40000100008000000000000000000002000008000400000000000001000000000000200000100000040000000000001000002020000000000000000000000080000000000000000000000009200080000000000000000018040000000010000800008000000010000000000001000008400000100800000000010080000080060000008010000000480020000000000004000008000000000000000200001000000000000040000004000000120000000001020000000000010000004000000000000000000000800800000000000002000000000005000000800000000000000000000002800000000008002100000010000000000000000208000000000000000000100400012000000000000000108004000000000001000000000004000022200000000000000808040000000100000002000100800000000000000040000000000000000000001000000000200000000c102000000020410020000800002000000800000000000040000002000000000001000001000000040000000000008000000000000000000000a0040000000000000000000000000000000000004000000010000000000000010000000800000000040000000000024000000000008001000180000020400000000804000000000040020000000004000000000020000000000000000000000000020810001000004000000000000800000021000000000000008000400000000000000000340000000000802001000000000200400000002000000000000000000001120000000000001000000000000000000000001000000001402204000080000000000008200000a000000400028000002000000810030010000000000020001008000001000100000400000000000200000000800000000000000100c000000800400020002000042004000208000000020001000010000000400000000000008000000200200000008000000000000500000002000000000000000004040000010000094010000000002000000100000000000000000000002000000000000002000000200000100010002000000002000400000001080000100000004200000000000820000000000080000000000000000000100048000001000a00000000080000000040040000001000002100000000020070004000004080000004404010000000000000000000000000000000020000000800800080010000000010000000000000000000000000004100100000000400000000000201000000000000200060084080030000010000008000100000000202200000000004022000000800000210001000000000040020008000008000000040003100000000000008000000800001002000002000000000000c00400000080002000000200200000000000041000110000004004000000100000400000200000000004000000010000000000810000200000080200020000000000000000000000201000002000060400000100010841020120400000300000080000020000004000000020000200000400080000000000210000000008000000000108000000400000000000000044000020000009000000000008120000000240000000000000004000000000000000000800008000000002200400100000400000000000080010080000001000000000000000200000000000000000000008000002000000000800800000000001002000020000000404000000000000001000000000000004000000000100800000000000200000001200080000000000800000000000100000000100008000000000000000000004040008004400000009000080000000000000200000000020000000000000008000000020008220000000000000800020000000000000800000000000400000000000000000000000000800000000000000000020080000000000401000000000000000000840000020800400060004804000000000000400000000001108008000000080000000000000000008000040000080000400100000404000000000000010000000000002000000000a00000000000400240000000000000001008000000000000040000000000000000000200000000000241000000000000020000000002400000000200200400000080000000100800000000100442002400000090400000000021000000000000000000000000000000008002000000040010008000010000000000000000050000000000000000000000000001000000000000000000000a0000000080000000000000000000040880000000000000000080000000000000000000000104080000400000010000880800000000200000000000000080000000100000000001000000000000200000000000000000002000800200000000200000000000000000000018000000000000000000004000100000000100011000000000000000000400000000000000010000800002000200000000000000000200040100000000000000000000400020000004100000000000001400000000100080000000298000080200000000000001b00000000800100280000000040000000040000080000000101000000100062000000000004000000020000000004000080000000000010000080000000400020220000002000040100002000800000000000000004020000000100000000000000400000008000000000402000000000800000000000000000000008000000800000000000000000008000000000040120080002800000000000000000000004200000080000000000000001000000000000000000000000000000000000008000082000800000000010008000000000000000002200000200000000000000082000000000000000001000100000000000000000880810000000000000000000000000000040000000000000000000000000000000008302010000001000020000004090000000000000000030000000040000040400800000000000000000000000000000000000000000000000040440000008000000000008000800400000000000000000000a000000000001000000008000000000400000800000000200010000000040000000000000000000000000100000002000000000000904000000000000000000000000000000000000100000000104010000000080000080000000000000000000000010000300000000081000000800401300000008000044000000004040000000000004000000000000000000000000000000008000008020000100020020000000000002000000000800002000000000000000000000002000010000000000000000000000024000000010020000000000080000080002000104000000000000000000000200000000000000000000000000000000000000000000000000000000000000000200000000010000080004001008240000010000002008000000000000200000300000000000048010100000001000000000000000008000000000000000000000000004080000000000010040000000022000000000000002400010000000000000000000000000000001200000000000080002000100000004000000000000000108000000000010000000000001001004000000000006800000008000864200040010000000080040030004004000000080000000200000000000000000000000000000010000000000080080000000000200000000101000000000400000000410000000000000004020000000001c00020400000000000000008000000000000800400000800000000000200000000004001400012000200000000010000008000000000000000000000000000000800000000000002000080002000400000000000000001000000000000000000004000004000081000080000000040000000c00002000000000000000100000000000000000020000000100000000000008000000000000010001000002004000000000001000080000000000000200000100000040080000000000000020000000000000000200000000000000000003000000000000000000000000040010100000000001000000000000000080000001002800000000000008004000801000000000200914000002000002008000000000000000c00428860000000000008000000000000000000002000000000010000000100000000100000000008000000080400000000010a400000000010000000000200000000000000000000000000000004000000000000000000000000000000000000001000010000000000002000000000002000000000000000000000000000080030008000010000000002000008000002000200010020100000100000000001000800000000000000020000000010808000000000004000000000000000000000400000000000000000000000008200000200000000000000100000002400400001000000000000000010004000000820000000400000040040000007010000800010000000003000000000000000000800000000200000000000000200000000000100000000000000000040800040000100000000000000c20000100000080000000c0030000000000020001100000a00000000000080000000000200000000008000000000000020000000000004000000000001200002000002000000000000000800000200000000180000000000100000100000000000000080000880010010000010000020020000000000400200000020002000018000404000000000000000000010084000000000040000100000008000000002002000000004000200000000000000000000140000004200020200000000000004000040400000044000000000000000000000000000000002000000040200002000000000000000000000000000004084000008000408000000000080000000000010008000002000000042000000000000210000000000040000001000000000000000100000102000000000000001002000000000a00000800000000000202010004c0080040000008000000000002000002000008000000700000000000200000008400040000440000000000200000200000000100600000000200400000000000080200020002000040800000000800100200000000000000010000000000200000000011200020000000000000000004020000000000400200000000040000000000000000000000000000020000000008004020000000800020000100000000080000000000010000000000c000000000000000000100000080000000000010000008010800002000004000104000000000000000000000000400000000000000400080000000001000000000000200008080000020000000000000000000002000002400000000000000000400044010000008000100000000200020000480000000004000020002100000200000000000040000000000000006000200000000400000001018000000000005022230000000800000080800000000010000000000000010000000000000000002000000010200000000000000000010000000000000004040000000000000000000000000100008020000000000404020000000000000000000000000001000000800000000000804020000000000000000020000000002000000000000000000000000002010008100404008000800400001000000000000000000000000000000000000000002020000000000008000000000001080000000000000000000000000000008008000400000000000000100001000000200008000000000000000000020000010000001000000000000200001000800008000000010800000000000000000080000000404200000000000000000000200000010000000000800000000000000000000040000000004000400020000000000000400800080000000080000000040000000040000002000000001200000020800000114000000000a80001c20000400000000000200000000000020000041000000002080000000000020200000000000000100000801000000000000000000040000080000000100000020000020000010000400000000000000000800000000000020000001010020000000000040000010090108000000080004000000000000800000000000200000000000000000080000000000000220800000000040000000000000000002000000000004000000000000000002000040100000000200000000000002000000800000000100010000000000240004000002000000000000800040022800000040000000008000000000020100000000000002000100000400000200001000000000022001000100000004100240000000000000000018000080000040000000000020000000000800001000000080000004000000000000000000080000000084480000800010000100000001000100040080040000008000800000010080000000008100000010000020000000000004800008800e000002000000050000000000402004000000001000000000184200000008000000000000001000008000000200005000400000000000009000000000000000100000020000000400120002000000000402000000000080000400000410021800000800000000000000000040800040000000020400000000000000010000000000000001000000000000000000000800040200000000000000000000000000000000080208010000008000010000800000000000000801000000000000100010001000001084000000000000010000080200012000000040000000100000400000000010000000810000000000000000000000000800400000000000000100020020001000000000000000000000001002400002101080000000000201400000000000000000000000000000800080000000000000000020100000000040000400000000100080000009004002000410000000000100400000020000000040000080100000000000200100000000040000000200800028000000000800000000000010000040000000000080002000000000040002000000008004000008000080001010800000000000000000040000108000800000000000004000000000008010800000084022000000000004000400000a40000001000200090000a000020800000000000000000000000001000000000000000001000000012000032000004800000000200000000000040400010000000000000000000000400200820040800140000000002020400200000000080000000400020000100000000000000000002001008100000000004000000000020a0000008000200008000028002000800004000020000000008100081000002001000000000240000000004000000000020002000000000030200000000800000000040002200002000040400000000020004040100000001000040000100000000001040000004002000000001000008000000042000000000000000000000800000000000000010004000000000000000000000000000000004000200000028000000010000000000020000002000020000080000000001000020000000000080000000800000000000000000000000a0000000080000004008020200200000400040280000400400000000000020000000020000008020800008000010000200020000000000000000000000000000000000000000000004000000001000000000002000000200000000000000002800100000000000000080008000000000040c00040801000010000100000000000000000000000040000000000000200002100010000000020000000000000000000000000000000000000100001000000000400044000008080000800210000000020000200000000000000000080001000000000000400000000000000000060020200000040000000104082000020000000008001000000000000000008000000000000000000000000000000000000000004000000010000004800000010300010000001000002000800000000000000000000800020000000000040010000000000002000000000000000000080000000000008000000000002000000000004000041000000000024000010000000004800000000000090000000000002000000000000000000000000000001000000000000000000001100000000000000100000000000000000000000000080000000004000000000000000000010001000400000040000000000000002001000004000000000000220000000000000000000000800000080200000000000080800800000100000000200000510000000000084000000000000000800002000000080000021000040004000000000000000000000040400010000000002000000010100020000002040100800000008002002210000000040000c000000000001000200000000000000000000000000080000000010020000000800000001000000000000800000000000000000020000020101020800002000010000000000002000048000000000800000000000000400000004000004412000080100000000002000008000040000000000200000000c00800800000000000100000000000040000010000000000800001000000008000000000000000c00000000080000800800000000000000000000000400000000060000000080000000000400088000000000020004000010008000000080001000000000010080000000808000000400000000400000000000000000000000000004000000000000400000000080000000008002000000000001001000000000000010000000000000000002002000002210020000040000000000880040000040100000000c00100000040000000000000000400000000000200000000000000000201002000000000800001000000100000000000100000000000000000010800004000000000010000000000000000000001000008800000000000000000000000404000000000000080200000000020000000001140000400000000000002002008000000000908200000000000400000000100088000000000000000002020000000000020000000000000000200000400000000000008000000000000820000200000400000000000000000000800000002000000000000042000000040010000000000002000000000000000140000000040000000000000000100000000000000000002000000000008000002000000002400020200080000001000000204800401001000004002000000000012000000000202001000800000000100000800000000000000800000000000000000100000000400040400004001400080000000a01101000000000200000402400000004002000000000000000000000000000001000880000040020000000000004100808000008000000400000000000004040000001020000300800000000020000000000000002400004000000800000000000000200000000000000000000000400000000800000080000000000400000002001000000040004000000000000000000000000020200100001000000000400000005010000400001000800000000200000000000004000080000800018080200200000000040000200000000000000200000000000000400000000000101004000008000600000400a00080002008000000000000000000200000000000080080800202000004000002000200000040080000000000000000000000000008004800000000000000000000000002000000200020000002200000000000008004800000000040080000040000100000000004000004000000000000000000104000400000021000000000800000a10000000000100000200000000000000000000050000400000400040000002001008003000000200000000008000100008002001000000000800000180400200400000008000080004000000000000410800000080002040000000040000200000000000000000000000000000000000004000020000008000020080000000002010000000088000002000001000000000000000000800000010400000000100000200400000000000000000000000000400000000400000000000000000000000000000000000000000000000020010000000000400000002000000000000000000000018000800000000080000000000100000000000000000080000900000001100100040020000208000000100001000000208408000001000000000080000200004500000000200000100004000004010000400800000000080000020040010000000000040001002004010040200021000000000000000000000802000000200000010001040020000000004000000000000800010000100200000008000040800120000000000000080210040800010000000020200200410000010000000000000080000c0000000000000000000000000000000090000000000000000004000000000008000002000020040000000000040248000001004000000208000400000020000000000000000000000003000000000000000000020000001000000000000000020400000020000002000000008000000410000000001000010000080022000108088000000011000000000000000100000000001000000002001000000002000100801200003000004000200000080002400004800000a0000000100400240000200c0004000000108000000022100000000000008000002000003000000040000018000000420001000000402200000000000000000080000000e0120000040000001000000000000004001000041100800100020000000000000000000000000000000400002000100000a0200000001000200000040004040000000008c0400020800000000000000000001000040200000000008000000001441000001000000000000000001000000000300000200200800000002000000000020000000000100000000000008000000000080400880004000000010000000000000000080000000000000000100000208800000010400800000000000100001002000001000000100000000040020000000000000000000006000000240000000000000000000000400002080000000000800000000020000140000004010400400000280020080000000080220400000000000001100000000000240080000000020200008000803000000042000100000000008000000000000000008001000000000800000000100000000000008004000004000000010000000800003000000402008200000000410008000000000000020140000000000001400010000000080000000000008000400000000008000000000001800208000000012040000000000000100000000000000000000800000000002000004000008000000000080000020000300000100080030008020001000002000002004000200000000800040000000000000000000000000000000000000100000000000004000000800800080400000800004000000040000000000000000000008000000000000000014000000000000000400080000000000000000000000000000000000000000010480082000000204008000800020000000802000080000000000000800040000009000200100000010100020000010000002000000000000000004100000800000000000002080000008000c1020008004000204000004000040200000000040400000002000000000100000400000000000040000000000a8000000000000000802000000840401000002000000000000000000024002000000040010001080000002000404022820000000800000000000010000000000000000000000000002000000000000000180000000040002100000002002800000200400000080000000100000000020800040000000000300000800104000004800020000000000000000000000000000000184002800400000000004000000000040000000000000004000040000080000c000000002000012010080400002000000004000000000800200040000000000000000004000000000000000010100000000000000c00000000000000400100400000000000000000004044802000800000000040100000000000000000400800200000000000000000000000000000000000000000000801000020000080000a0000104100000400000003000000000100000400000000000800000000008000008200000000000000000000000000270000000000000800001000000100000000000000000200000000010000004000000300000000a000040c00000020000000000004000000000000400000000008400000020040002080048000200100000000000000000200000000000000800000000000101000010000000008102000000000000000000001008000000000000000000000000000000480400000010000000880001000000000000009800000000000400000000000000410000810200000000000000080001000040100000000010200000000008800000000010020000000000004000000004000020010000000080000004008000c00c00000000004200000004028000000002000000000000000000000042001000000004000000002000000000000008000200000009500401000000100000240000020080200000000000800c000000000002000040000004008040000000081000008000002000001000000040000000040020000001020000000000280080200004010010020420002100000010000000200010000000000000010000004004080404000200000000800000000000000000000000000040000802000080200000008000020800001000001500000000008040000800000800000001000c00000000000000000004020001000100000100000000208000000000000000000000002000002800000000080000400000002200002080010040000410000000000400040000000000002000000800000000000000480010000000000100000000080000200101000800000000000000004000000100000080000002000000000000080104000000000a00000800080040080000010001000000080020000080300008000000400800010000009000400000000200000000010000008004202040000000001009000008000000020000048000004000000000020000800000000000000000404000080100080000000000000000000000004004000000000040000000000009000000000000000000001102002100008000000020010000000400000040000000040000080400000020010000000000000000000400000010000000100000004000200800000000040800000004000100000000004000000300000200000000200040001000000000000000000000080140000040000000000008003000008000002000000400001000000000020000120000000088004080000010100014400000008012000008000200000000000004000080000000000000040000100100000041008002c0000000000000000000004000080002020201000000002040900000050000000110000000010004000400001000000040001004000300000420840000000100040008000210008000020000001600004000000000800040000000000000000400000000000080000008000000001000004000000000000080020080000010000810000000000001000000000020000000000000048000000000008100100002000020000000008004000000000000840000000100000000000000000000000000000400000400000000000004004200800040000000000000000000000030000000010000000000000000000000000000000000000400201000006000500080000000000000000000000000008020000100002000000001000000000020004020020000100c0000080000002000000000000000800000000082000000000000000000002440000000000020000010000000000000000000020000040020008080200000000008040c2000010014010040000008000402400000040000040a000000000080100c0000010003000800000040000608000020000080040000010000200000001000000800000100610002000000101000400000428000000044000000000000002010400480000200000000004000010000000001000000000000000001000000000800104000000202100c0000000400808400000200100801000000000002000000008006000000000000000000000080000200000000000000000080100000400000828000000000200000000080000000000000001000080020000000000000000040000002000040000040000000000008000200200100000000000000400000008040000000040000000000000000000000000000000000100300000041000041c00000000000100000000800000000000010000000400002000800000000000000440000000000208000000440000008000000000000000000080000008080040000000000a20000000000000000000000
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1286602751 4 lowWeights highWeights (1286078464+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1286602751 5 lowWeights highWeights (1286078464+i))

section Proof


private def parentMask : ℕ := 0x2000000000000000000000224080000010000000200000400000040000000000000000000000000000000000400400000000000001100000000000000000400e0000000204000000000000000000000000100000000080000000000000120000000000000080000002004001000001001000000000001000000000080000001004000000000000040000100000000000000400000008201000000000000400000000000080800400400080004000000100000000000400100000000000000000000000000080040000002100000110004000000020000000000000000000000000210002002000000000000010000000000001000000002000001000000000000000000000000000000800000000080000208000000000004000000000000000000040000000000000020000000000000002000000000000200000000010000000000000002000000000000000000000000010000000002000000000000000000000000002000008000000000001800000000000080000000000400000000000000000000000000000000000000080000000000000800001000000000400004012001800002002000a00000000800000000000000000000000000000000000000000000000000000200000400002000000000000001000000000040000000000010800100000000000000240000000000000006000004000000001000000000000000000000002000000000800000000000008200400000000000100000000000000000000000002400200004000001100000c0000020040000200000018100000000000000000000000004040000001000800000004000000000000008080000000000008008000000040000000000000000400010000000004000081000000008000800000000000000000000000000000000001020000000000a01000000000000000000000000000000004000000000200000000000000004000000000000000000002000000000000000000050020002000002000000000000000000000000000000000002800000000200000000000000000000000004040000000000000000001000010102000204100000008002800000000000000000002000000000002000000000000000000000000200040000010010000000000000180000000000000400000000000000000200000000000000000080400000000000000000011000000400040000000080000000000000000000000000000000000000081400001000000000000000002020000000010000200000018000020000001800000000000010000000000000000002000000100008000000000000022000000000004000000000000200000000000800000000000000004010000010000000000000408200400a0000000080800000000000000000000200000000008401400800000000000000000000010000000000010000008080000001000000002000000000000000040000000000000000000800040000100c00000101800000000020000060000000000000000000820000000000280000000440000000004000000000008000000000000010000000000300040040000020408000008000080040000000000000000000000000000080000000008000008000020000000000000000010000000000001080000000000000010000000000000008000000000000800000000000000010202000000001000000000000200020040000001000080000002000000001080000000000004000000000000800002000000000000000040000040000004000000000000000000400000000000200000000000000240010000010000000000800000001340000000000000800000200020100000000010000848000020400080000000000000000800200000000020000000080000000000110000000000090040000000000008000000000000000000000080000000000000000800000000000000000000000008000010000000400600000000000000000000000800000010008800000100018000000000000020000000000804000000002000000000010000000000000000000004000000000880000000000002000000000010000000000080000200000000001000400020800100010000000000002000002000000000000800100005000000000000000000008000000102088000400000001000000000002204000000000408000000000009000000000000000021000400a0000000000008008000000000000000000000080000800000008000040000000000000100000000001020000000000800002000000040010008480040000000000004000004000000000400020080080000002000000000000018000000000000080000000020000000040000000000000800800000080002008000000000005000000000000000000000040002000000840000000000400a00000100000040000008000000000000000200002000100400010000400000400000005000000000000200000000120200000000000000000040002000000000000004000004000000000410000100000000040000000002008000c00000080400008020000000010020000000800000000200400000000500040002000001004000000801300000000000000010010000001000000000100000042000000000000080010008000000200000004000050000000040040000000004000000200000000000000010000024000001008000000000000000008004000000000028002000800000001800000000000000000010000000000000400400000200000400000080800021000000002000200000000400000000200000000000000800000000000180000020000020000000000800000000001000000000100000000020022000040004000000008080000100000000000000008006000003040000100002028000080020000000000000004000000000002000000040130008004000000001000000000000000000000040000808008000000800000000400000000000000020018040000020000000004480000000100010000000000002000000000000000000000000200202020200200000004200040000200800000000000000008000000000000050020000100000240000000400008000000000000000400000b10100000001000000012000000000000080000000020000000000000000000100000000000000200200000100000000000000000000000000000000000008000002000000000000400100028000000000000003000020000040000800000000000000000000000080000000400000000000000008000000000000000000000000000840000800000200000000000000b81000200000100000040000000000000004028000100000000000008000010000000000000000000001000000000000000000000000000000020000000000400004000000000050000000000000000018000000000010000800000000000000004800001000000000010000000000000400000000000000000000000042000040000000000000000000000000000500100080080080020000000040000010000000000000000000020004000000000000002000000002000000080000000000004000000008001000000400000000000000001000000000000005080000244200800001040000218000000000100c1000000800014004000208000000800020000000000000100000000000000000800000002000000002100408000800800001000000000000300000000001809000000004000000000000000000000000000000000080101004000080200000000020040002000000000000000000000820400080000000008000200000000002044000000000100000000000002000000000000000000000000000008000400000000000000000008000000400000400002000102000000000000001000000000000000080008002000000003000000000000000000000000000100100000400000000080000000000000000000001000000002000000000000000000020040000000009000000802000800804000000000000040000008000000000000000a000010000000000000000000008000000000000240c0010000000010002000020002080000000002001000000000001000000000000400001000000000000000800000031010000000000000000000200002300000100000000800000000000100008000000000000020000008000004400000000004040004001000002000000004010000000000800000200000000010000000000400001000000000002000000000010400000000000001000000000000200000000001000800000000000100000002000000000004000200000000802000000002000000000000006010000000004000006000000000040480000000200002000000140204000000000000000000000004100000000000000800000000000004000010000400000000000000000000000000000000100020100000000280001000800000080204000020000014000004001000000000000000060800010000000100000800a0002010000000200000000000000c0000000000098000000000000204c000000000400140000001000020008000000040000000000000008000800000000000000004000000000000000080004001040000000000800000800020800000240000000100000000000000010000000000000000000000a0041008002002000100008000a00820400000200080000000000000000001000001000000000000004100002000000800420010040000080000000000200800000002000000000000000000000000000000000000840010000000400000000000008010800000100000000000000000010000004000082200000000000000800400000100100000000000000a0000000000000000000000000000000000080400080110002000000008000000000000008000040000210000008024000000000000000000000000000000000000000000000000c00400010000040000000040000a0002000800000420000000000000002001800040a0000000000002000000000800000000000100000000010000040100000000000100000100000020010000000000000000000000001000000000000040000000080000000200000220000000000040000000010000000000000000002200800c001000000000000000000000080000000400000000000002000100000008800000000000000008000000008000000000000000000000000000000000802000100100000000800000020004004000010008000080000000800000100500000000000000800000000000004000080004000000020000000000000000000400000400000000008001000000000600200010000020000000044000000020008000000800000000000000010000000008080000000080000000808000000081000000000004000000000000000000080000001000000001000100000000000000000000000008000000002008000200800000000000002000000000000400004000004000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000040000000000000002000000040080000100000000000000000000000200000000000000000000000000000020000000000000000000000300000000002800000000000200200000000000000000000000810000000000000000000000000000000000000010000000000400000000000001000000484000000800000400001004000080000000000000000100000008000000400000100000300000010004040000000002002100000000080020000000000100000200000001808400000000000808000000000040000000000000100000000000028000000000200300000000001000000000002000412000000008000000000000000000000000000000008000000000000000000004000000000000000000008000000000000100000000000200000008000000000000002000000000100800000000004000000000000000000000000000018040020000000000000800000040000000000400000000000040000000200000000210000000600000000000001004004000000200000000000240000000000000000000002000000000000000000000000000000012020000400002000080000000010010000000002000008400220000800000000000000000000000000001820000020000000000200009000000000002000000000000000020000000000000000000000000802000000400000001400001000080000000000800000800100000000b001000000000000000000400000801000001008200000800a0002000000000200000008000440010000000080000000000004200000000000050000040000004080000000000010000000000002280000000000000000000000000008800000000040000000040000000000800000000090000000000102008000000000000000080220000800000100080000800400010000000000100000000000000000000000000000000000004000000000000000000000000300000000000010000120000000010000014000000080000000000000000000000020000000010000000000000804000000044000001000000100003000010001000000000440000000000008010008000000000000000002400001000000000000404000004100000000000000000000000000000000000040000000000000004000000000040020040000000004000800000000000000140000000000002000000004000004000000000000000000100000000000000000800023000000000012000010000000010000000000000020000800880000000008008020000000000000080008000408000000010000000000000000800002000020000000202001000400000000000008000000000000020000080000004402300000000c01000080000002000000000000400000000000000000000000000000000000000400000000000000000000004000000002000000000004020800000000000000000000008400002000000000009000000800000004000000000400800080000100000000100200000010000000800000001800100000000000000000200000040000040000000000000400000000800080000000100000a004000000010000000000000020000000000000200002000000100000040000020000000040000000000000010000400100000000000000010000000000002000000008000000000000040202000000000000800000000040180000000201010022000000000000000000000c800000800040020200118000000000000000000002100000100400000000000000040002000000000000000800000000000000000010000000080000000200000000400100000000000010804000000800004000040400000000200000040000080001000000a00200000000008040000000000000001000000400080000000004000000000000001004000000000020010020000000002000008000000000000100000000000000000000000000000000081008000000000000026440000000000800000000000000040000000000820000001000002004001000000440000000040000000000010401000000000000200000000018020000000000000000000000010000100000000000000000000000004000000000000010080000000002002000004000000000000000000000010000000000000000000000000080200210000000c0000000000000040000000000000000010000000400000000000000000000000000000000002000000000000000000000000000004010000800000000000000004000000000000000010000000000000000100221000040100000000000000000000000000000000000000000400000000000000000000802000800000400000000000000400000000001000000000040000000000000000080000000000100000002040002000000000010000000000000000000c00000000000000000000004200080000000000800000000000000000000000000000000000080000000000000080000000100000000000000800000200000000008040000040840000000001000000000000000000800000008000050001040000000000000000008a00020000000000600000100c000000100000080000080000000000000010020040000200000040100000000000000000000008000000000000000000000000100000020048000400000000000080000200000020000000000004010000000000820000280001000010000400020000001000000000220000000000000000000000800040000000402000000000000000010000200000101000000008000000000001000000000000000240000000000000000002000000000000000400000000000000040000000000000010400000400088000000000001001180000000008402040000082700000a100000001000009000001080001210010001000800000200002000000080000008000020280000800000040000000000200000000000000121000001000000000000000000000020000006000000000000000000000800000140000002000040000000c000000000008000a00000000000000000000008000000010000000046000000608040018000000000003000000000000004000000000000000000000480000000000002800010000000000040040042000000000000000000000000500000000008000000000000000000000200200080400000040040000280000200200020a000000000801400040000020000000000000000000000000000000040000100000000000000000000080008000000000000000000000020000000000404008000000000020000000004000000010804001000000400000000000000010000000000080000200000000000000000000000080000000000000100004000000000000000020000001000000000000020000020000000000000010000000000003000004000250000000000040000000000000000000800000000000104000008000008000000000000000000100000000000000000001008000000000020040000000000040000000000800002000008000000006400000000000000000000080000004000000000000108000000000000000100000000000000280800000000000000000000000000001000000000000000040000000000000400000008004000000000800800000090000000000020000000000000080000000000010000004800000000000080000100000000010000000008000000000800080000000000004000010000000000000000c000000000004000800020000200001000000000000000000001000000000000000000000080000000000800200400000002000100000000000000000000000000000000400000000000020000000000100000000042000000000080004000000040000100000000000000400020000000000000010000000000000000000400000000000000000000000000000000008000000000000000000000000004000000001800100000000000008000222088000002002000800000000040000000000008001000000000000000000040000010000000000000000000000000080a0080000000000000200400000000040000004010000200001001000000080000000400000000000000012080082000a0000100080000000000048000800000000c00100000000000000082800004000000000400100004100800080000010020400000002000804000000000000000000080008000002010200000400000040010008400800000000001000000000000200000080000080020000000000000000000800000000000000020000000000240000000000000100000100000020000000000c0040000000004000000000008400000000200000000000000000000000000000000100010000000080000000100000000000000000000000000000000000000000000000020000000020000000080000000000400000000000000000010000000010000000000000140000000008008000001000002082100040000000000000000800000000000000200000000000000000000000000000000000001000004010001000000050000000000000000800080040000000000020010040400020000000000080100008020000000080000000000004000000000000000000000000000000000000000000000600008000000000000000008000000001000000000000000404001000000008800000004000000004a000000008000000000000000000508000000200000020c8060000000400100000000002002000000000000000000000000000000020000000000000180000000000310000800000000200000000010000000020000000000848000000000020200100004000000000000002000000000000010400000000002000002000000050000000000000060000004000000030200800001000040100000000000000000002000000008000840000800000000000000000000000004000004000000000200000000020000000020010088000c0000001000000000000000002100004004000000000400002040000008200000022000000000040000000c000100100000000000000000200000000010801080000000000100000000000000000000001004000000000000000004010080000000010400000000040000004502000010000000000810000000000100010000000000102800000000000000000100020000008000002001000020000000000004400000040010001000080004000a00000208400000080040000000000020000800800000000040000208100000010004004000000004400001000000000000000040000022400000000008000000000200122000800000004008000000420001000000000080000000000030000200000000000000000000000200000000000008800000400002100000000000000080000000000000000001000000000000404000000000000000000002080140000400000000090400000000000a0000000000000080000000000010000000000000000001000010000000000000000000000000100210000000000400040000008000000000000200000100000000000000000400000004000000100000000000080000004000000000800000000800000000020004000000000000408024000000000000000000000000000100000010c000000000000400800000000082020000000000001000000000004001000000000080000000000000020800000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000000400020000000000000000040000000002000804000000000000000100000000800002000000000000000000000000004000000800000000100000000000000000008208000000000002000000000200000000040000000000000000200010050000000480000000000040000000000002010000000000000000000000000000001000000000002900004000000000400000000000000000000090000000000100000000000200000000000000000040000000000000010040000000000200000000000000000000000000000020000020000000200800000000008062000000000000000001000110000800080000800400000100000001800080040180010020000002000000000000004000000000200840000010000000040000050000000000004240000000000008000040000000008000000000000020000000000004000000000000000000800000000000000000000000000000200000000000000480200008000400200000000000004000000800000200000090000000000000000200000001080000020000000000400000000000008000000100400420040000000004000004400a00001a00000501000000010000020000000000000000000000000400000020000000000008000000000000000000280000000004000002000000010000100000000040000000811008000000000000080000000002000000020400000a00000004001000000000000000000000400000004000000000000000000400100000010000000000000001000200064422000000800000028020100000001000401000000000000000000000000000010008000010000000000000140000000000008000000000000000004000200000000040012000000000000000000000000000000040010040000000000000000000022010000000000000004000000008000010000000000044000000000000010040000000000000100000025000000000040010000400c0000200000000000000010400000008000000000000000800000000000000000800000000000100000000014000000000001000002002000000000000800020080000000000000000000001000000400000000000000006000000000000000000000400000002000000010200000000000005802040000000100018000020000001004081000000000000000000080000000000008000080000100800004000010000010001000004000000004000000000000100000004400000600802001002000000000200000820002000000840000002000000000020000000000001000000000000000000000000408000010000140002000000004000400000000000000000000000000200001421400001800002000008100900000002020088000000008002000020000200000020028000801004000000100406b000000200500000000000000000100008000000000000000000000010001000020000000000008002000000000000020080000000000000400000001040000000400000000000800200000000000000000000000000000000000000000000020020000000000000000000010200000000000420000000010000000080020010004008800080000000020080004000080004000000000000001804000000001000020010000000080000000000000000000200000200000000024000004000008000000100000020000000000004100000010000000404800000000080000008000000200000000800000000000000000000000000008001000000000000000400002000000030008000200001001000000000010800000000900002200000101000400801100200000110000000080000000000040000000000000500a000000000200020000020000004000000000000000000020000000801000000000100004000000000400800100000000080000000040000000000000000000000001000000000000000000000008000000000084000000020000000000020000004000110400000400000200090000000000008000000050000010000000008820000802000001000000400000000004020000000000008000000000000000000000000000020400000000000002000000000800000100040000000000200100010000000000080004000008000080008000000200000800002000000000000000108400008000001820000000001804200000000021000008000000004000000400000800000080000000000000000001000300100000200400000000000000000008000000000000000000021000008020000004002000000000008000040404000000000000020010000000000400045080200000108000000000000000000000000000000060000000200000000000010800800000000100000000000000000000101000000000000000000000200048800000000000000000000000000100000000002000004200000080200000008000000004001000008020a0000000800400000000a00200000009000001800000200000080000000000004100088000801000000000800000040000040000080000000001001000002000000000000000000000001020000000100000080000008000810000040001002000200028000400000080000008000000000800000401000000000000000000400000000000000002000200000000000000000008000000000000000000000000c00200000000000040000000001000420040000000000006080008804220001001000a028003000900081000000000000000000000000000000001024000000000080000400040000000001001100000000200024000000802000000000002008000000000441000000000000000430004000000000200000008000000040000000400040004000000000000000040400000111000000000080000000000000000000000024000000000022020000000002082200006000010000020000000000000000000000000000000000000100000000000000000000c0000000000000000080000004000000000000000002000000020080408000000044000000080000040000000008000008002002002000000000004000000000008000010000000000000000000000000000040000000000000000008004000000000200010000400000002000000080000008000201020000000000000000000000000004004010000002000000000000000000000200000008000000200000000000008000000800000820040400000004000110000000000100000080000000008008040000001000100000000000000000180080000000000400008000000000200000000210000000000000000000000000000402001204400000080002110000000000082000000000400000000000000000000000000000001000000000042004000100000000800000000000004001000000000000000000000000000000000080402002000000000000000000800000000002000000100000000c0000000000800000000000000810000000000000001000000002000220000000100000080000088080010010000400000001400400000000400080000002002000000200000000000020088080000014000000800000000000000000010000440020040000000000000000000000000000000110000010000000004000000000000000080000000000000000000000000000000000000000044000000000000001410000000000000000000000000000000004000000000000200000000000000000000020000040000000080000000600400000000120000000000004400000000880080000000000040040000000000001001000000020002000000000000008000400000001001000000000000000000000000000240020000000000420010010000000000000002000000000000000000000000000020000000002000000000000004200000001000000000000000000040000400000000020010000000020000004004000010804400000000828000000200000004000001000000000000000000000000004002000000000000000900000080000000000000000000000020000002000000000000008000000000001000000000000008000000884000000000000000800000000020040000020000000200003000000001010000000000014000000000000010000800000000000000000400000000000000000000000000408000000802000140010000000000000000000000000000000000010080000008000002000000000000000040000000800000000000000005002000000000010000000000800000000008000000200010000000000000000000020000001000048000200000a000000000000000420000040001120000000000000000000020400000000008004000000000000000000000010200001000000010000000204000000000000000000020082000000800000001000000040400040440000000000000000010000001000000200000004040040021001800040000080000000200010000000000000000008010100040000010000000000200000000000000000802000000020000000000000200000000880000080000000000400000810000000000040080000000002000000400001800280000000202000000000002800000208101108081020000008000000050000001000000000c00000000000000000000040040000800000100000000001020000000000200000002000040000000000000040000000001000000000000002200000000000800000002000000400400000000000000000040100000000000802100000000100000000000080000000000008000020000000000000080440020000030000002001004000000000000088000000004000004000000000002400c00008000400000800010000000004200c0000020000000000000020000000000000080000000080010000000040000040100000100000000000020000000400000000040080000001000100000010001020480000000000000200000000400002000000000000100000000002000400102000004100100040000000002000000000000800c00400000010004000000000000000000000000000000100000080800000040040000000010400000020000000000000020010003000000000000000000020800000000000000060000002000010000000002000000000000000000001000000000000000000000081000000010000000000000000000000800004000020000000204000000090800000000000000000000800000000000000000800000100002000000001c0000004008008000080040002001000000000000000100020000000000000040000000080000000800000002200100000000000000000000000000000000000000000000000000800800100000000008000e3020000080020000001200000000000202100000000000000200000000000000000040000000400040200000008022400000000000100800000000000402020008004080800080010000100010000000004000000000000004000000004000000000000010000000040012000800000000020040001010200000000004000400000000020000000000000000800001004001000000000200000100000000002000010800000000000000200001000000000000000800000080000010000000400000040000000100000000000000400000008000080000100005000000044100000200080400000180000000000000001008200000000000000044000080002002000000040420000200020000000180000000000000400c000420001820000003000000001220200080800084000000000000800000000000000000000000000000010810000100000000000000000000000000008000000400000000000000008000000000000020002000000004000000200000000100000000000000004000000600000004800000000400010020000000000000100000000400000000200000010410408800000001010100000000210040000000000008002000000000000000020400080000000000000400000001000000000001000000040000004000000100000800080000000000000020000000000000000000040000000040000000000000000000004000000100080000000000110020001000000000001000000080000200000000020000020000000000020000200005000018000000000000000000000000000010080000000400040000000004008040000000000001004000200000000000000020000800000000000100080020000000080000000000001000000000000000000000020080800000000000000000000000000008040008000000000000000000000000200000000000020000000000001000000000401808000400000000000000810020000009400790000000400000000000000000000000180400000000002000000010100000000000000c0000400000008040000002200000000000000000041000001000000001000401000000100000000000000000020001004600000008000008000000000000000200000004000000000000080020100000020000800400000000000080000600000000000000000000800002000000000000000000000000020000000000000000002000c000000000000000000004000000000800000844040000010200000002000010040000808000000000801000000000000000000000000048000000001000800400000001000041004001000010200000400400000840000004000000000000000000000000000000800000028000000000000000000000008000800020000000000000404010000000000000400800000400000800008000000000000002000000400000000040010000002010001000402000008000000440041000002000008004000400000000801000b0000000000000201008000000040000000000000000008000000000001080000000400000000000008002000000002002000040000000000041000000000000001400400000080400000000000000000400000000002200000900010180810200100000212000800020004c00100400000108000000001000040008000000800000060020000000004000200008000000000900100000000100001000000040800000000000000100000000000100000000000000000000000000000000120002089000000000000000400000000400000000000000000000410000800000000000000000200000800000000000000000001000000000000000080000000000000000000080000000100000200000000042000000000002000000000000000000000000000000011000000000000000000021000000000000000000000000010001000000000100000000000800000000000000408000000240200000009004000000000004010000000000000000000008000000000800800000000100800000000100000000000000000020000200000000000500208000000401880000000001200000000000200800000000004010004000000100000004000000000000440000001000040000000000000020000084000020000000040000000000000800200004020020040000000000000000000000001004000004000000000400c000000000000004000000004000000000100000000c00000801000000000400000000020000000000000800000100000000080000400000000000000000100000000004000100400000090000000000000a10000000000040000020000020040000008000000008000020800002020000000020004000020000010000000000000008000000000080000000000000000000000040000080080000000000000000800020000001002000000800000000000010800000000000400000000000000000000000000000002000010000000000004020040200000040000084080000000000800001000000000040000000000000000000241000280000001000100000001000400000080000000000000000000000000000000800000000000000000000000008008000000000000002000000000000000000000001000080000001000000000020100001000000000004002000000002000208000000000010460000000000008000000400000000801020000094200040000000000010000000100000050000200000008012000800000000000100000002000000000004000000000000000000001000000800000004400000000000800000000000400000000020000000080000000200000200000000000000800000000000100000000000400000200000002001000000000004000600000010300002801000000000000000000000000000000000000000000000020200010110000000080400000000000001000000002000000000000001500000000000000400000212100080800000000000120000001000000000000001000000000000000000080000000800080000000010000020101000100000000000000000000000000000000000000400020000000000000040040080200400000401000000000000000000000010000000000000450000000400008000000000020000000000000001000000000000000100000000009000200100000000000400000400008000000000000020000000800008000000080000004000000000000000000800020000000030000000000108011000000040000000000000000000000000000200800000008000000000000000000100000000000000000000000000000100000000000000000000000000001000000000000084000000110000004000000000000000000200004000004000000000410302010000210002000020080000000000100001000000000410002000000081000000000000000000008000040000000100000000000001000000000040004000000000100800004022000000800400000400020000000080000000010000040000000000110000008000004040000000001009802000080000001240800000408080000000000002200000200010048000040009001020000000000800000000000000000000000000000000080000000000000100000000020000000000000002000000000800040000000000080000480004001000000200d00020000040000000802400000000040000100800000000200804000200000000002002808000000000110000000002000000000000012000001400000428000000200001020000000000000000020010040200000000000000001240800000000000000000000000008000000000100400010000000402000000000080000002000000410004000000400200010000000000002000000000800000000400200000000000210200000000000000000100000000200000010000000000008000000000000004040000000000200004000000000008000004000000030000004000204000400000c4002000082100200010800000400000800000080000000020000020040000000000000100080000000220000000a00870001000000000180000000000000000000000004000002020000000000008004008000000000001040000002000000000000024020001002800000000000000200000000000100000000008010020000002000800400400000002001100000000400200400000000080080000000400010004000804000000000000000000400000020000004000000000000020004000004000000000000000000000008804000000000200400400000000000000200010000000000001800000400000000020001000000000080200000400400001000000000400000000000001000040000000202000000000000800000000000200000800000000000000000000800000000000000000000000000000000000040000000000001000000001000000080040000000000000000c00300880000000000008001000002002000000000002000000042011000000008000000020000000000000000010000100000000081000008000000000000020040040000004000000000000020024000040000000000010000000000000800000000020000000000000000400000000000040002002000000000000000000400000000000000000000008801000000000000000000002000100000000000000400000000010004004004000004010000400100002000008000000000000000000000010000000000000000004000000000000000000001000001000100040080000000000001200000000000000800000000020004008100000000c020010400820220000000000080000040000020000000000000004200000080a02000000010200800000800020100000800004080000000000010000000000000480000000000080100000000040000000000000000000000000000000000000080040000080008000000000a800000000000400000400000000000000000000000000000100000800000000000008200110000000000000080000000004000010020000001001000000000000300000000050080000000000000000000000000080000800200020008002001000000000410000000000040000000000002000000000004080000000000a0000000000000000000080000001000000000488100009020000800000004000200000000000000000000001000000080000000000008100080000100400000000400000300081000020000000800000000008000000001000080040000000008100000000041200c000040000000900000000000000601800000000001000000000000240804000000001004000000000000004000000040000000000000100088000000000000100000000022000001000000000000000002000900000000000000000200000040008000008000000000001000000000000008008000000000000000000000000000000200000010000000000000001c000800000000000000000000030000035000000001401004880040021000820000000000000000000000002014004000000000040000a00000008000000000000000000000000000000000000000000000020008000000000000000000000010000002208000200082802020000000200000000000000000000000800000000010000000000100000000104000000000002000001000000090000200008000040000000220000000000004000004002000000a080000001080400000000000000080000000000010000000000000004000081000042000000000000100000000000020000000400100000010000040000000000000100410000004020040000000040000200000000000000000000800201000000001002000008004004808012000000001000000080000000005000000840000000400000020900008040000110000000a0004000004000000000004000480000000000400000000010000820000004000000000800000400000280000002010000800000008000500010040020001820000014000200000000000000000000000000000000000400001200000000000400201000000000001000000010800000000000080000000000000000020100080000000200800000400000022000000000000400020000000000000000102200000100000400000000000280000000001000000000004010000202000000000000220000200001040000000048000100000001000002002800001000008000000000000000000000104400000800000000800002000400400008010000000000001040200000000000400000900900000000000000000000002000000000003400000000000000000000000000000000020000000008000010000020000001000000000000000001000000040020000080000200000000000004200001102400000018200000004010000000000010000100040000000000000000001080001800000000008020000000000020000020000004000001880000080000410004040000001000000080008200000000000020010020000000000000002401000000000008008000000045000000000008000000004010020000000000004000000000000001002000500200000008040001000041000000000000000002200000000000002000008400c0080000000000000002000002002000014000000001000040010000000008000000000000040000000000008800010000000000000208000000002002020000008000104000000000000000080000420000000000000000000000000010000000080000010000000010000050000800000000400000000000000000002001004008000002000000020020000000004000010000040020000000080000000000001000000000000004000000000080800000000000000000000000000000001000000000200000800020000000000000100000000400000000000000000010000000020001800008000000000800000000000004004000000200000000001000800008000000000000000000080000000000410000000000100000000400040000800042000000800000084000401020000000000000000000100400000000000000000c0002004000000000400010020000002002000200000048000000000060000004000012100010000000020080000000020100000000000000200002000000000000040010080000000220001000100001040000180000000800008400000000000008200000000000000088080020010010201000c800020400000100000002000000100004000000000400000000000080000080040020400010000400400100000008000000200000000002040008080000000300000020003000808002000000100000000000000000008000000001000000008000200010000000000000800002000000400002000000804000002000000000000000004000000110000800000000140000004000000000000000084000000000000000600000402000000880000000000100210000c000800400000000000001010008000000004000000000000010402040000802000000000000009082001000000000000010020000000000000004000000010000000040000000000000000208020000000040000000000000000000000000000004000040000000000000440000000000000001030220000000000000000000020400040000000080000000002010000000000080000000000800010000001000000000000000000001000000000000004001000001000820000000004000000800002040000000000400000000200020000000000000100010000000000400100000014018010000008000000000000010200030000080000000000000000400000000000040000000400000000000005080002000000000000080000008000000000800000000001010000800000000000000010000000000004100000000000010000100008002000000000020000000000004000000000000000080002800080200080000000a0082000020004000000000000200140000000000000000000002008001000000100000000000000000000020000000000000080000000008030000000000000000000008000420000800008100000000000000002800000000000080080000010000020000002402000000004000000000000000000000000000000100000002000120000000000004000000000000000040800000000010040040000000000002828000000400000100100000000000040000000000400000000000000000004020030001000000032000004004000000000040000000040000000000010010000000000040840000000008008040002000100000000000000040000004000010000410000000020001000000000000200000000000000004000000000000880000400000081000000100100000c00000000100010000000000000000000000000000200100000001040221000004000000000000000000400000000000800000040002000000000000000000000000800000040008000010000800000000002000000000000000100000000000000000400000000000000400000000000811000400084080000000000000289010000080040000000000000000000008000000000008010000000000080000040008000002000101200000000028200000000020000100200000000000000044000000100000000000000000000000000000000000800004000000020080000000000000200100000000000000000008000000000000002010400000004080040040000000008000000000000080040000040000040000000008000800000004000020000000000100900048002000010000000000024004000000000052000000000082000000000000800200000000000000022020800000100002000400000001000001000000000000800000000000000000000081000000000000040000000200400800408000000000080000200000000020001000100000000000000010000000001000000000000100000000000000400020000000080000000000000000000000000000000000000000000000300800000000000000000000000000000020000000000200400200008000000000080200000000000000000001100000000800010000004000000908000000200000000040000020000000000000401000400000000000000002000000000000000480100100000000000040000000000000004000000000000000000000008000000000000000c002008020400000100082000000020000000000000000000000400000000008000000000800004000000000200000100080000000000202000000004000800000400000100000000000100000040000000040000800000000400000000000000000008000000800001009000000000000041000000004000000003000000000000000000000004000000608000050002000800002000000000000040000400000001000000000900000000000000400000000000080000080000000000000100c080200040000400000000000000000020000020000000000100000a00000000000003000000000000400001000000000020100000000000000000080000000010010020000000401802001000010000000200000041000010000048000000800000000100000000000200000000000106000081000000200000000008000020000000002002000000800010300000400804000000000002000800000000000000000082000020000900000040000000080000010000000000000000400080000000000c00080001008000020200200000000040000000000200000820010000801000040000111000000000000000000000000000000200000001000100200300000008000000002002000000000000000002100000080000001600100000a00080000c040000001000900200000000000000802000000800100000000000000000000010000000001000004000002400000000000280080000002000200000000000000080000400200000010c1000200000000200000002001000000000000004c010002a0400000002000000000000000000000000004000000020400040000100000200008400401000000000080000000004080000000000000000100000000000000010000000000800040808000040000100000004500000280020020000000000120001000000000000000004800002200800002000000000000000000000100800000000000002000500800440c108010000000000102008000020001020002000000000000a400020000000020004080042004000010000400400000000000200000000000000000002000001100000000000000000000000002002808040000000000080000400000000000000000000000004400008000000400000040080000000000000000000400000800000000200440000000218800200400200100090004000008000000c0001000000240100000000800020000000002000000000020400200000000000000010000200001000000000000020000040000000000100000000008000c1000008000009000000000005000000000000008000000001001000200020200002000000000040000000002000000000000000004080000008040100002000000000400010000000080000200000000000000000000010000000000000000000000040000000000040000000020001000000000020000000000040002c00200000000000000000001020000040100000020000000001000000000080000000000000000000001010000020400000000000000000000000000000000000000020000040000000008001800404000100000001008000000000000088204002040a000000000000800000400000000000000001020420010040000100081000100000000000020000000000004004000000202100028010000801000002004100002000004080000000000000040000001000400000408000000108000000000002020080008000000200000c400000010002000004000000008000004000001000440100300200080100000000000020000000800080000000840000004200000000000104844010000100100800001000000000000000010008400020000100400000200040000000009800800024000020180400000008010014000000300040001000000008000000040000000000000000000000000200000a0000000080000000000000a0080000000004040008400004000000000060000000000000000000000000000000000000000210000200000001800022000000100000008000000000000020000044000000000000100000000100000100800000000000000000000080000050000000000000400004000000000800000000000000000000800000002002a000000400000000000000000000000000000048100080000800000001100000000000004000000000802001800000c00000080020000000000000000000800000000000300000100010000000a1000200000000240000000000000000000000010000008000100040000820000008000006800000000400200100000008020000000000408000400040100004080200000020000000002800000010000401000a000440820000810088100000002180000000000401500000000000080000000000080000000000000011001000080000000000040000800000021041000000000000000000000400000000008000540000000200000080000000000002000000800000000000000000000080000008100001200000200c00040000000080000000000000040000040022000000000000000000000010001000001800c00000000000400400120018000000000000000000000001200001000000000006000202000204000002800004000000100000001040000000100000400000000000000002000000000000000030000000000000000000000200400020010008800000010008100000020084000040820000000408002000040000008000200000000000000000061000000281001000008004000000000010000000000000020000100000000000040800800005000102440100010020400000002000000000000080000000000400000001000021000000000009200000000080000040050000000000200001000000000000000100000200010004008040000008000000a400000200010001200040108000100000000000110040001000000140000c000000080020000000000000008008000004000000008000000200200020080040008004001001100020000000900044000000000008000401000000040000800480800c0000000800201a000000000410401000000000000008040020000000004000004000000000000210120000000002000800000019000000000008000004002800020800044000080300000100000000000041100000000000030000000010010000000008040001000001008000000800400000000023000000000008480000000000020000000000004000000060000000040000000000210080000000000280000000000000000000000000000000004010080040001010080000000000000000000000000000000003008000020000000000008010010000080020000000000104000000801000000000000004000000008000800002100208000000010000000024000008000000840000000800000000000000200000000000004100000100000000000088000000000004100000002000000000000000200000000401008200000000008000000000000000080000000000000000401000000000040000000000040000000800100202040000004010000092000000000000000804000000000040402200000000000002000000020000000000800000000000000000022000000000001080001002400010020004020000000000880004000000000000000080000000000000000000020000000000800000000000000000001802000200008020000020002000400020000400000000000205000080040000201010002001000002000000000000000000000000000004001001000000000000000000000000000800000000103000200410000000000000004000000000000010000800000600000000008100010000000800000004000000800000000280000000300000000001002c0000000040038060002000102000000000020000000000000000000000000000000000000000201020000000400041000080010800000220000800000c000020000000008000002000010000000000000009800400000000000000002000000600000011000000000040004010404800000800008082400004000000440201040000000000000000004000000000080001020000000000000000000000002008000100000000001000006040000040000000100000080000020020000000000000000d000014000000000000000000000000140000080100000000204401404000000000280030000000000012010020000010008000082102000000010000400000000804080000c00000400010000000000000000100000000000000000200200100080200400000000002800000000000102000020000040080000040200400000020d000821000100200000000000000000000300000002002000800000002800102000000909000001402001400100000001020000080000000400000000000000000000000020000004000000000000000000000800200000000400000806010010800100000000000000080000000000018002000800002000002200100400100008000001000001000000200029000400002040000000000a0000000008000000080000020000000008000c000000020000000000000280000100200010001000200000800221004000000200000010000000840006001000000000000000000c080010000000070000401000006000000000000000000000000000000440020000000210000002000002002000004010008000040000000000603000000000500000000000000c02000002000080000080000000000010000000001200008000000004c00000000000101004800000000200000000000000000000000020000000000004000008000000000000020000000000000004400000000002000000400000000000010000800000010000080401082000000000000008000010001001000820102100000000001000000000000000000000000000080000001200004001800001800001004080000100800800000000000200000000200000100000000014000000100000020000000000002001000000040000020081000000008000a00880001020040880200005008001040000000080004200000000000000000020200004001000a2000000000000002000000002000000080000000000000000000080010004000000a000411000008400180040400000080008800000048000000000002000000000000008000000400401000000000000000004000000200000010000000000186000000000000800100001000002000000002810000002000000000440100001000800100204000004020400000800000000000000000000000000002002000000000000000000200008004012000800200800000904000040000000000200000000100000018000000004000000000000000000200000000000000040000010100000000000000000000000400001000001000210000000000000000202800000000000000281000000040000000000000000000000000008000000000010000100c00000000020080000000000000001000040030008000000008000200000040020000000000004000000000803001090000002000000000000400000080800000800000080000000100400000000000000004040000000200000200002040000000000000000400000000008000000010000000440000000000000000000000000000000000002004000000400000010000040000002000000000004000000000008000200000000000000000064000000000c008000000000000001000040000000004000040000004000001000200010020000000002800000000010080200000000000000000004800000000000012008006000000400000000200000000000000000000004280000000000040000000000000000000000100000400020400000001004000000000000100c00001040000000000000000000000004800010088000020080000000240800000100000000100004802002001404080030000011044000000000240110a00000808020040000011000800000008024002100000000900400100010000000000000000008000000800000020000000000404080200080000000280008a000001700000480000000000000000000004000000000400400000000000010000070000000000000000000000c0000008000080000000000080000800000000000002001090800000400000000a0040002000000c0000000002000000000000050400800000000200040000000000001000400000000001000000000000000001200000000020000004000000080200000020010200800000000000100000000000000280000800000000202000060800000200000000000000000000000000800001000000000100400040000000000000200000000000000008000400000210000001084000000000200200000000200842200080000000002000a008020030000400000000000800000000000040000000000000008001004000000000304010000400000812000040000000001800000000000000000800000000004000000001000000040000000010a210201000000020014008000004000210800000000082110008840080000080020000200108004000140000040010000000000012000020000000040001080000008000010080000004000100200001000000040000000020000800000005040802000000018000400000000000000000010200100040010000000000000000408000000800000000000040010000000000080002080000000000000200000000080440000000020000001000000080000000000010000000000000000002000c0000000080000000010000001000000000020000000000000042004000000000080200000000044000040120000600040000400000880040000000000001000000002000000000000000100000000200000080000000800000000000100000000000080040000000000000000000000000020000040080200008060000000000000001300000000020200002000000000000000000000000000400220000000000000040002000000000000000000000000000000000000910400000000000440a40000020088000000000000000000200000800010000000000000000004000000000000000000020000200000020000000000080000000000400000000000000000000006200000010080000200000100000000010000800004000000000000000000080000004000000008000010900100020000040000040020000000000000000001400000000010000000000100000002400800000000000000010000000800000000000002040100080000400000000100000104000000800000000080000000200000000040000000000000100000000040120000800080000000008c0400000000004200000000000002000000000000000000020080000000010400000002020001000000009200000000406200010008054000000000004100000000000020210008800000002002000000000100008000000422001010400000008a00000000001000080420000000000000002080000000000000030000000000000000000002000000020000000020000000000000000000008100000000000021510000010000080000000000000000000000000000000000004000000000000000002000001000000000000000002000000020000000000000010080042000100000000004000000308000000000000000000000009000000000000000000000001000000000000004000000002400000000000000000000000200004000000000009000000000000000084000010000000000000000100400000020000400000002010880000002001c0000000000000008000002000008000200410000001840000000000002140004000800420000000000000002000000000200000008802008200020000000000000080020000a0001200000000000080000000400000000020001800000000024200000000200000000000000000088000000000000000821400000000100400000001104400000000000c0000000000004000000000000001000022000200000000000000000010000000200008000000000000000100011052000001000045000000004018808120000000000000800004c0000020000010000000000000000002000000000000000020040000c020020100000000008000400001000000080000000080000000000c0000001000010000000004000000000000800000000004000000000000010000000002402008000100000008000000000000000000000000000008020000000000000000000000000000040000010004000000001000004000003000000000800080000c000004000000000000000010000008000808000000000000000000000000004000000000000000040000800000000000000000000000041000000002002001000000008000000000100000000000000001000000800000008000000000002001000000400000800000000000000400000000000000000001000000002000000000000000000000000000000000000040200180800001000000010000000000000000004000000000000000000112040000000000400880000000090000001000000000000002480000000000000000000000000000400000011000000000000000000206000003000000800001000000500000000000400002002000008004020000000000000080000000002000000000024000000000000000000000088002000000000000008040000000100000000000000000000000000000000000802040000090000000000000c000200100000000000010001080000000020000000002000002000001000000000000000000000400880100100000042000000000000c0000040000000000000000002000000000004000000000800041800080000000000000000000000001008240000600004008020000000800000000001000000000001000000080000008000000004000000000000010211001000002101400000020040401000000000100000000200020000020020004001000000700000000001001000000000000000000002000000000000000000000000000000020000000000000000000040000003000008000000000000002000000000000000000000100000400000400000800000000000000038000400000000000002000000004200100800008000800000000000102000000000000080000004004000001080080000000080200000000000060091000000000000000000400000000000400010000200004000000000008000000000000020000000000004000400000000000002000000208000008080020000001000000000000800000000000000000010021000000000102101080008200000000040008000000001000041400000800000000000002000000000000400002004000800010000030000040000002002000000000000080000800000000002002000800800000400000000000000000008000001000000400000000001000200000000200000000000000800000080004200400200000000000000000800000000000000000000000000000000000091080000200008000040000000000000000000002000000080200800000000100020000000010080000000000100000000000000600100000000000000400000000800884020000000000000000040000006001000000000010000000000000100010000000000001040000000000008000001020000040000000000000000100000000000000000000000004000000080000000000000400004000000000004000008000000020003000004100002008000000010001000e0004000000041000000000280000000000000004000000009000800040020000000000100000000000024000000000800800000000000008000000004014081000000001000000000000000000000008002008800800000000000000020000180008000000000041000000040000000010440000000000001001000000080200000000000800000000800002000000000c00400080000900080020000002000008000000400000000000001040002000020000400000420000000000000000000000000000000010001000000000000000000000000000000020000000042200100000000000010000004040000000008000000000000400000000000000000000000042800010000004000020010000004000000200400000000000110000000000000008000000000000000000000000400000000002008080010000000022a000208008000400080000000300008010000000000000000000000a010a000000004000c00000004000000000800000000040002000000000480400108000002200000000000040000000000100000800040000000004000080000001004000200000400000050100000008000000001000000000200000000000000000000000020010000000000000000001000001000100040000000000400200000000082000000000010100000000000000000202001050000000000000040000000080080400000000000000000000000000020000000200000180000000000010000000080000020004000000000000000000000000000000000004101000000401001020400000000000000008018000004000000000000080000004000100000000000000000000000000000020000000100000040000002000000100000028000020000001000000042000500000000080004080020010000000000000000004000400000000000000010000000000000408852020000008002000008000200000000000000800000000000100400000010000000000008000802000000100000000000020000000000080000002000000100000042020000020000000000000000000000014200000000008000080000000010000200000000440040000000008000010000000004000000000000000110000080040040020000000000000000800000000010004400001000000030001000000c00000104010000000400000000000001000000c000002000800000000000000400001000000000000000000000020000000000000c00000000010011400000000080200024000000000000000800000200000000010000000040820004002000010000000000000180000000000800002010001020400000002000000000000008080010000001000401800080000008000000000400001000000000000002080010100000200000000020000800000000002100800000001000000040000082002001000200200000400000044042000032000002000000000000000110000000818000040200000004020000800000000040000002200000000800400000004000200000012000000080000208000000441001000004080804000100000006800001000000000000010040000000000000000000400000800000201000042040080200000000000000000000008100000000000400000100006011100000400000200000080020000000000000000002000000400000000080000000000008004000410000000000401040080000000018000002010000000000000000000090000000004200000100001000818000000006100060000000000004000040000000200010340000000000020000000002020000000000040080000000000010400080000000002010004000000400040010080008000002000001800000008000000000004100080000000000048004000020001800000000080004010004000000000000000080000404010000040040000000000000c000008000000000000080000080000820000000001000080000000004018000000000010000000000102000800000000000000040002000010000000000200000010000200000040000000040200010410020000000080000000000000000000000000000000002002000000000000000000080000010000000000000000004040080004001020020000000014000000000000800080020000010000001000000000000040000000000000000010800000000200000008a20000080000020000000000004000000000009000000000000020800000000004000000000800000000000000000000000000000009040805000900000002000000000000008000008000000000040000080000000000000000000000000008000000000000008000000000040000004000000002000021000900000a04040200000004000000400000110000000100002000002000000000000010000000000000000000000000000000000000000000000000040000000000000600000020000000000080000000000008000000000020000000000001000020000000000000000001001000000000040000000000010000400040000000000000000000000c000000000028060000000000004000000001000000000000000400000000000080000004000000402000200020000004000004000400402000000800000000000000000004000900020000000800400000400000081000000000000000000000002006000200000008000000000001000108000000010000000000000000000000000801000000001001001000000000000008180004000000000100010000000000000000000800000000020282004800002808400010080000000002100200000000800040000840000000000002000000002001c00000000200000000020800800000000000010000021000000000000200000800000000800000002000000001804000000000000000000000000001000400000000000000000002010002000100000000008000a000000010800000000000080004008000100a00000004001000100001410000800000004000000000100c01000000000000000000000000400000000000000000020000000000400000120000000000c800000000004000000000000008000000800000000022002000000000400000050400001000000000000200400004002420000000800000010004000100000000010000181000800000002000201000200008000802000001044100000000000000000002000000000000801000400000002000400000000410800000008000000000900000020008008400000000020080000400000000000100000020004001000000000020208000102000140040000000010100000000000802000800001000048002200400001020410000000000000000000000000002000000800000000800002000000000000400000000020008000100000080004180000000002010008000000000000000000000010000000810000000080008000000000280040800100040000000004001080000400000000020001000000000000200000200000000000001000000080000004400410000002000200000000000000000000000000000000800000000000000002000000000000000000000000001000000000000400000000000011000000200000200000000000000000000000000000004000000000004000000000040000010000080000000000002080000000400000000040000000400000000000800000200000000000000020200000000000600800000000001000000000000000800004040200000000000000000000004000000400800000000000000000004020400002001000881000000000010020000000010040000000000000010000001000000000000000000020000001000000080000000000000200000000008000000000001000200000000000000040000160402000141000000000120400000000000188200008000000400400020000080000804020000a0000200100800000040800000804080029001000000100080200400000010000840020001000000000000000000000000000002000000000240000001000000002000000010000000000000000200000000010000200000040000000000011802800000200000000000010000080040000000000000000000000000040000000000800000000000000200001208000000000000200000080020000000800000080010000040010000010000000000802400000000000000020050000000010000000000000000000000001000000000004000000000000000080000000600000000000000200008000000040002020000000100008000000000001000004000000000000100000020000000000000080001800000002000002008004000000404000008000000000000020000000000000404200000040000082000002000002200010008000020000001000000a00000810400000800000002002100000c00050000400000100000000000000008000002000000820001000000104000004000000008000801200001004002100010040000000800000400000000000001000000000000080020004000000000080000000008000010000000000000000000000020a0000201000108000100800000000100100000000100008000020040001000000800100000080002020000000200400000000040000040800000000000000080000000000010000000000800040000008000000010000200000002000000000000000800000000040000000000001000000800180000080000000400080000028080000080000200000000060000008000000080000000800010000014000000000008110000024014002d0000000006008000000008800000800000002000002004010000000400000080000000000000000000000000002000000000000020000040000100008000008000000000005000000000002200004000002020002000000000000010040200100000000400020410048000001000010000000000000040400000100008004000200400000000000880001000000110000040000004004000000002000000000000008000000000c01004580000002000008000002408000000802000000000100000010400000400001000004080000000000200000000000020001000000008000000288200020000140000004000000100800000000000800000008010000000000000000100080008000000200000100000000802180000400100000008000000100000000004000002000880000101400000200000080000040000000a00000020000000100000080000000000010000008000000040000000040040000000000014000000000800008000000300100000020000020000041000800200000002002000000000004000000000000000000000000040000400000020000001000800000000208000000000000000000000022000002001000080000400400010000000001000000000400200000010000000000000000000004000000000000000000000000000000000020000001000000000000000000804200000200000008000000002000000002000c400000000000020000000040004000001004000000000001000000000020044000000004000800000010000040002000002000000008001000000003000408000800c00000000000001000000010000200200080100000004000010080080000000100000000000000000201000000000400800200000000000000000000000000000020000000000000800000000000010200002000010000000000000000002000800010000000000000000020000000000400000000000000008002008000000000000020080000000000020000000000000000000000000000000000000008040000100000000200000000000000000000008000010000000000000000000000000000000018020000000008000000000100400000000004000000000000000000000000000000000000000004000000010000004400010000000000300000002000000000000000000000000000400040000000000020000000000000000000000000000000000000000000000000000088800000000000000008004010008008000001000000000000000000012020000000000000000000000000020000080000000000000000800000000104000200000000000000000000040000000000808000000060800000200000000000800010200000000000000400800040100000004000400010000000080000000000000100000008080000000000000c080000000000400000000000082000002100102040800000002000100080000010020000000108000020000000240000000000008002000000010000000000000000000000010000000040001042000000000048000800100000204000000000204000000000000004808000800100806000000800000400000000000000000008000000000000000400000000080000408400000000005000000000000220000000000000000000000000001000000000000000000100100000000000000000000000000000000000000000000000040000080040000000000000100000000000020000000000002000000000000000000000020000000400000000000000008000400200000000000040010000000034000001800000140000000008208000000000000100000002000000000000080000000000008000400000000000000020020000000000000000000000000280100000000000000000200000000000000000080000000000000000010000080400000000000200004000000081000200000000000000000000000080600000000010000100001000000000000400000000000000000000000000000280000000000000200080000008000000000800000010001420000100000082000000000000040022000300000100800080000060000200400000000000001004000020000000080001000000040a000000000003400000000000608000000402001000000000000002000000000000000000010000800000000000000008200000000000000000000800000000040010000000100000100100008000000000001000000000100000800020000000000000000000000000000000000000000000020000040000000004000000200000000001000002000000004000000040000000004000400000000000000000000000000102000002000002080080088008000000001000002000000000000000100800020000000004004400000000080000102100000000000000000000001a000000000000200000000000000000000004000000000010010000900000000000010000000000001000002000000000040401100000800000000000000010088000004000000000080280080000000000000000004001100000000000001008000000000000041000000800000100000018000022000002000000004000400200000000000008000208000005010000000000400000120080040000008000000211000000002000000000000000020000080000000000000040000000000000000001000000000c00004010000000000800044000001000008000000000000004000020010000000101000001000000000000000000800000000000130000000100001000000000000800000000000000400001000000000001004000000080400000000001000000102000000800000000020000002200008000400000000000000001000004000000004200001000000000000200000000000000200000000000000000000082400100000010008000000000001000000100000000000000400000000000080008000000001004000000000000080000000000000000200000000000000040000000004000000000090020000000800004000400400000000000000000000010000000200100100000008000000000000000000000000000000020000000000000000080000000000000200080000000040000000000800001000002000000000000000010000004000000000004000000040000800000000000800000004000008040200208000020040020000086000000000000800000000000000000800000400000000000000000000400002000000000000000000000000000000000000020004000100000000000000000000000000000000000000000002000004000000000000000002000910400040000000000000000004000000000000080000200000000000000000000000000000100000000000001001000002000000000001008000000020000000000021010000000000000040000000000000000000000000000000200020000000080000004010000000000000000000402000000000000010010001004002000000000000040000000000000000001010001000008000000280000000000040001000000000000000000000000000000010000000020000000000000100000000200000040020020000000000008000040000000220000000000004002004024001000000200000000000600800000010001000800000002000002002000000000008009000000205005000000000000400800000000000000000000000000080010000000010000200000000040000000000000020000000c00000000000000800000400008000800004102000220000080000000000100000000020000000000004000000000000210000000040002004080000100001000040024000000080000000020000000008000000000000401000000000000004080000040200000000000200000000000400010000100000001001008000000800000000000000000000000000000000200002000100040004008000100000010000000000002800102000000020000001000000000000200000000000000000000200001000000008010000040000000040200000000408000001000000002000000000000001100000008800000001000000000002000000000000004000002000000000080000000000000000000000000000000000040002000000000000000010000000000002000000000000400000002000000040000000002000004000400001000000000000000000000000000000000021000080000000000200000000001000800000001000100000000040084000020000008008000092100000000000220010000020000000000000000000000000000000080000000000000000000049000000000000000010000000000000004020000000000002000000000000000000001000000040000000000000000800000004024000080000000000000800000000000000000000000000000000000000000000010004000000002000080000000000000002000000000200100000004000000080000000000000000000200000002000000000000018000010400000000004000200000000000002000000000000820000000000008000000000000021004200000004000000000000000000000001000000002000020000000000000000000004000000000000100000080008000000000000000000000000000000000000080000010001000000200000000080000000000000006000000000000002000000000800000000000002000000001000400000800000400000100000000000002000000000002000080000000000000000030210000000800180800000000000100000020020000000000000004010400040000000050000000000008000000000000000000000001000000000000000000000001000002000000000080002000000000000400400000000000000008040000000000000010000000000000000000000004000000000000000004000800000100000000000000000000004000000000000000000000002000000000011000002080000000000000020000000000000000000800000000000000000002200000000000000000000000000000000008200000000000000000000000010000000000100080004000000000000026004000000000000000000000000000002000001000000400008004000000000000000000000080001000000010200200000080000000000000000000000000000000000000018000000000000000002000400000000800000000000000005010000000000000000000000000000000000000000000000a0000000080004000000000200000000000040000008000000000000048000020000000104000400000020000084002000400200000001000400010000100080000001000000000000100000000000000000000000000000000800040000004000401100000000000020050000000800000000000000000000000008000000001004000000000000000000000000000200088001080000200000000000000020000000000000000000001000100000040800010000040002080080000100400000000000000000000000000020000000000040080004000000110000000001000000100000000000000000008000000000002018000000000000020000060000000004000000000004000000000000000002000000000030020002000000241000000000218000000000080010010000000000000000010040000000000000001000000000002000000000000000000800000000000008000000000000000000000000000220000000000000000001000000000000010000000000000000000000000000000080000000000000002000000000200000800000000000000010000008000000010000000001000000000000004001000000000800008000200000000020000000000004000000000000000100000000000000000000005000000000204000000000000002080000000000002800000002000002080000000000008040020100021000100004000000000000400000080018001000000000000200080000000100400000000000000000400000800000814040000000100000000000000400000000080000000000000000000800020000000000000082000100080010000040000000000000100000410000020210000000100000000010000000000c000000000080000000400000000020000000010000000000000003000000040004000000000200020002001000a90000000000100000000000000004000000000000000000000000000000000000000001080000080000000000000800002000080000000001000000000101040000000000004401020000000000000000000000200000100000000100000000200000000000000400000000080088000000000000100000000000000400004000100800000000000004000000000000000000008004000000020000400000000000000000000000000000041000080800004000000010000210000000040100000000088004000080840000000000002400600000000400000000000040000010040000000000000000000000000000000000000000000000000000000200001000000000000001800800004000000000000400000800040000000080000000400000004200040000000040000040080000000000000000080000000000000200000000000010000000000000000000000020000042000000100000108000000040020000800000000010000000000000000100180100000010600000000040000003000000000000000000006000000000000000000000800000000000000000000010000044000000000000000402000800000000002003000002000000000000000002000040000000000000000000000000000000800000008000000000000000000001000000400000000000000000001008000100000000000000204000100000000000000004001001100000900000000000002000000100000400000000c0000000000009080002000000000300000000000040001000100000440000000800000140000000000020000000010000000000000000000000000008000000010000004000000000000000000000100000000000000000000000000200200000000000000000800000000000000000000000008048000000000000000004000080000800000022080002000000000000020000040420000280000000000010000000120001200000800000000000000000000000000000000002000200000010000000000000000000000400000008000400000000000000000000000000002000000000000000000000008000000000000000000000002000000000000000000000000200000000000000000000000000020011000000000000001000400000180000080000800000000000002000000000000000000000000000000000000000000000000000000000040000210000001000000008000000000000000000000000200000080001000000080001000080000000000000000000000000004000000100000000000000000000000000000000080000000000000000020201000000000000000000000000800000000000080000000000001002000000040000000000000000000000000000000000000000000004000000008000000000000000000000028000020000000000400000000400800000000000080040000000000000000800001800000008000001000000020000040000000000000800200800000000000000000008000000040000000000000000000020000000080000000001008c000808000800000004000000000040100000004000202000000000000000000040000000010000000000000400000000000001010000800000004800000000080c000000000000000003000100000000010010000000000000000000000010000000000000001000008002200000000000000000000040002000000021000000000000000000001012000000000004000200400000a00020000000000000000002000000000000000008000000000000000000100000800000000000001000000010000004000018000400800000100000000040010004000000000080010000000020000000000000000400000000000000000100000000000001000800000004000000002000000000000040080040000000010000000000000000004000000400000000000000000000200000000000000000004000000000408000001001000000820000000001000400000020000000000408000000000000400010000000000000000000000000000000400010800000002000000000000000000000000000000100000000800000000002000000000000000000000000000100012000000100000000000000000000000000020001084000000000000000000020080100000000020000000002440000000000008000008044000000000000000000000000000000000000240000400000000000202000000000000008000000000041000000000000000000000a00000000020000000000000000800000010400008000001380000000200000000000000002000000010000400000000020002000000000000000100000000000000000804000000080000000000001008000008000000000000002009000000010100000042000302000000100000008000000000010000000020000000400000000000000000000040002002000000000000000000000800000200408000000000800001000000100000100800000200000080000000000400000000010000000000000000000040000000200800000000000108002000000000280000000a000000000200200000000000800180400000110020000000000040000000000008800000000000004000000000000010000000200000000000a000100000040080000100000000004000400000000100000100000000000000000040800100001000000400100100001050000000800040000000080000004080020000200020008000000000000200000000000000000000000000040000000040000100000000000102000000040000000000600000000220000200000200088200000000010000104000000000000400004004002000100000000400000000020000000000008000000000000000000000000290000000000000000010000200000000040040000000018000000000040000001000000190080000040020008000000000000000000004000004120000000000008000801000000000000000000400000003000003002000000000000000000002800000040040002000000000000400000000000000000100006008000000000000000000040100000018000000000000000000000000800000000000000020004000000000800000000800000004000000000000000000020100000000000000000200000000800004000200000000001000000020000000000000000000000800000400000000000041000009004100200000000010000000040000000200000000004000000200000000000000000000000000100080008000000000000000000000000200000000000000040000000000000000000000000000000000008000004001080000002000020000000080008000000000000000000000040000008000000000010040001000000884000000000000050000000000000000002000020000000080800000000000002000000000000400000000000001000002480000004020400000000800000000000004400011000000000001000400000200008000080000000000000000000000001800000000400000000000110000000000100000000020004000000008080000000000000000000008000010c08000020002000000044000000200020040000000000000000100040000400000000080000001000000000000001000040002000000800040000200000000000000820000800000180000200000100008000020000000000000008000000000000000000000000004000000024200000000000010100000000006108008000000000000000000000000000200004000000000000000000000000040080000000000000000080000000000000000000000008000000008000000002000000000008a000000000000000010000000210000000900000000001000000000008000008000000000000000001008000040010000020000000000004000000002000000000200800000004000000000000000100000800000020000000000000000100002000400000400000000800080004000000000000002000000000000000000000000000000000000000002010000000004008000000000001000000800000000000080000000000008000000000000000800004000000010000000008001000000080000800200000100000010000000000000000000000004000000001000010c000080040820084000000002020020009000400000200020000000000004001000800000000008000000020800000000000000010000000000002000000000000048000000000000001000000c0000000001000000000000000000404000000000000000001000000000000000000000040000000040000004000008001000000000020200000001000000000000200002800000000c000000000000004000000000000000000000000000000004800000000200010000000000012008400000000020000a0002000004000000000000000000004001000002000000400000000000000000480000000000104001000008020000080000000000000000000000000000000000600000000080000000000040020010100000100000000000030000008000000000000000000c000000000010002000000000200000000120000001000000000000000000000000000000000000020000000008000000800000100000000000008000001000000000000000000204000000200000000020000000004042000000000000000000000020100000000104000000100000020100002000044000000000000001000000000000000000000040040000008200008000000000200040000000004012000000000000000000000004000000000000010100000004282300c000000400000800002000000000000000000000000000000004000080000000001000006000000000004400000000000000040000010000040000040000400100300000000020000000008006000000000000800000000000100000000410000002000020c00004000020001000010000008000002000000002800004000100000600080000000001801000100000300000000000100000000010000000000000220020000000c000000000000030000000000004000000000000000800000000000000000044000000000002000000200002000040000000000000000000000800000000000000000210000220000000800100000000000000100001100000000202000000020000000080040000100000000000000000000020000000008100000000000004000000000000000000000000000200000000000000000080000000001000001000000000000000000000200000000000000000000000000000000000090000000800000000000a00800000000000000000000000000000000000000000000040000040000000000000000000020000000000000000004000000040020000100080000080000000000010000000000000000000000000400020000000000000000000800001000000000000000000800000000000080000000000000000000000000000000000000000400000008000000010000000808020000000000820000000000202000800000800000000001001002002000080000000000080000000000000000000000010a000000000000004000000000000000000100040000000000000000001000000000000844200000000800800000442000000000000000082000080000004001001000000000000000000100008001000020000000080040000200010000000000000000200000000000000000000000000000000b101000240000000004000000000001a000000000020000000000000004000000000000000000000000000000400010000000000000000020000000000040000000000000000202000c000000000000000000020000000000000000000000000000000010000000200000840000080000008000000000000000000000000000001000000040000000000000000001001080000000000000000000048000000000008000004000001000080000000000002000008400800000000001040000000000000001000800000000000000000000000000000000008020000020001000000201000000400040000000000001900000008000000000000000000000000200000000000000000200001100000000000001009000000000008000000000000400000000000000a000040002000020000000000004000000400000030000044000000010000000001000000000000004000000004000800000000008400000000000000000000000100000000000000002000000004060408000011080009000000000000000080000002000000800000000000000000000000000000000000001000000000100000000440000000000001000008000000200090000080000100100010000000000000000000000020480000000000102000000000000000000001a000000000001000002000800000080000000040000000000000000000004004000000000000200000000000000000000000000800000000000000080000040000000000000000000000020000000000000480000000400000000020020000000000080000200081010080000000000000000000000000004001000400000400800000000000000000001400000020000000080100004000000020000000000000000080000001000000000000000008000000100000000004000110000088000020000000000000000000000000001001800000000000000000000000000000080000100000000000000000004000000020002000000000000000000000000000400000000000200000000000000000000000000000200010000400008080044000000000000000001000100000000200010000000000000000000001002040800000000000200200000000000000000001000010000000000000000000000000000000020000000000200000000000000000000000000000000000000000000000000000500000000000000000080000000000000000020400800000000000000004000000000000080000008000000000040800000000000000000000000000000000200000000000040004000020001000400000000000000000000000000000000000000001000000000000000000000000000080000000110000040000200000080001000000000000020000000800000400100000000000000180000000000000400002200000080000000002000000000088008000000000000000000000000000000000000000000000000800000000010000000000000000001000200000000000000000000000000420000000000000000204000000200000000000104080000000003000400c0000000000000210000000008000040001000040008020000000000210000000000000000100080004001000000000000000008000010000000000000000000004000000000000000001000000000000000000000002100000000000080000000000000000008004002000000000000000000000000000100001000000000000200000000004000000000000000000000000000000000002800000000000010000000004002200000010000000000000000100000002000000200100000000000110000020000080000000000000000000000000000040000000000000002001000000000000020000200000020000000000000000000000000000000000000000000000000000000000000000000201040080020000004000008000000000000000080000000040000000400000000000080000000000008040000400800000000000020802000000000080000000000011000000000100004000000000000020000000000000000108000000000000000000000000000000800000000000000000000000020000080000200000048000000000002000000002000000000200000200000204000000000000000000000400044000000008800000000001000000200000001000080002000008400000000000800000004020000000002000000000000000200000000000000000000042000108000000000400000000000000000024000000000000000001000040000000000801000080000000040100040000004000000000009c0020000800000220000002000042000000000000000000000000000200080004000000002000400000000002010000000000000084010004000000000440040080000000000000000001000000000000000008000200020000020000000000004000000000000000000200804000000000000000000200200210200000000010040000000000000000011000000000008000000000000000000000002000200000000401000008000000040000000000040000000000000100001400000000000000000000000000004000000061000000000880000002000000000100242010020000800006000000000000200000000000800000800000000000000000000000102080000000000008000800000001040000000000840000000000080000000000000000000400080000004000000400000001000000100000000000000040000000004800001010000802000100042000000000000000003001004000000000400900000000001008000000001200040a0120000018100020002000000000000200000000000000004000000012200000000000142000000000008000000020000000004000000000001000002402400004000008000000800000000000000000000000000010000000200300000000008840000000000300000400400000000020002000000000010000004000000000000000081000000000800000000800200002001000000000001000000060020140000804000000100400000000020040000000008000000000000800004000000000000080000000000000000000000000000000800000000000000000000040000000000000900000000000000000000012000000800000000000000000008000010000000000001020000001000000000001020000000000102000100000001200000400000100000000042000000000000000000001000020000000104000010000000c00080000000280200000000000000001008c000000020000000000040000000000000000002000000000000000004000000000000000000000001000000400000800000000000000000002000000002400008000000001001008200000000110000800000400400100000000002000000000020040000002010020000000004088000000000000000000000000000400000000091000000100000004010000000002800000000000000040800000000000000000004000020000000200000001000040020000000000040000000000000200800000002004000000000800000000004008000001000000000000000000000000000100000000000000000000401000000400000000002000000000000000080000000000100300100000000042000080004000000000000002000100000000000100000000000002000000400000000009000000102010000000002008000000201000000000000000400000000000000004100000000080000000000080000000002040000000040200000200000000000800000000240080000000000000000040000006000000c0000040002000000000001000001000200000000002000010401000088000000000001000000000000000011000800000000000000000000000000008000000000000000000004820000000001200000080000021000002001100010000000000400000000000000000000000000002000d000001000001024000404000004000000000001000000000000000400000000000008000000000020000000000000000000008800000400000002000000000000000000000000000000028000000000800000000000000000800000a04001000000000000000000000002000100010000000100001004040000000000000010000000000000200000204000020000000000000000000000000000000200000000000000000000000000048000000000000000000000001000100000000000000000001c0000000000080000000000010000000042000000800000300040000080200010000002202000000008040000100000000000000000000000801000000000000000000000014000000080000010010000200022000000040000000000000000000000000000000000800208000100004020010004000040000000800000000000000000000000000000080000000000800800000000000000000100000000000000008024000000080000004400000080000000040000000000004000000002000008000100000000000000000000000000000800080000101401000000080000000008008000000000000080000000020000000008020800000000000002000000000000421000000000002010010000040400040000000080008000000000000000000000000200000000008020000000000100000000000000000000100000008000008000080001004000010000020000004006000000004000000000000000000000000100000000000800000000000000000200000000000004000028000000000000000041004200000080000108000020000000000000010000000000000244000000000008001000000000000000000000000020000000804000004300400000000000000000000014000204400200000000000400000000000001000000000008200000200000804000004000000000000000020000000000000000000000000041001004008000000000c00001100000020000000080000008000000101000000000100000000000000000000000000000002100004000880000800010000080002002000000200400000000040000004000000000000000400000000002000200000010000000801000000000200000000000004000000000000000000800004000000000000000000000000002000000004000000120000000000000000000000040002000800000000008000100004000000000000000000000000400140000000200000000000200000000100000001000000000000000000080000008000000200100040000042000008000000000000002000000000000000008001000000414000000000020000040800000000000180001000400000002000000002002000000000080000000000000200220000001000000000404010000000000000080084200000000000000000000000000002000a00000000000080840000000000100001002000900000004000001000000800000004000000000000c000000000000002002000000000000000200000002000400800000200100000800000000088040000000000000800000000000080444020000000001000000000000200000100000000000000000000000000040000000000012010020000000800080000004000040200000020000040010000008000c0801000004200000000001000000000000003000000000010201000010000010000000000080040000004000000000000000002000000100000000010000000000000008000000000040000080100020000000000001000800000000000000000000000000020002000004010000c0000000014000000000000800000000400040001000000000004104000000200200801000000000000000000200020000040400800080000400100010000040000000000000000000000000000000000000008002010000000002000000002004000000000000200008000000000000000000000000000000044000000000000000000200088000000000000400002100000000802000000000000000000002010001020000800000200000804000010000000000000000002000000000000800000200020808020000002800000000010000000401000080000000004202000000400800c0000000100000002001820000000000000000100000000000000000000000000000000000000000000000420000001000000000100020000000000000000000020000000000000600000010000200000000000000000000000000200800000080000000100000000000000400000000100080000600000000000040040000002000008100000000000820000204000000000000000000000000400001000000800001000000000000000000000400000000000000000000000000000008000000080020000002000000800000000000000000020000001120000008020002000800000000000000000000000002000202000005000000001000000000000000000000000000008000400200100080000810000400000002000080000000400c0000000000020000000000004080000000000010000000020002004000010001800000208000000000010000000200020000001000000200000000010000800000104000200008000000002000000000002004002000080000000000000000000000000000000000008000000000000049000008000000004010000000000881001100000000000000080802000000000000000100000000000000000008940000000004002008000400000400000000010000000400400000000000000000000000000000020000001000000000000000002000000000000002100000000000000010000000000000008000020100000000000000000000000000000060000000000000000000000000000000000000000080000000002000200000008000000020210000000000800000001800002400080040000000000000020010000000240000000000000020000000200000020020000802000000000100000000880000000000000000102000000000000000020008200001000000000000000000000000000000000000004000000000000000000804000100000004004000000000000000000102000100000000008040000000001000000000000000000000000010000021000008000c00000000000000000000080000000002010000000000000000000000000000000000000000000000000000001000400000004004000000000000800000080000000000000000008000000000000800000000000000000000000000000000004000000020000100000000010000000000101000000000000408000000000000082000080000000000000200000000810060000100040020000000000000000020000000000000000000000000004000044000100000000000000080000008000000000000000000000000000000800008000000010000000000000000a0000000000080040001000020410000000000080000000000000800000000004000200000000000040001000000000400000000000000100000100000000000400000000000000000000400400000000000000000600008100000040000800000100000000000000000000100080000010280000000000000020000000000000900000040000000000000000000c000000000000080100000010000000400210000000080001000000800000000000000000100000000000000001004000000100000800000000000012000000000000400800600000000000000000000000000000006840000000000100600000000100000008000000400000000000080000000000000000090000808000010620000040000040000000004000040004000008001000102000000000000002000010800084280000000000002000800000808000002000002000100010000400008000000001040003000004000000000010000000000000008010000000000020200000800004000400000044000008000000000000000005000001000100000000000000c00000000000080000010000000040000000004400000000000000000440010000002003000002008000200000000002000010040008000000000002500001000000400200004800000040000800000400004000000000000010000000000002000000000000000000200000080000000020000000000000000000000000000020020010000000000010000000000000100000800000000000000000000000089000400000000020000100000084800000000000080000001000008000000006100004000000a00800c400000010000000000000200000000000000020000400000004000000000000010000001000000000400000000000000000200000000000000804008200000100010000000800040000000000008000000000000000200000100000000000000400000900001280000000000000044002000000000000000001400000000100400000800000501000002200000200000400000000000000080000000000000a00000000000140000000000000002008020000080000c000000000001800040000000200000000000000800000080004004400000410008000020480000000000000000000010000000000000000000080080004000000000000010000040000002000010000200000800000000000008000000004000800022002002000001000100000000000000000000000000000000000000000200001020000800000004000000000000a40000000001002020000000800410000000000000000000000008000000000004000000000000400000000000000000022000000000000000800000000000000000002100000000000000000000200000000000004402408000010001001000000204200000040000000000000800400000000040400000008000a00000000000040000000000000000400200000000021000804000000200100040400000000004000000000000000001000000000000000000080000000008000000a000000000000080000020000080000000000000400000001000041004002000000201010000000000002000000000000000000000c0000000000080200000000000040000000002000010000000000008000000000000000100a010000000200000020000008804000008000000200000000000040001000000000000000010000000000000040040000004008000000000000004000210200000000000000041002040006000000000000000000500000002000000008004000020000000000010000000000000000000000000080400000002000004000000004000000000000000200000000000200200000000020000000000400000000080080000000000000000000000000000000000000000000000000800000000000000000000000000400000101000000000090200000011000000000000000000000000000000000000000000200000000000000000000800000008000080000000000000000000000000002000000100000080010000000000002000000002000000000000020200000000800042400000008400000000000000000088000000000000000000000000004000108000200000000120000800000000000100000200000000000010020008a000000000000000002000000000080000210000000000000008000000000000000800001000000800000000000000000000001000000000000000000000001004900004000048000100000000000800600000000000000000000000800000000000040000000000000000001000000000000000000000000401000000020001001000000000280000040000000000000000002010000002000000000000020000008000002000000000040002000840040000000082020800010000000006000000000000000002001000000000008005000440020080801000000000000000800001000000000000000000000000004000000000040400400000000000080000000000000002001000000000000008080084000080010000000000000800100000000200008010000000000000001000000008c00000000000022000002000004200000040800000000000002001000020000000800001080800000000000000000020010000440000000000000000000000000000210000004000000004000000000400000000000000004000000020000000000020010000000000000000000000000000100000040000000000040000040010000020000000000000020000000000000000000000200000000000000000010000000000000018000000000000040000000000808200002000000000200000001000200000000000000000008004010000800004000000000000000000004000004000000000000000000000000080000000000000000001000880000000000100000440000000000c004000000004000000000000000000000000000000010000000800000000000000000000000000000800000000002000000000480000400800000020001001000000000250000000000001100000000080004000000000000810000000000800000040000000000000000000000000012001000000400001000000000400080000800000000000400000010000100000000000001000000000000000000000000000000010000000000000000000000008000000008000010000000000000000000000000000000000000000000000000000000000000000000000000000000000800002000000044000004000002000000001000000000010200000010000000000000000001000800000000000000000000000000000000001000000180000000000000000000108204000000000000000000000100000000080000000001008000000002400000000004000000100000000000000000800000000012000000000000020000002d000000000000000004010000000080000010010000000006000000000200040000000001000000000000004000000000080000002000000000000028000000000081980080000000000000000480000000000002200000002002000000000000800008002000000000200000000400000c0000000008010400800000000800000000000000000000000000000200100000100000000000800000000008000400000000040000000000000000000180000000000000200010000000040000000040200000000020000000002000000000000000000080040000000000010000000021001000004000200000000880000000000020000000000000000000000000000000002100000000000000000020000000000002001000000000400000000000080002000000010a002000000800440000000080000200000000000000220004000000000000000040000000000000000000000020000000000002000000000000000010000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000400000000000000000000000010000000000081000000000000000000800000400000000080000200010000000000000080000040100000000000000000000000000000000020800000000000000100000000000000000000100000000000000000100040000800000000000000000100000022040100000000000000100000012000210800000000000000000400002001000000000000000000040000000010004000000000000000040000000000000002400000000920000000000000080100000000010000000080000000000000001000000000000000080000000000000000080000008010000800000400000000000002000400000000000000000000004000000000000000000000000800000000000000000000001020000000000000000000000000010000040000000000000000200000000101008100000000000400000000000004000000000000000000000000000000000000000000000200000000000000000008000120000000000000000000000000000000000000000000440002000020000044000000000022000000000000000008200001000000000000000000000404000002000080000000200000000000000240000000000000000000000000000000000000000000000808040008000000000040080000000000000000000000004000000008014000000000800018000001000002000020000000000000000000000000000001080000000000000000040000c100000000040800100000000000000008000010000000024020000400034000000000000000000000000000220000000040000000040000000000000000004110000000004000001000800001004000000002000000000000400000004080080002000000004000008000000000041000000000000004000000000002000000000000000000000000000001804000000000000440000000000000000000000040000000000000000000008042080000000000000000200000000400000040000000001000000004000000000000000000000050000004000000000000000000800000008000002000000020000c80000000010000000000000000000400000000008020000010000800200000000800000000000000802000000000000000000000008040000080000020002000000004000000000000000000000000000000000004000000000000000000000000000000001080000000000000020000000000000000000000000000000000000000008000000400000000010000008000080000000000000101000000000000000002000400000000000028220000040000000000000000000000440008000002082000000000020000000000080000000000000000000020040000000000400000000000000800008000000020000000000004000000000040000000000200000008000100400000000000000000000008000000000000000000000200000000000000000040000000000020004000000040000010000000000042000000000000000000000000000000000000400200000008100200000010000000000000000000000000000000000080000000004010000000000010000010000002000000008000044010000000000008100000010000000040040000000000000000000000000001100000000100010000000000000000000000000000000000000000000000000000000000000000000000000002200000000000008000000000000200008000000000008000000000000000000001000000004000000c00000000000020000000010000000001000040020000000000004800000000101010000000400000000000010000000000000000040000000000808000080000000020040000000000000000000002000000000100000000000040000002000000100000000000020000000000000000008000000000400000000000000000000000000000000000040000018080000080000220000000000000800000000010100000000001000000000010010010000000400000000000200000000000010000000000100000000000080000020000000000000080002020000000000000000000000000000000008000000000000000001001000004000000004400040000000800800000000000000000000000000001000000000000000000000000000000200000000002000000000000002000800000000000000000000000000000000000000140000000080000800000000000000800000000000000008000000004000000200000002000000000000000000000004000000000000000000001000080000000000004001000000001000401020004400004002000000000000000000000000000000000000000000000000000000000080000000040000000000010000000000200000800000000002081000000000000000000000000002000000000000000000000000000000202000200000100800000000080000108400000000002200000000000800000000000000080000000004000000000040000000020000200000000000100084440200400000000000000000000000000000000000000000800000102000000000000000002000000000000000000800000000000400000000040001000000000004200000000000002000000002018000000000000004081800100001000000000000000000000004200000402800001000000200048200000020000000000000040000000000802000000000004000002001800000002000000000000022008000000000080000000000010000400000000000008008000014004000000004000000200000000000020004000001000000000800000000040100000000008000000000200000100000001800000000400002000000001000400000002200000000200000000000000000000000000000000000200000004000000000000002000004002001000008000400000002000800000010200080000000000002000002002000000000000000000000000000000000000000000000000000800008000000000040020000000000040000000000000000000000040002000002000000000004800000000000000040001000000000220001000000000000000000000000000000000000000200000400000000300000000000000000010000000000000000000000009000000080004000000000000000040000002400000008008000000000000000000000020000000001002000000000000000000000000000100000000000000000000000008140000201040000010000004000000040000000000080000000000080000000002000000000000000000000910000040000000000000200000020000801000000080000004000000000000804000000020000206000080000000100004200020000c0000000000008000800010000100000000000000000004000010088000002001000000000000100000000000000000020000001000000000000000000008000000000000000000002000040100000000810000010000002000000000000408000000000000000000000040002000000000000000000000040000000000000000400000000001000001000040000000004000400000000800000000000400000000000000004000005000000000000000000000000000100000002040004080000000010000020000000000000000000800000000000000400000000000000000800040000000000200080001000080000000000000008000100000000000004000000000220000040000000000801008010000000080001000040400241000040000040000040800002011800000000000002000000000000420000000000000080000000020010000000000800000000000000000000000000000200000000001000000140000000000000000c0000000000000000000400000000000100c000000000020000000000000000009000800000000000000000000400000000000001000000000000040000000400000000020111000000000000200002000000000000000012000000040000000204000000000000000000000000000000000800000000000000000000000000000000000400000000001400000100000004000000000004000000008000000000200000000000040000000004009000400001000000040000000801000000000000d00000000008000000000000080000002400000000800040008000000000000000008000000000100000080000008000000000000000020000000000000000200000000000000000000004001000000080000000010000000000000000000000000000000000000000000420020040000000000080000080800000000040000000000004200001000000000000000000008200000000000000081002004000000040001008000000000000008000200000004000000000040000000008000000000000000010000020000100000000084000000000000100000000000000000020000000000002040008000400000100000040000008001801000100400000100000000000000000000080086000000000000400088800000000004000001000000000000002000000200000000000000040008100008000500200000200020002000008400000000000000004000000008000000040000004000002020000000000000000010000000000002000000000020000000400400080000000000010000810000000000002000000000000080000002100000000002000000000000000040000000000000004200041000000400000120000000000220000000000080000800010808000000000000000000000000040000000000080008000000400000100008001000000000000200848000000000000400000000040000000000100000000000800000000002000000000000000000c00000000000000000000140000000000000100000000000000000000000000210000000000000000000000002001020800000800000900000000000000040000000000000000000000000000000800000000000000000000200000000000000000800000024110000000004010000100040000000000008000000000000004000000080000400400800200000060000040002000080000000000010000000000400000000000008000004004000001800000000000000000000008000000402001020000000000000008004000000001000440000000000000000200600000000000000000000000000000080000000000000000000000000000200000000001020100010000000000000000000000040000000010000000000000000010000000000000000000000080000000010000000810400000000000000000000000041000000000000000800000400000000000002004000000000040000010008000000000000080000000000000200004600820000000000000010000002010000000000100020810080000000080004000001000000000002000000000004000000000000000000000000000000000000020002000000014000000000000000000000000004000000040000000000000202000004000040000000008003000010000000800000000000000000000000000000001100004000000000000008050000000200022040000000000000000000040800020000008400000002000400100010040001000000000000000000000000800004000000000000014000000000102000000000000040000000000000040000000020008000004400000060081010001000800900000200000000000000000000000000010201020000000002000001200000000000080020000200000000010008100200000002020400080000004280000040000000000000080000800000020000010808000800000000000000020000000000000000000000000000000008080000000000020000000008004000000000000000000040000010000000000a00800000000008000000004000000000000000000000001000000000200200000000000802000804000000008000000000000000004002000000000000000010010000000408000000000080000000000000000000000000000000000000000000000000002000000200001004000800000003010000000001010000000000000000000040000200000000000000000010002000000000000000000000000400000000010000000200000000800001900000000000004400000000800800000000200000000400200000000000004000004000001000000101100000000040020058000000000000000800000000000000000000028080000010000800000000040100010000000020000000000000000140000400000100040000000000820010000041000000a00000000080000011000000000000000000800000000020000080080110000000004000000000000000000000000000000000000020000400008010001000000120008001000006000000000500000000030040000000800040000400200408000000100000000010000000000000002000000000210200000110001000100004400000000000885008000000000000020000000000004000000000000000000040000000000000000000001000000000000000000200001008100500000000000000000000004000400000000400400000000000000000000000000004000000000000000000000000000000000080000000000000020000002000000000000000400010000110000000000020080000000400000040000100000000000800000000008000000000008020000000200004000000000800000200084122000000000000800000800000108000000000000000000000000000000000000020000040000010004012008000001002000010002000000020050000000000000000000200002400000000180000000000000000000001000000000000000000000020200000000000008000001000200000000080000200000000000000000000000208800400000000008180000002200000400000000200080000000000000040002000000000000000800000000000000800200000200000000000000000004000100100008000000000000000000000100000000004000018000000010000000000000000000000000000000000000000200400200000040000042000000008000000400040000000000000000000000000000000000000000000000800000000000000000020000000001000000000208000000000000800010004000004100020000200000000000000000002000000000000000881000000002000000000000008000000000001400000000000000000000018000010000000080000200000000001008000000000000000000800000000000000080000000000000004000000008000000000400008000004000000000000000000000000000090014008000000000006020000000000400000000000010000000000002004000000100000000000000000004020040001000100000000000000000000000000000000000000000000400000004000040000000000020000000000000010000000000008020100010000006000001000008042080000000000000000004000000000000800200040800080000000001040000000000000200002000000000020408020000000001000000000040200002000000000400000000040000000000000000010000000000000020000000000000000004000000040000000400202000000000040000000000000000000000000000000000010000000800000000000000020008001040000000000000000100008000000000000040000010008000120001010000200000000000000040000008000000000000000002000000000004000000000110000000000000204000400000000010000000000002000100090000000100400000000000000000000801000000000000002000000400001000a0000042000000000000400000000000000200000100030000000000400080000000080000200100400000810000000000000220000010000000000000100100000000000000000000000000200000000000208008000000000120000810000004000000040000008000010000000000400280000000020040100000008000800061000001000000080080000020010000000000000100800408000000000000080000004000000000100001000000000000000010004000000000000010000000000502000100010000008000000080102002000208080000000000000400001000100600000000000080401000000000000000000800800002004000000000400000000000000200800400000000800040400000100000000000000080100000000000000010000000200100004200200400400420800000000000100000800000001000006000000000010000000000000002000000000800000200100000010000000000000000002000000008000000800000004000100000000000000c008004000000800001000000880000000010021800000000001000000100000000080004000000000000000000000000000100000000800000000000002010000080080410001800040002040000000002000000200000000000100000000082000000203000010000000000000000120000000000000010102000040000000000000000000000020008000000000108000000000000182200000000000000020000000012020220000000040081050000008000000000004000000000040080000000010100000000000048008000000008020000008040004000000800000008400000000000000001000040000000000404000000000000010000000000002000000440000040020000800000000000000000004008004000001010008000000000808000000400000000800001000000000008a0000880000000000000000000000000000000000000000002000000020200100000000000000000000200000000000000000000000000000000000100000000280000000000400000000001000000100000000420000000000000004000000000000000100000000000000000010800051000004000000044004000000008800020000000000000001000000000100000400008004000000000000000200000000000000000000000000000000000001000000002000000088400001000020000000001000040000200000080040000000000000280008208100040000000001010000000000000800000101000000040900000100000202402001000000080000000200010000000000000000000000100000000001000000080000004000008000000800000000000200000100000200000008000020000008220000020000000000004000000002000000000002080010400000000000000008008400000000400000000804000000000008000000000000000000000000000000000200000000000004800000000020300000000000000000000001000002000004000000020000080000180000000008100000000080044000800000000018000000001000008100000000000000000000008000000402000000002001080000100400200002010000000000000000400000001000000000004104001000000000800000008200000002000010000000000000000000000001000020001000001000000000000000000000000000000024000024080000000000800000000042002000900000000400000800000000000010001000000080040020000008000000004000500002000004000000002000000004001000100000200200090000400000000004000400400100000000006000000020000028000000000241000000020000a00400020000100800000000000100000000000000000100000000040004000000000000000000402000000002000000802000000000040000000000000000021010000800044000000000000020100800000100008000000200080000000000000000000200000100000000000002000000000000000000000200000040000000000000880000400000000220000000002040000200000200024000000000000180008000000810000000000000000100000000000002000000000000000200000000000004000100000200000200010000000001000000000010000012000080200000000000000000080000000200000000000000000000000000000000000000000000002000000200000000000000000080000000000000000000000000000000000000010000000000000000000480000000000800200000000000000000000000000000000000100000000000000000000000000000000400001000000000000200000000020021000090000000000000040000002000008000200000008000040000000000000000000020100000100000000000000000000020000008000000200000000000001000000000000020011001004002010008800000000800000002000000040000000000000000400400000000000000001000000800000000000000000000000000000200000400400000800000000000100200000410000000400000000000080000000000000000000000200000000000000000000020000000002040000000000000100000400080020000040020100010000400000000000080000120000022000000020004008200000000000000000000000000002000000000020000000000000000010000044000000000000010001000e0000008000400010000000000000000000080000020020000000000000000000000000000000000000000040001040000400004100001008008000000000000000000008008000000080000004000000000000000000000000000004000040000000000000040000000200010100000000000020000100000000000000000000000000000000000008000000000000002000000100060000100000008000000400000000000000000000000000000000004008000002000000000000000000080000000000010002000000100000000000000000000001040000008004004000000000000200a80000000000010000000000000000000808600010000000040001000000004000000000000004000000000000401000000401001020000000000200180000000000014000000010000080000001020400000000000000000000000000000800000000000000202000000040400000000000000000004018000000002000080800000300000000000012400000000000880000000010000100000000000040000000000000000000000000000000000100000000080080000000080200000004080140084000000002810000008000000000800000000000100008000400044000000000000000000000000100000000000000000002000000800500080100000000040014000000001203000008000000000000000004000000000000001000080402000000000000000010008000000020000000000000000000810000000000000400001100002000000000004000000000008000400000000000000000000000c000000002000020000080000004800000100840000000004000012040080000000000100008000000001000000000000002000000000106000402080200000030008800000001010000420001000000080000000084000000001000021000000000020000000200000000000000808000000000100000c00000000000202000000400000400000000000401000040000000000080000000400200004a40000100008000000000000000000002000008000400000000000001000000000000200000100000040000000000001000002020000000000000000000000080000000000000000000000009200080000000000000000018040000000010000800008000000010000000000001000008400000100800000000010080000080060000008010000000480020000000000004000008000000000000000200001000000000000040000004000000120000000001020000000000010000004000000000000000000000800800000000000002000000000005000000800000000000000000000002800000000008002100000010000000000000000208000000000000000000100400012000000000000000108004000000000001000000000004000022200000000000000808040000000100000002000100800000000000000040000000000000000000001000000000200000000c102000000020410020000800002000000800000000000040000002000000000001000001000000040000000000008000000000000000000000a0040000000000000000000000000000000000004000000010000000000000010000000800000000040000000000024000000000008001000180000020400000000804000000000040020000000004000000000020000000000000000000000000020810001000004000000000000800000021000000000000008000400000000000000000340000000000802001000000000200400000002000000000000000000001120000000000001000000000000000000000001000000001402204000080000000000008200000a000000400028000002000000810030010000000000020001008000001000100000400000000000200000000800000000000000100c000000800400020002000042004000208000000020001000010000000400000000000008000000200200000008000000000000500000002000000000000000004040000010000094010000000002000000100000000000000000000002000000000000002000000200000100010002000000002000400000001080000100000004200000000000820000000000080000000000000000000100048000001000a00000000080000000040040000001000002100000000020070004000004080000004404010000000000000000000000000000000020000000800800080010000000010000000000000000000000000004100100000000400000000000201000000000000200060084080030000010000008000100000000202200000000004022000000800000210001000000000040020008000008000000040003100000000000008000000800001002000002000000000000c00400000080002000000200200000000000041000110000004004000000100000400000200000000004000000010000000000810000200000080200020000000000000000000000201000002000060400000100010841020120400000300000080000020000004000000020000200000400080000000000210000000008000000000108000000400000000000000044000020000009000000000008120000000240000000000000004000000000000000000800008000000002200400100000400000000000080010080000001000000000000000200000000000000000000008000002000000000800800000000001002000020000000404000000000000001000000000000004000000000100800000000000200000001200080000000000800000000000100000000100008000000000000000000004040008004400000009000080000000000000200000000020000000000000008000000020008220000000000000800020000000000000800000000000400000000000000000000000000800000000000000000020080000000000401000000000000000000840000020800400060004804000000000000400000000001108008000000080000000000000000008000040000080000400100000404000000000000010000000000002000000000a00000000000400240000000000000001008000000000000040000000000000000000200000000000241000000000000020000000002400000000200200400000080000000100800000000100442002400000090400000000021000000000000000000000000000000008002000000040010008000010000000000000000050000000000000000000000000001000000000000000000000a0000000080000000000000000000040880000000000000000080000000000000000000000104080000400000010000880800000000200000000000000080000000100000000001000000000000200000000000000000002000800200000000200000000000000000000018000000000000000000004000100000000100011000000000000000000400000000000000010000800002000200000000000000000200040100000000000000000000400020000004100000000000001400000000100080000000298000080200000000000001b00000000800100280000000040000000040000080000000101000000100062000000000004000000020000000004000080000000000010000080000000400020220000002000040100002000800000000000000004020000000100000000000000400000008000000000402000000000800000000000000000000008000000800000000000000000008000000000040120080002800000000000000000000004200000080000000000000001000000000000000000000000000000000000008000082000800000000010008000000000000000002200000200000000000000082000000000000000001000100000000000000000880810000000000000000000000000000040000000000000000000000000000000008302010000001000020000004090000000000000000030000000040000040400800000000000000000000000000000000000000000000000040440000008000000000008000800400000000000000000000a000000000001000000008000000000400000800000000200010000000040000000000000000000000000100000002000000000000904000000000000000000000000000000000000100000000104010000000080000080000000000000000000000010000300000000081000000800401300000008000044000000004040000000000004000000000000000000000000000000008000008020000100020020000000000002000000000800002000000000000000000000002000010000000000000000000000024000000010020000000000080000080002000104000000000000000000000200000000000000000000000000000000000000000000000000000000000000000200000000010000080004001008240000010000002008000000000000200000300000000000048010100000001000000000000000008000000000000000000000000004080000000000010040000000022000000000000002400010000000000000000000000000000001200000000000080002000100000004000000000000000108000000000010000000000001001004000000000006800000008000864200040010000000080040030004004000000080000000200000000000000000000000000000010000000000080080000000000200000000101000000000400000000410000000000000004020000000001c00020400000000000000008000000000000800400000800000000000200000000004001400012000200000000010000008000000000000000000000000000000800000000000002000080002000400000000000000001000000000000000000004000004000081000080000000040000000c00002000000000000000100000000000000000020000000100000000000008000000000000010001000002004000000000001000080000000000000200000100000040080000000000000020000000000000000200000000000000000003000000000000000000000000040010100000000001000000000000000080000001002800000000000008004000801000000000200914000002000002008000000000000000c00428860000000000008000000000000000000002000000000010000000100000000100000000008000000080400000000010a400000000010000000000200000000000000000000000000000004000000000000000000000000000000000000001000010000000000002000000000002000000000000000000000000000080030008000010000000002000008000002000200010020100000100000000001000800000000000000020000000010808000000000004000000000000000000000400000000000000000000000008200000200000000000000100000002400400001000000000000000010004000000820000000400000040040000007010000800010000000003000000000000000000800000000200000000000000200000000000100000000000000000040800040000100000000000000c20000100000080000000c0030000000000020001100000a00000000000080000000000200000000008000000000000020000000000004000000000001200002000002000000000000000800000200000000180000000000100000100000000000000080000880010010000010000020020000000000400200000020002000018000404000000000000000000010084000000000040000100000008000000002002000000004000200000000000000000000140000004200020200000000000004000040400000044000000000000000000000000000000002000000040200002000000000000000000000000000004084000008000408000000000080000000000010008000002000000042000000000000210000000000040000001000000000000000100000102000000000000001002000000000a00000800000000000202010004c0080040000008000000000002000002000008000000700000000000200000008400040000440000000000200000200000000100600000000200400000000000080200020002000040800000000800100200000000000000010000000000200000000011200020000000000000000004020000000000400200000000040000000000000000000000000000020000000008004020000000800020000100000000080000000000010000000000c000000000000000000100000080000000000010000008010800002000004000104000000000000000000000000400000000000000400080000000001000000000000200008080000020000000000000000000002000002400000000000000000400044010000008000100000000200020000480000000004000020002100000200000000000040000000000000006000200000000400000001018000000000005022230000000800000080800000000010000000000000010000000000000000002000000010200000000000000000010000000000000004040000000000000000000000000100008020000000000404020000000000000000000000000001000000800000000000804020000000000000000020000000002000000000000000000000000002010008100404008000800400001000000000000000000000000000000000000000002020000000000008000000000001080000000000000000000000000000008008000400000000000000100001000000200008000000000000000000020000010000001000000000000200001000800008000000010800000000000000000080000000404200000000000000000000200000010000000000800000000000000000000040000000004000400020000000000000400800080000000080000000040000000040000002000000001200000020800000114000000000a80001c20000400000000000200000000000020000041000000002080000000000020200000000000000100000801000000000000000000040000080000000100000020000020000010000400000000000000000800000000000020000001010020000000000040000010090108000000080004000000000000800000000000200000000000000000080000000000000220800000000040000000000000000002000000000004000000000000000002000040100000000200000000000002000000800000000100010000000000240004000002000000000000800040022800000040000000008000000000020100000000000002000100000400000200001000000000022001000100000004100240000000000000000018000080000040000000000020000000000800001000000080000004000000000000000000080000000084480000800010000100000001000100040080040000008000800000010080000000008100000010000020000000000004800008800e000002000000050000000000402004000000001000000000184200000008000000000000001000008000000200005000400000000000009000000000000000100000020000000400120002000000000402000000000080000400000410021800000800000000000000000040800040000000020400000000000000010000000000000001000000000000000000000800040200000000000000000000000000000000080208010000008000010000800000000000000801000000000000100010001000001084000000000000010000080200012000000040000000100000400000000010000000810000000000000000000000000800400000000000000100020020001000000000000000000000001002400002101080000000000201400000000000000000000000000000800080000000000000000020100000000040000400000000100080000009004002000410000000000100400000020000000040000080100000000000200100000000040000000200800028000000000800000000000010000040000000000080002000000000040002000000008004000008000080001010800000000000000000040000108000800000000000004000000000008010800000084022000000000004000400000a40000001000200090000a000020800000000000000000000000001000000000000000001000000012000032000004800000000200000000000040400010000000000000000000000400200820040800140000000002020400200000000080000000400020000100000000000000000002001008100000000004000000000020a0000008000200008000028002000800004000020000000008100081000002001000000000240000000004000000000020002000000000030200000000800000000040002200002000040400000000020004040100000001000040000100000000001040000004002000000001000008000000042000000000000000000000800000000000000010004000000000000000000000000000000004000200000028000000010000000000020000002000020000080000000001000020000000000080000000800000000000000000000000a0000000080000004008020200200000400040280000400400000000000020000000020000008020800008000010000200020000000000000000000000000000000000000000000004000000001000000000002000000200000000000000002800100000000000000080008000000000040c00040801000010000100000000000000000000000040000000000000200002100010000000020000000000000000000000000000000000000100001000000000400044000008080000800210000000020000200000000000000000080001000000000000400000000000000000060020200000040000000104082000020000000008001000000000000000008000000000000000000000000000000000000000004000000010000004800000010300010000001000002000800000000000000000000800020000000000040010000000000002000000000000000000080000000000008000000000002000000000004000041000000000024000010000000004800000000000090000000000002000000000000000000000000000001000000000000000000001100000000000000100000000000000000000000000080000000004000000000000000000010001000400000040000000000000002001000004000000000000220000000000000000000000800000080200000000000080800800000100000000200000510000000000084000000000000000800002000000080000021000040004000000000000000000000040400010000000002000000010100020000002040100800000008002002210000000040000c000000000001000200000000000000000000000000080000000010020000000800000001000000000000800000000000000000020000020101020800002000010000000000002000048000000000800000000000000400000004000004412000080100000000002000008000040000000000200000000c00800800000000000100000000000040000010000000000800001000000008000000000000000c00000000080000800800000000000000000000000400000000060000000080000000000400088000000000020004000010008000000080001000000000010080000000808000000400000000400000000000000000000000000004000000000000400000000080000000008002000000000001001000000000000010000000000000000002002000002210020000040000000000880040000040100000000c00100000040000000000000000400000000000200000000000000000201002000000000800001000000100000000000100000000000000000010800004000000000010000000000000000000001000008800000000000000000000000404000000000000080200000000020000000001140000400000000000002002008000000000908200000000000400000000100088000000000000000002020000000000020000000000000000200000400000000000008000000000000820000200000400000000000000000000800000002000000000000042000000040010000000000002000000000000000140000000040000000000000000100000000000000000002000000000008000002000000002400020200080000001000000204800401001000004002000000000012000000000202001000800000000100000800000000000000800000000000000000100000000400040400004001400080000000a01101000000000200000402400000004002000000000000000000000000000001000880000040020000000000004100808000008000000400000000000004040000001020000300800000000020000000000000002400004000000800000000000000200000000000000000000000400000000800000080000000000400000002001000000040004000000000000000000000000020200100001000000000400000005010000400001000800000000200000000000004000080000800018080200200000000040000200000000000000200000000000000400000000000101004000008000600000400a00080002008000000000000000000200000000000080080800202000004000002000200000040080000000000000000000000000008004800000000000000000000000002000000200020000002200000000000008004800000000040080000040000100000000004000004000000000000000000104000400000021000000000800000a10000000000100000200000000000000000000050000400000400040000002001008003000000200000000008000100008002001000000000800000180400200400000008000080004000000000000410800000080002040000000040000200000000000000000000000000000000000004000020000008000020080000000002010000000088000002000001000000000000000000800000010400000000100000200400000000000000000000000000400000000400000000000000000000000000000000000000000000000020010000000000400000002000000000000000000000018000800000000080000000000100000000000000000080000900000001100100040020000208000000100001000000208408000001000000000080000200004500000000200000100004000004010000400800000000080000020040010000000000040001002004010040200021000000000000000000000802000000200000010001040020000000004000000000000800010000100200000008000040800120000000000000080210040800010000000020200200410000010000000000000080000c0000000000000000000000000000000090000000000000000004000000000008000002000020040000000000040248000001004000000208000400000020000000000000000000000003000000000000000000020000001000000000000000020400000020000002000000008000000410000000001000010000080022000108088000000011000000000000000100000000001000000002001000000002000100801200003000004000200000080002400004800000a0000000100400240000200c0004000000108000000022100000000000008000002000003000000040000018000000420001000000402200000000000000000080000000e0120000040000001000000000000004001000041100800100020000000000000000000000000000000400002000100000a0200000001000200000040004040000000008c0400020800000000000000000001000040200000000008000000001441000001000000000000000001000000000300000200200800000002000000000020000000000100000000000008000000000080400880004000000010000000000000000080000000000000000100000208800000010400800000000000100001002000001000000100000000040020000000000000000000006000000240000000000000000000000400002080000000000800000000020000140000004010400400000280020080000000080220400000000000001100000000000240080000000020200008000803000000042000100000000008000000000000000008001000000000800000000100000000000008004000004000000010000000800003000000402008200000000410008000000000000020140000000000001400010000000080000000000008000400000000008000000000001800208000000012040000000000000100000000000000000000800000000002000004000008000000000080000020000300000100080030008020001000002000002004000200000000800040000000000000000000000000000000000000100000000000004000000800800080400000800004000000040000000000000000000008000000000000000014000000000000000400080000000000000000000000000000000000000000010480082000000204008000800020000000802000080000000000000800040000009000200100000010100020000010000002000000000000000004100000800000000000002080000008000c1020008004000204000004000040200000000040400000002000000000100000400000000000040000000000a8000000000000000802000000840401000002000000000000000000024002000000040010001080000002000404022820000000800000000000010000000000000000000000000002000000000000000180000000040002100000002002800000200400000080000000100000000020800040000000000300000800104000004800020000000000000000000000000000000184002800400000000004000000000040000000000000004000040000080000c000000002000012010080400002000000004000000000800200040000000000000000004000000000000000010100000000000000c00000000000000400100400000000000000000004044802000800000000040100000000000000000400800200000000000000000000000000000000000000000000801000020000080000a0000104100000400000003000000000100000400000000000800000000008000008200000000000000000000000000270000000000000800001000000100000000000000000200000000010000004000000300000000a000040c00000020000000000004000000000000400000000008400000020040002080048000200100000000000000000200000000000000800000000000101000010000000008102000000000000000000001008000000000000000000000000000000480400000010000000880001000000000000009800000000000400000000000000410000810200000000000000080001000040100000000010200000000008800000000010020000000000004000000004000020010000000080000004008000c00c00000000004200000004028000000002000000000000000000000042001000000004000000002000000000000008000200000009500401000000100000240000020080200000000000800c000000000002000040000004008040000000081000008000002000001000000040000000040020000001020000000000280080200004010010020420002100000010000000200010000000000000010000004004080404000200000000800000000000000000000000000040000802000080200000008000020800001000001500000000008040000800000800000001000c00000000000000000004020001000100000100000000208000000000000000000000002000002800000000080000400000002200002080010040000410000000000400040000000000002000000800000000000000480010000000000100000000080000200101000800000000000000004000000100000080000002000000000000080104000000000a00000800080040080000010001000000080020000080300008000000400800010000009000400000000200000000010000008004202040000000001009000008000000020000048000004000000000020000800000000000000000404000080100080000000000000000000000004004000000000040000000000009000000000000000000001102002100008000000020010000000400000040000000040000080400000020010000000000000000000400000010000000100000004000200800000000040800000004000100000000004000000300000200000000200040001000000000000000000000080140000040000000000008003000008000002000000400001000000000020000120000000088004080000010100014400000008012000008000200000000000004000080000000000000040000100100000041008002c0000000000000000000004000080002020201000000002040900000050000000110000000010004000400001000000040001004000300000420840000000100040008000210008000020000001600004000000000800040000000000000000400000000000080000008000000001000004000000000000080020080000010000810000000000001000000000020000000000000048000000000008100100002000020000000008004000000000000840000000100000000000000000000000000000400000400000000000004004200800040000000000000000000000030000000010000000000000000000000000000000000000400201000006000500080000000000000000000000000008020000100002000000001000000000020004020020000100c0000080000002000000000000000800000000082000000000000000000002440000000000020000010000000000000000000020000040020008080200000000008040c2000010014010040000008000402400000040000040a000000000080100c0000010003000800000040000608000020000080040000010000200000001000000800000100610002000000101000400000428000000044000000000000002010400480000200000000004000010000000001000000000000000001000000000800104000000202100c0000000400808400000200100801000000000002000000008006000000000000000000000080000200000000000000000080100000400000828000000000200000000080000000000000001000080020000000000000000040000002000040000040000000000008000200200100000000000000400000008040000000040000000000000000000000000000000000100300000041000041c00000000000100000000800000000000010000000400002000800000000000000440000000000208000000440000008000000000000000000080000008080040000000000a20000000000000000000000
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1286602751 4 lowWeights highWeights (1286078464+i) || R86RankSplit.branch 1286602751 5 lowWeights highWeights (1286078464+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
