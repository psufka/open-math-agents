import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

private def localWeights : List ℕ := [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

namespace R87RankSplit
open FourthQuotientCount

private def mergeRows (x y : List ℕ) : List ℕ :=
  (List.range 7).map (fun k => lookup x k ||| lookup y k)

private def keepRow (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range 7).map (fun j => if j = k then lookup xs k else 0)

private def ref (cap : ℕ) (seed : List ℕ) : List ℕ → List ℕ
  | [] => seed
  | w::ws => FourthQuotientCount.advance 6 cap w (ref cap seed ws)

private theorem ref_append (cap : ℕ) (seed xs ys : List ℕ) :
    ref cap seed (xs++ys) = ref cap (ref cap seed ys) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem ref_limited (cap : ℕ) (ws : List ℕ) :
    ref cap [1] ws = FourthPaged.limited 6 cap ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [ref,FourthPaged.limited,ih]

private theorem advanced (cap w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (FourthQuotientCount.advance 6 cap w rows) k =
      FourthQuotientCount.newCell cap w rows k := by
  simp [FourthQuotientCount.advance,lookup,List.getElem?_range (show k<7 by omega)]

private theorem merged (x y : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (mergeRows x y) k = (lookup x k ||| lookup y k) := by
  simp [mergeRows,lookup,List.getElem?_range (show k<7 by omega)]

private theorem kept (rows : List ℕ) (k j : ℕ) (hj : j≤6) :
    lookup (keepRow rows k) j = if j=k then lookup rows k else 0 := by
  simp [keepRow,lookup,List.getElem?_range (show j<7 by omega)]

private theorem ref_congr (cap : ℕ) (left right ws : List ℕ)
    (same : ∀ k≤6, lookup left k = lookup right k) :
    ∀ k≤6, lookup (ref cap left ws) k = lookup (ref cap right ws) k := by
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
    ∀ k≤6, ∀ q≤cap,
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
    (mergeRows (keepRow rows 3) (mergeRows (keepRow rows 4) (mergeRows (keepRow rows 5) (keepRow rows 6))))))

private theorem projected_eq (rows : List ℕ) (k : ℕ) (hk : k≤6) :
    lookup (projected rows) k = lookup rows k := by
  unfold projected
  simp only [merged _ _ _ hk,kept _ _ _ hk]
  interval_cases k <;> simp

private def branch (cap k : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (keepRow (ref cap [1] lo) k) hi) 6).testBit q

private theorem split (cap : ℕ) (lo hi : List ℕ) (q : ℕ) (bound : q≤cap) :
    (lookup (ref cap [1] (hi++lo)) 6).testBit q =
      (branch cap 0 lo hi q || branch cap 1 lo hi q || branch cap 2 lo hi q ||
        branch cap 3 lo hi q || branch cap 4 lo hi q || branch cap 5 lo hi q || branch cap 6 lo hi q) := by
  rw [ref_append]
  have agree := ref_congr cap (projected (ref cap [1] lo)) (ref cap [1] lo) hi
    (projected_eq _) 6 (by decide)
  rw [← agree]
  simp only [projected,ref_merge _ _ _ _ 6 (by decide) q bound,branch] <;> ac_rfl

end R87RankSplit
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554]
private def lowMask : ℕ := 0xbfeffeffffffefeffbdcffff7febff5ff7fe7ffdffffdfffafffffffffa6edb7f7dfbffffdffefbbfbfff7ffbff7ffdf9f7ff7ff7fdfffdf7f7fd9fbfffdffffffdf7fdfff67ff77ffffdf6cf7ffffffeffddd5ffff77fefffffffffecffee7fff79effffffefb7fffbdffeff79ffb9fefdfffcfffdffdffeefdf7d7ffeffefffbfffffffffeffff3fff9ffbfed777fffffefeff37ffbff7dfffffffbbeeffeffffff6ff8dffeffbfb4fbdefdffffffbbfedfbef7fbfbffbfff7ff3ffffdffef9fef7fdfeffdffbffffcffffbfffdfffdffbffe5fb77fbfff3ffbfff7fbfffdff3ff7fffffffddfffafbfffafecf7fffffff6f9f6fefffffffff9ffbbf7fffdefedff3edfffeffffff77fd7ffddf77ff77dfffffdf3fffe5fffbdfeffe7fbfffffbef7b7f3dfffff6ff7bffbbffffffffbfffffffffbeeffbfdcfffef9ffffffdffbdfffffbbffffffeffff73ffffffe6ff7bfcffffffef7fefb6fddfff779f7fdef9ffabfffffbdfe6f5bffbdfbdffeeffd7bbb7ffffff7ffdbddbf8677bfdefffffee7fbff5ffbffeeff7dfbffeffffffff75b77dfffffbef7fffdfeeffbeefffffecf3ff3effffffffffb77efebffbfdb7e7ff7fffffffbef57f79fdbff9dfb7ebffefffffdeffffff7ffefffffdefd7fdd77bf7ffffeffbf7fcfbaff6ff7ffbbfffd57ffffffbedddd7cd7fffffeffaffefff7ffaffffdfffffbfaffffffdfffeffbfedfffff7fffdffbbf77ddffffdffffffbf77ffff77ffffcefffbf6eff7fffffffffff97fbffddfffffbffc7df9ff7ffff777fffffbfffffff3fefdb7ffbffeffffbeffff7fffffffdfbbfffdffcdfbffbfffbfddff75dffbd3acffffbffffffffdfdffb7ff9f7ffff7efbaffffbff7fdfffffdff5dfddf7feffbefffffd73ffffffdf6fcdfadff9fffcffafefcfbdfbdff9dffdfdfeffee7fdfbfcbf77dfbfeeffbffffff77fbbb7effbfffffbffff7dffffff3b7dfffeffbffffffffd7ffffff3efffff6fff9fffffffff9fffffffefeefbdfdfff6dffeefdfffffffff6ff3ff7fffbf8dfff5fdff7ffd63df7fbffffffffdffbfefffffffffffbfff7ffbfffffbf77ffffeedfffffeffe7fff7df7fffdeffffffdfbfd79bffffdbffedfffefbffffffff7eff3ffbdff7fbff6fffbfffbfe7ffbfffffeffffbff7efdfffffff7ffbbdfdfff3fedffbfffbfaffffffffff9dfffffffffefedffefefffbaed6ffffbff7ffdffffffafefbbdfff7ff7ffdafffff7ff7fb7fddffeffef7fdfffffefff7ffffffffbf7efffbffffffffffff7bfbdeffdffffbfbdffffff7bfbf7fffffffbfffffffffeffffffff9ffceffffffffffffe7dffff3f39ff7dffff7fdfffffbf7ffffffffff7ef7ff7bcfdfeffffffffbfffdfb7ffddbffddff7cffff7fdfffffffffffbdeffffffeffff7feffff7edffecfdfff97fbbfffdffefaff7ffffffffffcfddffdff7eefdef7efffffdfffbefffffffffff7ffff7dfeffff7fffefdf6ffffffffffff7fffff7bfbff7fff7ffdff7bdfffb6df7ffdfff6fdf7fbff9ffedffe7fff7bfeffffbffbff7fffbdffbbf7dfffeffeb7efbf67fefffffefffdfffffffffb6efdffefffff6ffffffdbfbeffff0febfff7fffbbd8fffffbfaddfddffedff7ffdfffffffafffdfe7dfefffa777fffffbbfff7fffffbffffe7bffff7fddffffffdfffdfee7fffff7fbef6eff777fdfffffffff7ffbffbffffff3fffffffefffffffffdfffe7fefd7ffddffff3fffffffffeffffef7ffffffcff35fdbfffdffffefffff77dee7ffffbff8ffefddffdffd3fffcfffffffffffbbcf3ffbff7dfffef77f7ffef7f5fd7ff7fbfffdfeeffbff7fffffffdfffffefffffffffdffffefdffffffbfffdfafffdfefaffffffdffeeffbe79ffff7bfff5ffeefcef7fffd9bfcffffffddedffffdfeff3ffffebfff9fffdedfeffffffeffeefedfff77dfffffcfffffffbfddfbfffdfb7feffff7cfbffdbffbd77bf3bffbffffe7fdffbbfffffffffbfb9f7ffd76fffeffdffffffffb7fbbbf9ff6fffbfddffffff7f7fefbbfffdfffffff937ffd7fffffff76dfbeffffffdffbfdeefbfdebffdffffffdff7fefffe7dffffffdfbff7f7ffdfffefc77fefdfff7fff777bfffefdfffffff7f7ffffedfff37fbffffffffe77fff7fefffffffffff7fffeff767fbfefffedfbffb7f7fffffffff7ff9ff6eeffffcdbffffefbffffbbff5e7fefff9ffbfff6ffdff7fffdff7ffbffffff7feffda7ffffffff7fff7bffbcff7ff9ff7fdffffffffe7fcffffffe7edfffbfdfbefffffeffbffffff733ffffed9effefffdf75f9fffdffbbf5bfffffbff7ff7ffccfffbfffb7ffff9efafffbfdfffffdbffdbfffdfffbb7ffffeffffffd77fffbfbfcfdffffffbffffffbfffdb3fdfffff7ff7deffbffdfbfbfdebffcfd7f7fbbffffff3fffffffdffedffffb2ff7ffffffffffffffffffffffbdfffdfffffdf7feffd7e7dfffff9ffaff7f7fffb79fbfeffffbffdfffbfffbfffffdfe7ffb7fdffffffffbffedfbffffffbfffbfbdfffefdb7fffffffffef9febffedfffefffff7f7f9d7ffdfe7fdfffefff173fb7ffffffffeffbfcffdfffffffcefdf7fdfbff5ffffeeffff7ffffffffdfeffefffeffe7fffffeffffffefbffffdbfdffffcffff7fffdfffffffffeffeefff377ffffefffffdffdffeffde7fe777e78fffefbffffdffdf7fefb7ffbf7dff7ffefffffcffef7cfff7fffffeffff76fffffffefdfffbffdfdfd6fbfbbffeddffed7ef7bbffffdff7ffffebfff7feffffffdfffffffffff7bfffeffb7fdffffddfbffffdffefbf7fe7ffffffffffffffeffff7df6fe7fdfff7ff5fffffffffa5ffffffff7ffffffefffffdbbf9ffdfefff7fffffd2fdfbffdfafbdefb7fffbfffffe7ffffbff3df7ffebfefffffffefdbff7ffffbc75fffebff57ffeffffdf7f6dff7ffff7ffdfffffffbfffff9fffefffef97ffbfffffbbffbbebfffff7ffddf77feffffffdbfefffffdf7f9ff7dbffffbbfff7fbfe7fbffffff7efeffffbeb7fcfce6fedbedf97fdee7ffffffff67bffffffdfffffbfefffff7fffff6fff7ffbfdeff7bf73ffffffdcffffff3b76fffeffb7f5fffdffffffffddfffffdffeff7ffeff6fff3fffbfeffffffb7fffdf7fefffffbfffffddeff4ffaffddbfeff9ff5ffbffffff7feffffffdbff7fdbffeffff7fffffffffff7fff7fefb3fbfdff7ffbffffdffedfff9fbddd7efdffeedfbfefdbefbfebfffffffde7fffffffb7ffb3ffffffefffffffffffef7ffefffbffefdfefffff6f7dbff7fdffff7bdfbffbeffffffedfff7ff7fffffffbfffbf77ff7dffffffff7ffffffffff9fbbfffffbfdffbbfffffff7ffffdbffffddffffff7fffebff7fffffffdffaef97f63fffdfffe7fcffff7de7beefffffdffff7ffbfefffffffffff7fffffefefffeffffffffffefffffeffffcfbb7efbff7ffffff7fbffedffe7fffff5ffbdfefffe79fbfbfdffbfff7bf7fffffefffff7dbff6fef74ffdcffcfffff7fffffffffffeff3ffffbff7fef3ffffffeffbffffefbff7ffb7ffbdfffffffff7fffdffd7fdaffffffffdeff7effffbfeffff7ffffff7dfefffcdfffdffe7efffedbbfffffff7efefbefffefbfffffffbf3eefd7ffff3ffffeff7fffeefffffffffffffffb77fbfff6ffbdeffbbb7efb9ffdfffff7bdffcbf7fedfffffffffeefffcf9ffdfffeffffefffffdbfeefffbdff9ff7dfff7fbdbafeffa7eddfbffffff79bbff7ff7fdf7b7fbfdfffffd3ffd9ff7fbffff7ed7bcfffeffffffffbffbdffefffffeff79fffffffffdfe7ffefffffffddffff7ffbffffe6fff7ffffbffdeffdffbff5dff7fbeff5fffffffef3feeffffbefffefffffefffbfefffaffdfbfefddfffffbffcdffff7d7fffffdffbffdfedffffee5f7fbfff7efdfffeffffffefbbfffffbffff7ffffffffffdfefffffee7fdffbfffeffffbfffbf7ffdfffedfef7fffbfffefbfffbbffb3bbebef7feffdffafe5fffbfffeffffffef3cfffb7ffffffe7ffffe7ebfbefffbbfecfdf7dfffffffffbeffffedfb3eedfff2ffffffddfffffdefffffffdfefa6ffdfffdffddffffffffd7fff7f7ffedffedddf7f7ffbcbfff3bf73ffffffbc3ffbf2fffff7ff7fdffdfdeefdf7fe9ff5ddfffa73ffffcfff67fffbbfbdfe6ffb7ffbf77ff7ecf7dfb7fffeffb6ffff7fff9ffdffffffbff7ffd77ffffbfffdfe97fdf7ffffeffffffffdff66ffffffffbddfbfe7ffdffffffbfdfbffffffff6fdfffddffdfccddbfffdffbdbfffbbdbffefba6fbf7fdfffffefdfb7fffbdfffffffffbfffefff7ffef7ffeffffefbfffcfbfff6ffffffbf77fffffffdeffbfffbffdf7fff9fffdfbb7ffbbeefddffeff7f7fcff3cfffe3fffff7efd37efffeffffff7fffbfcfdf7efe7efefddffefefefbfffbfedff377f7ffffffffffefbff7fbeffffeb7ffffd7ffffadffdcfaff7ffffa7bcfdeeebf77ffdffffdffbefff53eeffff7dff7fdfefff7ffaffcfbeeffb7ffffedeeeffd7ebbfbdfdfff6ff3effbfebfebfd7feffefffffbefbf7ffdeffeffbb9fffdffefffdffcffffff9f7fffbdffefbf7fffff9feffe7ffbfffdfff5ffffffffffeefdffeefffffcfffffffdffdffeeeffffdfbdfffffff7fff56ffffe77ffff9fffffff7bfbbcdbbfff77fbffbbf77fbeeefdbfefddfebffb9f7fffff77ffffdffffedf7ffffdeffffbfefff3ffefcfffff7f7ffffffffbfffffffffefffff7df6fffffffffdff7fde7edffafbfbfbfef9b7ffb9effaf7bffffff9ffffffffffefffffbffff6fbffff6fff76ffbbffff7fffd7bffcdeeffedf77ffffffde7a7ffff7feffffffffff7ffefff7bff7dffffefbf3efddf7fdffff7cdfeefffcfff7ffffdffbffdff7bfdff7ffffff7fb77fffffff7f3fefffeffff7feffbdffdfbfffefff7fefeff7fdf7fefffffff7bfffdf3fffdfffffdfeffff72efbfefffffdfffffbefff6ffffeefffef7effff7fbfffeeeffdff9ffffd77ffffef7eddfbefff3ff7fffffe7befdbfbfeff77ffff9ffcfff6fdfffffffdffffb5fff7ffaefebf5ffbfffffb7f5dffbfffbfcfffdfffff3ff9eff7fffdf7fffbffeff3fffdff6ffffff9b79fffffb6fdffefffffffffff7efffefeefefff9fffeffffffdbffffff7fffbfeedfffeffbfffdffdfffc73dfffbffcffef7dfff4dfffefbfffffdff9fffff3ffffdfffff7fffdfdddefffbffffffffb6fefffffff7feffbb7ddfbb6fffff5fffffeff7ffffff7dffff77ffb6eeffffee67f77dd9ff5ffbfeffffffdffffffffb7bffffefcfefffbfbfeffffffffffd5df7ff5fef7fffffeeff7ffbbbffeefaf7fefffffbee6dfffffdff7fffffffdffbfddfffff7bf7ffffffffff7feffeffef3ff7fdf78ffdefffffbfffffff7ffffffffffffff7ff5bfbf7fbfffffbfffdfb37dcbff7fdf7effffffedfbeffffffffdffdeedf77fff7fddffe3fffbfeeff7fdfff6ffffbf7fefbefffe7feefffffbdb6ffdbfdffd7efdcffeffbbffdffffefff3bffbffffffffffffffedfff6dffbdffdfff7f9f779ffadfdff3b5ffffadfffeffff7effffffffbff7dddfffbff77fdbfeebfeffffff7fefbdefdbf6fff3ffefffd77bffbfffeff5fffffefff7deffefffeffffff7fffffe7febff77fbffbfffefeefffeefddffef7ffdfffffffffbefbbffbffff7f7bfbffdffefdffbfffdff7ffdf77fbf9ef9dfbfffff7ffffff7bfffbffbfb7ffffefffdfdc7fff7ffbffdffeffffbfffdffe6efffabffffffdfff67dbffffbeefffdebbdefffeffff7ffeffefffffffffd7fdffeeffff7ffbffff9fffff3ffbef3f7ffffbdfffff7ff3ff7fff7ffffebfdffff76cffeffdfffd7fdf7ffffbefffffeeff7feff5fffbff3fffff7fefff7fff7ffffffffffbfffffffff7fffffffffddd77fffbfffdffeeddffeeff9ffffe7ffffdbf77ffb7ffeffffeefffefdf77dfffbffffb6ffffffbfffffedfefff7f7bff7bfffffbffffff7fffffffffbfffffffff7b6ffeb5effffffefbdffdcff2fff7f7dff6efffb7efb5ffffff77ffdfbdfffe77effff7fefffbfbd7bff73ffffffffffdbedfffff5ff9ffdbdf7fffffefff7efd5fffffddffffffffffffbeffd77fdbfffffefeff7bffdff7effff7fffff7fefb67ffffdffffffbfffbefffff6fd7ffffdffcefffeffffcefdefdbfffffefffbfffbf5fffffffffff7bffbfeffff77fdfe7fffffff7fbffdbffffeff7fffdffbbffa67fdfdfffdffbef9feedffffff7fbbff7be6fdf37efff7ffffbbffdffedfaffffffffffff7fffff7fffddfefff7ff8ff6ffffff6bfbbbf7ff7fcfffffffff2fdff6ffffdfefeff7fd9ffffffffebffbfecbff7feffeffff7ffefff6fffffffecfffffd3f5fbffffeffefbfdfdfffefdffbcfffff75dfbdfffffefefffffffffe7ffffe4fffddd7fff7ffbfcffbe7dfffbffffff7ffff6fffa7ffffbf7effbb7efbfffbf7ffffdffff7fedfbffbffeff7fdfffffffff7ffbbfdffb7f7fffbffdbffdfdfffdbff7ebeffffdfffffeffffefff75dfbbe7ffff7dffffbfffbffbffbffdbfeefdfb77fffffeffbfffcfffffcffefbfdfffffff7f9bfeffffffff7ff7fdfeffffffdff7dfebffffffdf6fffffefffffffddfffff7f7dfbbdfeffff39dbfbfe7fff7fffffdf9bf77fbdfe7dfb2cf7ffbbfffefffeff77fff7fdfff77eebfcdfb6fed73ffbffffffff6fff7ffffb7e7ffbfbfbfffffdfffffdbffeff778dbff7fcefffff7fbfdffffffffffedffbff5cff3df7ff7defffdfbf17ffffefffffffdfdfeef7feffffffffbf7feffffdffffeffffffffefef7f7ffffffffcf7ff7fef5eff3e77ffff77dfbfcfffbdfbdbebff57ffdbdfffffff6ffbfbdfdfefddff3efdffbcffffffffbfffff7fffbd9ffcdfffffdfffcdbfffbffbffdf7fefffffeffdffeffbf7efbf35cd7eeffdbbfffdff7e7fffff9effffdef7fdffdffefbf7fbbffdfffff5efffffff7fffbbfbfffddffdfffdffaffbdefeffdbfffffef7fefbdfffdbdffffffdbfefdfffffff1bfdfffafffbfffffbfeffff7feffffeefbff7ffffdffffffef7bffedffeffff77bfaff77d7efffebdff7bffffffbfedbf6effffffffffeffdf7fffffffffffff7fffffffffffff7effff7cffffed4bfdffffe7bfdfffffbfbff7fdbfeffff7dffbdfffffeeedfefdffbdffff6ffffbfbdf7ffe7ff7fffffe7fff7edfbfefefa7e7ffffffbdefebfbdfffffffffbffbffbffceff3bfffffedefff7ff7beffddfeefffffffb7eeffabebffff7fef7d7fffffdffdf7ff7fdfffffeffbfff9ff3fffffffffff5fedff7e7ddafdffffffffffffbfffefdfffffff7f7dffffffffffffffeffff3fffffffdf7ffdfffffff867fcbffdffefbfffdfffdffeefd3ebdffffffffbffffffdfe1ff5fff7ffdffffffff5ffbbfbfffff7ffffffffff77ffffcdfbfffdffbffbbffdff7fe7fffffefff77dfffffdfffeff9ffffff9effbffefbff7fff9dffffffcffbefbfffbff9ff6fefff7ffeffbfff77ffffff7fffffffdffbffbfeeefb7fffeffeffdfffff3fff4ffbee5bfffdffd77fdfbffbde7feffffffd77eeffe7fcffcf7ffffffffbffdddbfffffbfebdfffdb7be7defffcfbf6fedbbffff7ffffdfffefffefffffffffffdfffbfeddbbdfffffbdfbfbecfafeff7b7fc75f7fffbb7b7ff7dff7e7fffffe7f8bfffffcffffff8dfb77fffbbeffff7ef7fe37fffeff7ffbefddffffbff7fffbffdffafbcffbfffefeeedbbffffff7dff7bfffff7effdfeff9bfff7fffbf3fff7fffeeebffffffdf7ffffefffbfe4dffff7bd7fffdffefff3bffdffefeffe6ffefbf77fb7755f6f7fffe7ffdffeffdefeffff7ffdffeffe7b7ff7fe6effffff9ffffffff7ffbfeffff7fd7fffbff7ffcffb7b5fffffffff7dffffffffbefffffeff9f5dff7ff7bffbfee3f7fdbfbf7effffffff77dff97ffef7fff9fffffffffdfffffddffffddf555ff7eefbf7bffbdebffbfffbfffffffdf7efbfeffefffbfbbb7ffffeefffefff73f7ffff7fdbffedffffddfffffddfeeef7d7fddff6ffeffef7fbefefffb7f9dfdffbbf73fffae79ffeeff7fbffbffffff7ffffef7ff77fdfff7befff7fdffefdffffffffbf7bfffdfffff5ffdfffffbfe7fff7fffbdf3fffffffffffffdffffd3fffffeffffbeffdfff6ffffffeffdfffdf77fbff7ffd3df7ffbfeaffe7befdffffaffceff77faffbffbfbbdefbfbfffffefffff9ffdf75fefffbefffdffdf37dfffffffffff7ffb7efbeffcf7ff7ffdf8efffffff7fffdfeeffffb7e3df6fff7fffbcffe7fdf7febbfffdfffeffdfbdefdfffffffb79dfbeffbfffffffefbef3effdb7dffdf77fff7fefffeff7ffeffbffffffffffb7ffffff77f7ffffefbfffff797effbefdf77f5bf7ffcfffffefffd3cdffefbfbffdffe7ffaff7ffdffdfffff7ebfffdffbfffffffedff7ffbffbfffbfeceff7eff9ffffffdf7feffeffffffeffc7dffff7fddff7ff3feffef3fff973dfffce77bbffefdff77ff72fbfdfffdfffefffffdfefff7fbf7fcff6feefff7ffdfffde7fe7bdbfffffffffeb3fb9ffffeffeffedddff9fffdfffdff7fdf6f3ffbaff9fff6fbf7edfb7effbf7ffffbffde7fc6fffffefff77dffffdfff7ff7bfffffffffefeb7ffdf7ffffb7ebffecffffeff7f7eeffb7ffbffffffbfccffffefffdffffffff79ffdfde3eeff67fffdeffffb77dfffbfffff77f7fff77fffeffffffeffaffffffeffbffafeff77fd7bfff7f37ef7f7edfeff57ffffdf9fffdffbfe7fbffeff77fffffffffffffffdfffdffbffffffbfdfff6debfffbfffddffeffdfffefde7fdfbbffff7ffeff7fffbffffefffefdfff9ff7ffefffbfffffeedfbff5fff7fffdf7ffffffbddfdffffffffdfeeffdfffffffffcffbfbfffbbebde67ebfbfffffeeffbfffff7feeff37fdfebdffffefef9bfedbfefbfffbffdefd7f7fffbffbfffffffff3dbfffbfef9ffb7fe5f7ffff7fe7fefbfffff7fffffeffbfffffbbf7dfeeffbfffef79f9ffff76ffffbff7fefffffbefff7dd7bdf7ff9ffffdf7f7ffffbdffbb6ffbfbfffeffeffffffffffffbff7bffffffffffdd7ffffffff6ffdf7ffffaffeffffddff77fffffbffd5fe5ff7f5ffff7ffffffffffeddb9ffefffabfcfffeffefeeffd7feffefffdfffffbff59dff9ff7ffeeb7ffffff3ffede7fcfbbf7fffffffffffffbdefffffeff9fffcffe7fbbf3fefbfffe7bd6ff9fffffefffdfbffe7fffefbbafffedf77dfffd9ff7ffdfffefdfff6fdff74effbf6ffff77bbffbfffff6ff527edbbe7f7f3ff3df7dffdfffebb7ffeffb67ffffcdfffff5efbfffdffffdf6f7fffbeff7ffffdfff7ffffcfbfbffcdfbffdffedbffffffff3e7ff773ff3fff66fbfe3ff77fffbffeebfffddf7cfffeffffffefddbfedf9f6f7ffffffffffffbf7fbf3fffeedfffffb7ffff5fffeffffffffeff7e7fffffefdbf7ffbffdfafff6fdbfffdffffffffbefffffffffff7fffffcffff7efffeffdffefbfbbfff7feffffffffe5f3ffbf7fdd9bffffbff7ffbe76ffbfffffbdfffffffbb3bffbffffdffb77dbfffff6efe77bdfdff7ffd9ffffff7dffff7fffbf75ff5fff7fffffffbffffffbffffffeffffbffbfdfffff6fffffe7fbafffffffdfffdbedbffffffbdfffffbffbfedfdffee7f7bfffffefff77cfffffcdffb7efbffdfdffdfffdffbffffffffff7ecbfc7dd7ffffbfffff7fefbeffeffdf7efffb7fffffff79fffffbff7fefbffdfbffdfffffdfdffdd9f7ffffef7feffe7fd2ffeff1ffcffffffff77cdd76ff7ff3fdbfffef7efeff7ffefbfbffcffefdfffffff7f7effacffffbfdf7fffffffffbfffdff3ffffdddffffffefffebfddffeffeffefffedfefffffffbfffffff5dff9ffbfb7effeb7ffffff7fbf7cf5ffb7fffaefff6ffcfff7fee7ffffffebffbb7fffbbefffffef7dbf1ffffffffffffefd7fffb7eeffdd7cfffffffff6ffdffe7f7dfdfffeeffdbfff7bfffcebfffffbfdffffeffffcfbdffbffdfbfffdffffff7f7effeeffef973fffffdfbf77fffaffffff6ffff7ffff8efdef7affbf77dffffffffbeefffffffffffdfffffffff7ffbeffed7ffffbffdcdf7f7dfffffffd7fefffffffeffffff3fdd7bbffff6ffffcbffdffefdb7757ffffcdffdeffdf77ffdfffffb97f7ffeffffebbffdbffff3ffffbedffefeffffbf7d9f7ffbfffee7fffffffffddbdfffdfff7fffbffffffefefb7ffffffffffefffd7fefffffffdffffbffbffffffffffef67ffb9ffffeffffef7f76ffeffe7fff7777fbf7eeffbf7ddfff7dfbffffdeffefffeefff7dffffffefbbedffd6fefe7bfffbfc7ffffa7fff7ffffffffffffffffffffbbffffdf6ffffffdf9bfb7ff7edfbffdfd3fffffffefffd7feffbbffffbdfddfbffbfcfffffffff9ffbfcffff96f7fffffb6efbffffdb9fe7ff6dfbbbffdfff4fdfc73fef3effbfffffddfddfbbe7fdf3ffeffffffdfeffffaeffdffbdffbf6ffffefbfb7feefff79fffadceffef7fdbfddffeffff7fff7fffff36ffbbbfffbfffebefbff9fb7fffbefffffffe7ffbfffbfffbdffeffbfffffbbffffffbffffffefbffedfeffffffbff7bffdfffbfffff7ecfdde7fbffffdaff7edfb7ffffffffbfffdfffff9bf386fdfffddbfefffb7cefffffeffdfffdfbed9ffffffbff6fffbefff7ffffefeefdf7ffbdffedffefb5fffeeffb7fffffff3efffefffff5fbcfdedfb5b7fbbfdfbffe7fff3fffffffebffeffffff77ffedffbefff7fbf73f7fefbf7ffaffeffefffffffffbfffcffbffffffbfffffbee7be7ffffff6ff3ffcf9f7fdbff7ffdf7cdfd77fd7fbeffffbaffff7fff3df7fbf7ffdbffffd7feffff3fd9dffefffff7dbdbfffffffcfdfff5ff7e6fbbffdfdeeffbfbfffdffefffbffffefff7feb5ffbfeffaf7f77ffbbedfeffeffffffd9ffeffff7fbffdfdfffbbfb7fbedefeeffffbfeffeffffff7dbfffffff67fdb77dfeff7efffffdfff7fffb7dffdffffffbef5ff7fff3feffebffefffffff7ffffdffeef7b7dffff7faf7fffffbfffdfeffddf7fffbffefd7ffffdf7feffe3bfffffffdffffff7bfbb9ffffffffffdff76ffbfe9fbffefbeffffbbfffdf6ff5ff7ffffbf7fbffe7ffeedffffbffffffffffffffffffddffe6ffbfbffffffeffeff95fffdbfffffffbe6dbfdffffff79dffeedbfffefffefdaf7f7fff7eefefefdff7dffdffffdffffffffeffbfe7ffffd7fffef77ff7beffffffffedfbdfffceffef5ffbfefff6f7fffeffdfff7ff77ffd9ff7dfffdfdba7ffffebfffffffff7ffeffbffddbbffffff7cbb9ffdeffffdfbfdffffffffdbfeffffffefffffbbfefefb7fcdfbfefdff3fffff3ddbffffbffeffddb7edff7ffffbdeffff7ffff3ffbffffffffffffffffffffef9ffeeff7fffdfedfdbfffdf9fe7fffbedc7ef3fffffffffffff9effffdfffdfff6ffffffdefbd7fdf3ffffffdf79fffdf7fff3bf47fffff7fffffdffefeffffffffffeefdfff7ffbffdff8fffbf7edf96efffffffffbfdffffffddfdfffffffffbffff9bfdffffffffdffffeeffdfadfffff7fff9b3fffbefbdfffefdeffeffff7ff59fff7ffffdfdeffffff67effffdfdfffffffffffdbfef57effffbf7ffe3ff7bf3ffddffff7ffffffbefffff77fffffddffffffbfff7ffdffffbbefffeffffffff7fff7ffb7fafdffff7fffffbffffffffffff7ffadff7effffbffdf7efff77f9ffdfffffffffffffdfbf7f75ffffcbffefff7ffffb7ffffffffdfbfdfb7ffdfdaffcfff7ffbe7bfffffffffbff7defdff7baffdffd7ffffddf7befbdffeffbf7fedf7ffffabfffffffffd7ff9fffeffffffefff7eddffe7ffffbffbbfddfeffd7ff3ffd97efdeffffffdffdfbf7efffeffdffffff5ff7fdffefdffffff7bfffdf7eefffffe7fc6febff6cfff7ffffffffbff6fdfefddffffbdff7fffbbf3dfbf5ebff3febff7ffffefff7ffecff7f6dffa67fffff7fffffdfbfffd7effefbf7fdfffefbb5ffefff7fffbfffff3bfffddebfffffffbefffffffafffbf7dfffffffffffffdfffdf7fefffffffffefdff7fffbfffbefffffe79d57dfffdfffff9ffbfff9fffdf7ffecff76effffadeffefdf7bfedffffdf7f3fffffffeff7cefbeefecebefffbfeffdffeffffffffbf7fffb6fffbdef7dbffffbfeffdffef7ffffeffb3fdf77cef9ffddfffffddfdffffe7f7fdda7dfffffffffffffffffef7ffffffffffffbdfbffffbffffffffffdfe7fdbfefffdffffbebfffbfebfdfbff7db7ffbfff7efffffbfbbfedf7abdffeff9ffbeff9dfcdf9fffdff7fffbdeffefffffb7fffdff7fff7befffffafffdf7ffdbffd7ffffbffffffdb67d9fbdffffbdfdbbfffff7ff7befffefffffbffefbffffeffeffbfffedf8eff7ffff7fdffefb9febfdbffcffffff5ffbffebf7fffb7fff9fffebffffbfffff5dfffefbffffcff7ffdfffff8efdffbbfffbff7ffffefffffff7ff77efff7ffcf7dffffffeff77edfffefffdf8effbffbfffffade7fffbb7ffff7afff67ffebffebfb7fefffffcffff7fdfbbedeffeffff7ffff76f7d7ff7fffffdfff7dfbffdcbfff7bf7fedfffffefb7fefffffeefb77ffffdffffbfffdffbcdffff1f337ffeffeeefbfbdfffefbff77effffffff6cfdfeffff9dffdf7fffffffcffbfefcffedfffffaffb7e7fdf7feffbffffffa7fef3ddfffffcf7ffffbfbcffbffedfbbef7fff7fff3ffffffeffff3bffff77df7ae7febffffff7fffdfbbbdfbf6fdb7fffbfffdf7fbffbf77dffefdfff7bfffffdff7ffabfbfffffe73ff3f7ffeffffffbbfdfff7fcefffffdffffffeff7fffff6effb7fdbeffeff7fffffffe9ffedfffebebaffffffffbfbfeffffffffffb7dfffefffffeffbbffdefbef7bf77dfffffffffedffe7ff7ffffffffeefde37ffffffdff9efffbfeffbffffdffffffff6cfffffffffff7ff3ffd7ffffffffffff77fffeefffff8fffefbffdf6fffbbdfbbef3fffffffffbeffde7bbfbfeffffbfefbbffffffefffffedfdfedffff7ffdffffbbf7ffffdfd9feefffff7dff9fffbdf7ff7bffefbfff7ff7befffffffffffffcff77def77ef7ef7f7bf7ffff7efffff7ffffebfffff7f7f6dffbfff7ffbffffaefde7bffffefbdfdf7fddbffff7f77fffff4dfb7fffff69ffbbffddffcffffffe7ff7fedbfaf9bffdffbf3fefff2ffffefdfffeebeffff9bbf6efdffbfffffedd7fddf37f79fffefff77ffbfbffff7f6fddff5ffb6ff7ffffbdfff6ff1ff7dfffffffff7dfbfefddfffffff7fceffefff3ffdf9fffeef7fffbfdff3fff3ffff77fff3fd7ffbffedefedffffffff7deff5f7bfffffffffdf7f9efbdf3fefffedff7ffffff3edbf7efdcff67feffefddeffc7fffdccfff7ffb7ffffdffdffffffbfff7ffefebfffffffff7dfffefffbffffff7ffbffa7fffffd7ffbffffffedb7bffdfffffffffffff7ffdff7bfdbfffffbfeffffffffffeffffaffbbbfffeff67feff5fbffffef7fffddffff7fff3fffffdbfb777ffbfff7ffe7ff7dfeffffeff7ff7fc9ffffdfff4bffffffffeffffffbfdfffffffbf7fbf7effff5dfb3fcdfff7fdffaffdbffdfff7fcddfe7defdfffbffbffffef9bff7fbffff6fbbf9bdf7fefffffffffeffef7ffbfffddcffffffffddfbefffff7ffbf7bcf7fffffffdfffff7ffdfff6fdbff7fffbfffbfffefbd7fdeffdefdb76effee7cafbffffffddfbf7ebff7edffff7effff7ffbffffffbecfffeff9ffdf7ff3fefbeeddb7fffffff16fbbf7deffffffeffff7febfdffffffeffffffbffff3ffffdffe7bdfffddfdffdf767f37ffffffff9defffebffecffbffbbf7fffffffff7bffffff7ebf7effcffffffff7ff37fffefff7fffff9fff7ffefffefffc7ecbfffffe7fffdfffedbf67bfeffffffffff9bf7db7ff6fffffdff777dfffffffffeff3d7ffff7fffff7ddfffe7dcf7d7fbfffeffffff9efafdbbaeefbfffeffffebffe7ff7f7eefdf7fdbffbfdffffdf7fffddfffef7ffffffffdfbdff7abffffdff9feed76dff3ffbffbbfffff7ffd7feffe5ffffb6fdffdfffd7ffe7ffbbff7efff7ffdffff7fd7bfffddfbdffffffcfff7afebfffdff7ff5fffffdf3ffffcffdefde7fbffbedff7fbffb7f7ffeffff7efbbffe7fffff7fff7fffef77fff7ffdfffbdd7ff7dfdfeefef6eff77ffdfeff7fbf7cdff67ffffffffdfffeeb7ffff37ffffffffebfeffdfff7eff7fddfa7fefff4ff9ffbcffff7fffccffbff7efbffdffb7efffffffbbfffbdbfffddfffeeffbf5fffeffffffffffffbdfb1f7bffbffbff6fffff7fd37fffff6fffff7fafeffef7fafddffcefbf77ffbffffeffb77ffbfdffdfdfffb5fdffeffffffdffbfffffbffffb7dfffffad7df7fffff7efff7ffffffaefbfefffbfeddfe7b7f9bffdffe6e3ffbfffffefffbffdffeffeffff7fdffc7de2fafff77fdfffef7f7f9fdffffbfff7fbfbfffffbfffffbffdfcf7ffff7fffefd7ff37adffdfffdff77fdf7fff9bffdf77df9bf77ef37f9bb7fd7fffffffbf7ffdfff7ffbffcff7fe9fffdff9ffffffbfffffbfffdfffff9ff7fffffffffb7f9ffbfffbffffbffff57ef7ffffdfffefeffabfffdffeffbb73dfffffff7f7efaf7dffefffffdfef7fa6fff7f7ffcdff7edfffcbf6ffbfffeffbfffd7fefffffbb7d9ffffff7ffffbddfffffffd7f6fdffff7fffbfcff9ffefff7fbbdf6efffff3ffdddbfffeffffeeffffffbfffdfffbf6ffff7ddbffffffeffffffdfffffffffb7ffffefffdfffff7ffffff7ff7ff7dfbbfe6fdfbfcddefffffffffdfbfffff7fffbdffffffffddfbbcfff7fffffd7fdffffffffdfffbffffff7fffee7df7ffffffbdefffffcffffffbdfffffff7fdffcffffffefbfffdffffffbef6ffbf6ffdfffefbaf7ff7fffddfffffffffdffffcfdff6ffffe7ffedffffe7efdfffffffff7fbe3fddb67ffdfefffff3efdfff7ffbf7ffdfdef7dffddfffffbfeb5feffbfefffe3dd7dcefffbfffffffdfffef7ff3ffffd7ffffbfffbbffffffffdffdffffff7ef9ff7ff7efffff33dcffffffff2fff7ffffbffffdf34ffff7f7fffbffbffdfbb6efffbd7fefffff9bfffff7ffff7fbffff9e6ffffffbbfbf7fffffffffffffff6ffebffffb7ef9ffffefdfbeff3f7fffffff7fffffff7fefdeff7fff7ffdfbf6dfffeffbfffeff7f7dffbffbfff7fffbffffb7feefffffebfefffb7fffbeffdfffbffdffcefbffffffffbfdbffffbffd9ffbf77beffffbfbbffffffffffffdffeffe7efffffbfe7fffdfff3ffdfff77fbfffcdbfeefff3fffffefef7fffbdfbf7bff7efdbbbffeffff7feffdddf7eff77dffffffdffff7fbbffefff7ffff9ffdfeffffffd7fbfffefff7fffbf7fcffff7efbbe5feffcffffbfdffbdfffff7fdffffdff3edffffbffffffff9b7fffff6dffdeffdffeffdffe5fbeffbefbfffff7fdfff6fdfffffdffefefff77ffefdeffff7fd3fefff7ffffff7fdffffff97ffefffff6ffb7fdffafffdefdbffbbffffff7f7e7ffdbffffebbefbfffbf7e7fffdff5ffde7f9feffbdfbbffddffdbffffffffb6ffff6dfdffe7fff7ffdfcfffffff7fdfffffe3fdffbdeffdffbf7fff3ddbafffbffffbfffefeb7fffdfdfe5fffbcfffffdabfff7f7fbfffdeffffeffddbf7cf7f7fdffbcf7eeffefffff4cbfef7ffabfdffffff7fefffffedefff6fdfffffef7ffffef7dbfffcffffdff7fffffffffdffffffdfefff7bffffbffeff7dfe9ffaefd27effbffffeffc7fdb7ffffbfffff7fffbfffeeffefffb3ff5ffffffbbf7feffeffff7fbdffeffffe9ffbffdffffffffffffffffbffbffeeff7fffbfefffffeffff7dffb5ffeff76ff7fbddffff6fbffffefffffffffffdfffe7efbeffffffffbff7effffffd9ffe7fffffdf7fffdf77dbfcffdfffef7547feffffffffffbf7fffdf7fefffff9feff7fefbfffffffe6fff7fffdfff77ffd7fffffefeffffffc7ffeff7ffffe7dff7fef773fdbfff7fd736ffbdffdfffe7bfff6fbffffffbbff4dfefeeffffdff3fffefbf7ddb7bff7ff7ff73f6dbfffff7f7fefffeedff7feff7ffdfffbffdffdffdcffeff7ffdff7fffbf7ffffffebfefffdbffffffffffff7fddff7ffff7dffdefefffdff9fffffffbff7f9fffffff7fbef7fffdfffffbbfffbd7feebfefdfbfffff7feffefff9dfecfff7fffdffffffffffffbfffffbfdfffffffffffeffff9fbffe7fdf7ffbbf7fedb3fffdffdfff7effff7fefdfffffdf7fdfbbffffff7edfff3fff7cffff7feffdfdffff9ffffffbffff6ffbdfffbefdffffbffffbeffff7fffffdfdfbeeffbfffdfffeffdb7efbdff7fffbfefffffffdf7fbfffeefefb6fbdff7fffffbfffffffff7ff7fd3ffffff77fbffdbddffdfffbffffffefffffffefbfeffffffffedbfffffefff7f7ffeff5f7fffdbffddbf6ffabbfff9ff7fffff6ffffffffff7fefffddfd7f7ffeffff7ffefeffeffbfffddffffaffbdffeffcfffffbddfb6ffff3ffffefffff7ffbff5dcfffff7efffffdf7fdf7ffbffffefebbfffffeffe3fbf779fbeffbfeeaffbdfdfff7ffbffffb7dff5fdf76fff6ffa9ffdff9ff5fff7ff9fffffbfffefdfffbff3ffffff7f7ffffddf7fffbbffffbfefffff7fbf7feffffffbeffefffefef7ffffdef96ffdff9bffff7dfefbf7ffbfffffff7fbffeffefffe7ffffffffffdffffff9fffff7effbf7ddfbe6ffbf7fefffe7efdfefffbffcffffbdbbf77fffffffff3eedbf6ffdfffffffbeeff7ff7fffdfddffffffffdfff7ff7fffdffbff6defff57ffbbefffffffff6dff6fff77bf7ffffeffbffdffbfffdff7ffdbefffebfffffbf7ffdf7ffff7ffffffedff7fffffdffdfff7fffffeeffbff9ffffffbfffeffefffffdfe7ffe7fefbeffcfefefffffddfeffffbbbffdf7dfffdffffbf7feff736fdff7fff7febffffdffffe7fb3eeffb7feff9fffbfbedfdf7fdffff7fffff7fffe7f7fce5edf75fdfffbffffef7f9bfefdfffdf3fbfffffeffdf7eeffffffff7ffffffedfbfffb7fffffbefeefbf7ffff7ee7ff67ffbf6dfff3ffffff2dffefffbf7fffbcffefabffdf7bfff9fdfffbdffdff36efbbffdfdfeffdfffffbeefd7ffffefffddf9afeefffd7d9ffdffbff9d7f9fdfff3ffffbf7ddffeffe7bfffff7fffb7ffa7bfffffb7fdffeffcfffd7ff7fefff5f7dff7fffffafff7ffffffbfcffdff7fffdfdffbfffbd7fffdb7ffff97fbfffefffbf77ffdfffbffdeffb9fff7eeefffffffffbdfffffcfbbddffff77fef7fdfffffffffefcdfff6fd77ffdf9fffff3fffbfffddfff7fdf7fefdf7ffffffbdffbeffbb7fdf7cdffffeef7bfffdbfffffffffefbf76ffffe7fdffff6ffffffbef7feefff7fffdaffbffdffffffdffffffff7fff7eeebff7ffbffffffbeffb6fbefffffddffff7faffefff66ffbfffffeffff9a7f6ffffeff7bffffdffdffbeffff7ffffbef5fdbfbfbeffdf77fffffffefdf3ffffffffdfee7fff7fff3c7e9fff7ffdfffef9fffdffffff9fb7efbfefff63ffffeff7bbffffdffffffffbeffff7fefbfffffefffbffe9fffff57f7ffdbeefffdffebffffddffefbfbfeffcffffff1ff49ff7efdff3ffbfffddfbef5dfffffffef7b33fffdfff7fff97ffbbfeffb7fefbffffeffff59478efeeffaffffffdff7fdffe7dfffff7ffffff7b7fffdf7fffffffffffef7f7e9fbfffffbbfedff7fefff7fffbeffdfffff9ffbff5bf7ffef7fffbfbfebfff7dfffdfffbffdffdf7fffffffbffdffbffffef3ffdfffdddffffff97eedfd7fffff7ff9fffffdf3fffbfffefffffbffbfffffdffffffbbfff7ffffffffffcf9fe77dfb79fffffebdfcfffdbafcfdf7dfbfffa6effffddff5f3bf7ffffffeddb7ffdff3bffffa7feff7abffffffffef7fffffdafffeffbffddfbefddff97fdffffdbff7fbbfddd5fefffff8fdffffffff7bfdfffffdeffffffeffffffefbffffff3fdfffbff7f7f7ffbee7fff7fffffffd77effdcfbff7fffffffff7ff77ffbfffe7ff5ff7fbfeefbfffffbfeffffffffbfb3ff7eefdff77ffeffff7bfe7fffffdffe7feffffffffffffff7fffff7ffffedfffffbef7fe5ff5bfefffffffbeaffefffefffffebbfbfdfff7fffffedfd7ffffffefddf7fcf3efffffbfefffffff7fffffdff7ffffffff7fe5ffffff7bfffffeffdfff7fff3f7bfffffdfefff7ff73ed9bfdfbfffffdfdfeffffffffbbdffffedfdfffdff2efffffffbdbefff6fffeff65dffffffefbfcfdfff7ffdffdfdfefeff7fdfb2ff97ffff7fbefdfb6eefefffffff7feffff7ff7ffdfff7ffbff779f7fef7bfbeefbe7fffffffdbffefffffffffdeffffefffdfeeddf7fdbffffff1ff6ffffeffffffdffffbfbffffffffeffffffff7fefdfffffdbfffffe7effbbffffbff7feb7dedff77efffffbfffffffb7ddffffffdfff77bffffff6fffff7ffdbfffddfb7ffff3fe7fffffeff6eddff7fffd7beffdffffffffbfffeefbff7dfb7dffffffffb77f9db7efbff59ffff77fefbfeffb7ffeffffef7ffddffffdffbfffcff9efdeffffb9fefffb7ffbbfffebfefffdbfffffefdffbffdfffffffeefdffffffffff7ddbffffffe7dff9befdff7feffe7fffffffdffbfffff3fbfffdfffeffffceffffeffbbfffffbdfffff7dffefeff7fff7dffe7e7fffbfffdffef3ff7fffedefffffefffeefdfffff7bfffefbffeffffff3feffff37fffbffff5ffffffbfe7efefff7fffffffefffffffffefffdfeff7fdfbefa7fd1fffbf79ff7fe7fffffffffdfefffbbbffdde7ffffffffdbf77ffffefffffeeff776ffffffffffffffffedfffedfdfb3ffbfffffbff6dffffdefdffffff7ffbdffff7fffdffefebfe7fff9dfafff7fddf377dfffff7f7b7efffe7fffff7bfbf7dfd77efffbfffffeffff9f5fffffdfffd3ffbffbdfbffdbfbffcfefffefba6ffff7fffffffddfcfefffeffffffdeffffffdffffbfffbff3fffbffffe3ff7fecff6ffefffffdbffd77ff77ff3eff9f7e9fb9ff3bffefdff7effbdefddf7b6f9fe7fffff7ffffffbddf7ffffffffbfecfb7f7fffd5f9fffeef9bf3ddb7feffffffdffffef7ffbbaffeffefe7fffdbcffbffffffffddfe7f9f7ffffddfedf7f7fdffeffbff7bf73ffcfd7feeffff7fdbfef6f7fff1fffffffff7febffdfbfffffffffdfffeff7e7fbfbdffdef7f7ffffffdfdf7fffffbfff7fdbfff7defbfffffffdfffffdfefdffff7fefbfff7df7ffdfffffffffffff7fdffffffffff7ffffefffbffdffcfffffffff7ffffffffe7ffdefffffff5bfffff7fff3fff7cffffffff3ffbfe7fcfffe6fffdfffd7ffeffbfbffff7fffbfeffbfffeffffe8fff7feffef7f7ff7fdfeffb7ffffdbfee7bf7ffff9fffffbfffbffffbffff7fffffffffbffbffffdfffdfff7fed3ffffdfffffcbfecdffffff7bfbfd7ffeff7fffffffffbf7ffbfffd5cfefbfffffffbffffffffffbf7f8d7fffffb7ffdbeffe7fffffffffff7fffffffefffbff79bf78fff7effe33feffeffeffe7ffdfffcfdbfdffff5fdffd7fffbffdffffff77ffff9fffeff7fffffffedfef6dffbe5fe7ffffffffbfdbffef7ffffff7fffdf7fdff6ffddffbfffbfeffdfdfff76feffbe67ffffdfff7ffffd3ffbb76f79feedffef7dfff7fffffdffddeffff4fefffeddefff7fffbf7ffeffdf7fe3f9fffbf73f7fff97deeffeffdefefdbffa5ff3b35dfffffffffcbfffeefff7efffefffffaeffffffffffff7ff7ff8fffffdff7fffffebff7dffbff6dfe7fff3e7ffeff7fff7feffffffcfff77ffffefdffbffff7ffdf7bdfdffffffdbbfbff777fffffeefff7bffd7ed9c6fffffeffcfb6fedff7fffffffefbf7ffffffffeffffefffcff73ff7ff7ffffffffeffdff3f7dfffeefd7fdafbfe7cfbfffbdefbfffff7ffffdffff77ffffffdf7ff7ffffffffff7dfb3bffffffffff7ffdbfffff7ffffffffffffef7ffffff7ffffe77fefdffffeffffdff3feffffddfffffdffffffeffdd7befebfeff7fbfbedbfff7ffffffbfff6efffffbf7bfffff7eefffeffdfbf7ff6f75fbf6edfbf4fddffffffe7fdffbffefffff7fbb7fffffffff5ffefff77ebfb7dbeffdffdffffffefffdfeffffffdbfffffafffffff7f5fffffbbffddfffe7ffdf9edff7fffb7fffe7fefdf3f7fbb7dfdfffffffffcf9bff6bffffffdf7ffa3f6ffbffffbfff7feff7fefffd7ffd7fcdff6ffffffffefff5ffb77fffefffbfe7febffffffffffff7fffdff77fffeff9bffffffefffff9ffcffdfb772ffffb6fdd37dcffffd6fffffffff5cf73fffffffffff6fed7edfff7efffdbfdffffffcfffffffbf7df9afeefffdfffd7effbf7fbff7fdeffff77fbffdffff7ffffeedd86fdffbcffffffdff77fdd7fbfeffefffbff7bfefffdfffbfffbf6edffcffffffffff67effb7ffdfeedfbfffdfffeffbf7dffbfdf7ffffffbf5dffffdeffffff7bafdeffbcffffef7fffffffbffffcffdffbbfdfffffe6fffdfddfe4d7fffeffffffffeeffffbefdf7fffffb7fffffffdffffffbfffffffeffdfccff5fffddf7f7bff5ff3fffffd7ffffefffcfbefffffffffffbeeffeffffff7feff7efffffffffdef7fbbfff5d7fffceffffffff6fcffff3b7ffffffbfdfbe6f5bfeddffeffbff5fffefdfd7f7ff9fffdfffffbf9fff7fbfeffbfa7fffefffdbfbddbfeeffd77bfff7feffffffffffed7ff3ffbfefbbf7ef1ff5fffbf66fff776dfffffffff7fbfffcfdffffbfff7fffeefdbffffffbfffffafffdfffffbffffef77bfffff5bfafffffffffbf7fffffdfdff76f7fffedfdfefdffbbf7be77fff3e7bfffffffffffdbfefffffcf77fbb5ffbeffbfeffffb7aef37ff3fbfffdfffffdfffcfdfffffff7bfbbffeffb7eeffeffeebffffffb7fffffffffbf7ffffefffff7fffffddfffce9fbffefbefefff7edfffffff76fffbffcc7ff77cffcffddbeffffb7feefb6fdffbfffdf7fff5ff7fb7feffffb7ffff6efdf6d7ff7ffddfffffd6f8ffbff9fffbffdf7fffffff73f3feeeffffdbfdbffffdfffffbfffff7ffffffffeffefff67fb7fffffd7d7edbeffdfd7eefff77efdffffdbfffffffaedcffffbff7fbcfffeffdfffffffbfdffffffdf7ffffffff35fffff83fff76fbffdfd7ffffddbfffffffefff67eefffeffff7fefff7effd37fddfbdfbdffbf7ffbbfffefffff3ffdd9beff77fb3ffffffefe7fbffdffffffffffefdffdffffffefffefafff76fdfbfefffff9fffffffff77f77fffffffeffffffcff7efbf7feefbfffefffff9bffffdbf77fff77f7ff7effff7fdffbfffffefffdfffeffe7fdffffffbdf7fffbfffbffeffeffdffb5f65fbffffbf7fdffffffbfffebbe7fffffeffbffffffffdffffff9fffeefffefffbfffff7fffffffbfffffffffbfdfeffffbffffffdffffbf7f7ff77fdcffafffbfffffff79fffbfffdfaedfbf79f5ffffdfbffeffeffcff7f7f7fffffe7ffbffabfbbffffa77ffffeffff73ff7dff5dffffefbffffcffffddfffffdbf6effffffeffdff9effeffbbfbfffffddff7bfffffde27fffbf7fdffffbfb5ffefff7fffff7ffff7eefdef89df7dfdfff7ffdb7fdbfff3dff7def9ffffffefffdfffcfff7bfeffefdddfef7dfffdffc7fdff3ffffffbff71f7fff7ff9dff9ffbbffdbbffffffffefbebfffff7ffdff7ddffeffbff7ffdaf7d7fffffdf7ffdbffffffdfeeffbfeffffffefff7ffffcfffefffffffffdbfff7bfffafffffffffffbfff7edfffffffdbfdffffff7f7ff9ffefffef7fdffdfbfffff7f7fefdff6feb7dcffdfffefffffdfffdfdfff7efbff77dd3dffef7b6fdf7fdffff7fffbeffd7bffd77fdfdffd7fffffbdfffff3fffbfbfff3fff7fbffffffbeffff3bfffde7ff93f7ffafff7f7f7fffbfffdcfdff7fbfcdffefffffbffbfff6def7f69dffdfffff7ffff77ff7ffffdf7ffffe7fffff7ffb4f7eff3ff9fffdfbfeffeffffefffff6ffffbffbdffff7feeffffdeef7ffffffedffff7f73dffdfbbfed9bfffffdff7ffb7fffffff7ff7fbf7bfefffffd5ff7fffbfeffbffffdffeffcffff7ffff8fbeffbfffbffbbffefbbff9ffdefffffabf3773ff7ff67ff7fcffdeff6bffff9fffeffbf7abf3dffffff7ffff3dfeffffbf77de7bfffdf3effeeffff9ff7ffffffdfefffffefffdfbffffb7feffffdeefb7fdffbfefffffffbfffffd7fefffdffefffdffbffff7ffddfffffffffdffffff6eb7ffffdffffbffffdbfef7ffffefbbaffebff3fdfffd7bf6ff77ffffdffbffbf7f7fffffdfff7ffbdfdfffd7fafe7afebbf6ffff7dffffffffeffefffeffedfcf77fff8fff7fffdffffffffffffff5ff7ffdfffbbfbbfffdfffc7ffefdff7feebffbdf38f7fff7fffdbfffffeffffffffdfff7fffbfdbffbff7ff3ffffefefffeffff6ffffffbeffffffbeffdeff7ffddffdfdbfff77fffffff7f6f777bdfbeff7cbffefff7f8ffffffbbfcffdf7fffffffcdfffed9bf3ffbfffedfb7ffff7fffde7fffffff39ffefffe6ffbffedfdff6bfffffbbff7fdffffcfdffffff7ffdfff3ff7bfebbfffdfffb7fffffddffffffbf7ffffbfcf5ffeffabffdfbf7fdff3ff9ffbfaf7fffdf7eeeffffbf9bfffffbffffbefffdffffffbfffdfcfffbff7ffffbeefbffbeffffbfffbf7ffbfdfd7ff7ff7ffdffeffffbffffdfbfffcdffedfbf7e7ffffffb7fddffef7ffffffffeceffff77bb8ffffff3ffbfeffeffcefffffffbdbfffff7ffbffbffffffdfdbfff9fd3ff9ffefff7febfff7fffbf7fff7ffffdffeffffffdf7fdfffedfdff6fcf7ffffbfe3ff1fffcffffffbb7fef3f77fffff3dfe7fffffffbffbfe7dfb7dbfbfffffdffffffddfffe7fbfbdebffffffffffffafffffff7ffbffeff7fffffbfbffff5fff7ffff7f7bdffffffff3ffd3f73effff1dff7fdfffbfffffcfff3feffbeffffef6f6dfdedfdf6fe3ff7eedfbee9fffbefffffeff77f3bf5bde6ff7fffbfefffafffffffffffe7fffffcbbffff7ff7fffff0dbbf7ffff9fb7ffbfffb7ff7ffdff5fffffffffdff5feff5fffdfffffefffefffdfbeffffffbf7ffdff7ffffbfefff7fffffdfffbff7ffbf75fff7fefbf7ffd3feeffffef7ffffffffeffbff7ff4fff9fffeebfff9fff7fdfffffdfff6ffbbffffef3fffffffffffff9efff7fdff7dfbfeffffbfff7b77ffbdfffffffffff3bfdbffefff7feff87fefff7fffff6fdcffffffdffffffff9f7fb7ebbffddf3fefbfbfefffffffffeffffffbf7dffdff7fffdefe7fffff5ffffefbffbfefffffeffffffb7dffffffffdffffdeeeeff7ffffdb7eff7f5fdfbffcffefffdffdffb7f7ffff7fffdf7dff7ffbfbfbefff7f7ffffffffffeffd3ffffb6ffbffcfdbfffedf2ffffbadffffffffdbf7dff7efffaf7ff7de7fdf7ddffbdfdf7ef7fdbfdfffff6fffffefdfefef7ff3fdfdffeef37ffdf7fcfff6f7fff7fddffdffbfb3eedfff6ffffffffeffff7effbffbdfbfffbff9fff9ffeef3ffffffbcdfffff7fbf7ffff7fffbffefff9ffff3ffff7dfeeff3fbdfbfffffff7efffff5ffffcfffbfffffffdff77fbffddffffe7f9fffefcffcef3f7fffffffdbffffd57ffffffefffffdfddffffffbfffdf77ddfff7ff9fdfdfbffeffff7dfff7ffff77ffffff3fb7ffbff6ffe3effffffaefff67fbbf6fdcffef7db3bffbf7ffff7f7fbffffffd7fddff7ffffffefffdcfffeeffdf7ffffffb7fffebbffffdffffffbffeffdbffa6fbbfbfff6effffedfffeffff7fedff6fdffff7fffffdffd6ffbbff7feffdffdffcffbdffedfb7fdfbf6dfbbf7ff7f7ffdffff7f7f7fefbffdfeffe5fbefffffffff37daffff7ddfffffffffef2fffbbffffbfffffbbfffddffee7ff7fffffcfff37efff7ffcfffaffdfff7fffebffdbfff9deff7df7fffdff6ffffffbff7bf7effffefffcffefffbffffffdfffffffffff7efdfbfcffdfffcdffffffffdf9fffdcff3fffffffeffffaffbbeffffefffdbffffffffddffffffffffffb7edffedfdbff7ff7ff7fbffdff7e7fefffe7ffffeffdbfdfff7ff59ffedffffffff6ffbebfeffdffbfffdffdff9effbfffeffff77d7fefffffeffbb7ffdffeefffffebfbffdff20ffbffbdfdfffff7ffffdfbffffffffffff4ffcfffbbbffef7fffffdffccfffeff7fffffffe7fffefffbf7ffffff7ffffedffffefdff7ffffefff7feffffffeeff7ffffeeffbeffdffbfffbffe6fdff7ffbfffdffbf7fff6ff7fffffffbfdffc7fff7efffbb3d7fbfffffbfffffffeff9b7fddffedfffffffdf7fcffff79ffffffff7fffbffffcffffddff9ffd7dffef7ffdfffff7f3ffffb77fffffffff9ffdffefffff7ffeffffffd7fffffffcfff7fcfbbf7fde7dff7ff7fff7efff7fbffbbfffffbffeff77ff7fe7ffdbffdefffdffff7ffff7efff7ffffeffebffaffffbbdffbffdff7fffbe6feffff7fff7dfffff7ffffcfdfefdef9fffff9cefff7f9ffeffedffff79ffbcffdeffffbfffdffbffbffe7ffffffff7ffbffffffffff7deffcfff6fbff75ffbdf3fffbff75fcfeeffffffdff79fd7ff5ff1ffefcceff7fffbffbbfffdbfffffdffeffff7fffbffffffdd9ebff7fff6fd73f7fffffbfff7fefffbfdfefe77fffffffcf7dffedffcffdc7fb7fffffffdfffbffbffbdffbfffff7ee7fffeffff7dfde7cfdff7fdffbefd9ffffeff7ffdffefbbffffffffedfffffbffffff77e55ffffffde3fefffffff7ffffdffffffafffbbfe7ffffdffffedffffbf7bfffeffbfffdfffe3dff7efbffffffffffbbbfeff6ffdffffffaff8ffddffffbfcffffffffffffdffafffff37dfbfbffd774fffaffbddfe7efbffeffffffeff7ffffcfefffdbfffffeeeffbfffb7bfff77effbffeffefffffffffd9fefffff7cffbdfdaffbef9ff3ffffeffff7befdeffffbdffffbfffffdfdfffff7ff7fe7ffffffffe6fcf7fbfddeddefbf7ffffffffbff3dffbeddff3eefffbffedffffffffdbfbffdfffffffffffffbffffffffddbfeeffff6fffffefffbfedffffffb7efbfb7fffdfe7ef7dfffffffffbfffffffffddf3ffffffeffffefdfffbdfff77fffbffdd5fffffffffdbff6fffff7fddffd9feefb7feffffdfffedfffaffdcfbffef7f7febfffffffff7ff7fdff7ff7fdff7f7bf9e77fcfbfefdffcfffdffedfbfffd76bfefd77fffbff7fbff4c7fe7f7bffdbff3ecf7f7bffdfeefeb7ffdfbffd7fffffdfffffbfffdbf7dffdff6ff77e7ffffdf7ffbdddbfeeddfffeffbfffffffffffe7ffbfffeff57ffffffdffffefffffcfff7fffff73ffbf7ffff7effdfffffffbffbfbf7ffffffffcbfffffeeffffffffdfefef3ffdbfffffffefffbffed9ffdeffdfff9dffffbeffdbfff7afffcf7bfbeffeeffffffffffffffff3ebbfefff7ffdfffbff7dffafffbf7ffff867fffd4bfffffefffff9ffffefeffeffffeffbf7eefff9fee9bfffdfb77fbf2ed7fffffdffefffeffffffffffffefffefb9fbffffff7effff7ceffdefbff7f7ffa77cfbf7efabffffdff7bfffcfbfffffffff5fffeffeff3dfdffeffc3ff7fdfffeffbf7edfeffffffa7ffbfbfffff7df7ffffdfffffbf7f7efdfeffffebf77fffd7fffdfe9ffc7b7fffbffbffffffb7f7ff9ffbfff7ffd7bbf7fffaefbfbe7effdfffff7ffdbbfffeefb7ff9ffffffb6fbfe77f9ffeffdf7ffff7efddfbeffffffcfffffbffdffedffdff3ff7bfffff7fef7f7bff7fdfffffbf7fffbfeffff7dffeffcdffbffd7bf1ff9ffb7f9fffddffeffffffffffe7ff57feffebfeffe7fd9bffff9ff5fffffadfffef7fbfeffaff5fdfffffffffffbfeffef7effeffeffffffffffecddf73dffbfffeffffffbbbfeff7f7ff7fedbffdefbfebdfffdfffb7fd6bf6dfdbfe7fbfffeffffff777fffa5fdffffff9fbbffffeffffbfffcdfffdfffffffdfe7dfffefffb7fcf9fb7cfffdfdfffffbfffffff7ffffffdbf3ffffff7ff6bf7ffef7feff75ffdfe6feffe7fbcffeefdf7e7fbfffdffffebff7fcfffffef73efbffffef3ffedffffefffaffc3feff8677cffffeffff6fffffffffffbefffefdbf7fefeff77fbfffddd7ffffffffefdfe7ff7fffff7feffdf7ffffcdffeffffbfdfedffe7ffbfffffff9dfbf7fffb6ffffeffb7ff7fdffefcfbfffffffefff7ffffffdbdfff7ff5ffefffefec7f7ffd9ffeffb7ffffdffffff7fef3f7eddbffffdfffdfdf6efff73fff7ffeffbf7dfffedf3ff77dff7edfffec7fffffeffffddbfffbfbffffff7faaffefffffeff7fffbfb7fefbffbcfffffffbfaefbf7fffffe7bffffffffffcf7f7fddffdfffb7edfffffdbffdffbfffdfb7ffbfffffbfb76fff6ffbfb7ff7dfefffffffffefeefdaff6ffdffc7f75ff97fffffb37dfffdffdfff7fbdffdff97ffbefbf7bfefcdf7ffffd7bef7f7fffffeffbfffffff7f9ddffff9ffffffffefffbfffffffdfffefff7f6ffbfffffff37feffefffff7dfffffbffff7ffdfbdfbbfdffff5fdfffd7fff7dffffdffff7fdfffe5fdf3ffffef7dfbdffffbdffffeffefdfefffbddffdfff7ffdfddf57fef7f3bfb7feefebfe57bffffdff7febfffeddfffdfbffffbfffffbf7bbfffffdffbffffffffaf7ffffbfffffc77fffef3fbdfff7f7fffffaff9fffbffdffcfedaeffffffffffe7fffff7dfffff7fffffffffdfefff7fff7efffefffffffffdffffffffffdffdfdfffbffff76ffffffdfeffffbffeffb7fffbfffc4fb6fffff4dfe7febdbaffbffeffff77dfffffffefbfffff7ddfffdfdf77efffe75ffffbffcfdefffffffffeffffffc77dffffdffffdeffffcfffff7fbefffbdff6fc7ffbffffdf7fee7fbffedffffed7fdfffffffff3f7ffb7fefef9fffffefdff7ffbfefdfebffdfbfbffdfbfecdffff7fbfeffcfffdffffffdfffffbffffffffffcfbffbbff7dffff3fedbeefffeffffff7daffeff9f6ffffdff7fffeffffbeffb7fffffffffdffffebff7fdf7fefdffffdfb6fdf7fffffb7ffffff7fdf7ffff7ff4fffffbffeefbbffdffdfffdf7fefbdfbffdddf77fbfffffffbddfbfffdffccffaffffffeedfb7efbbffdfffdfdfff7ffbfdffbfdfe6fffbffffe7effffeffbfffffffff7ffbfffffffffdbf6ffffff57f3bffffffeebbe5ffbffff7e7ff3ffeffffffffbfffdffdffff7ffffdfffcff37ffefedefdff7effffeddf7df7ffbffffbdfffffdfdbdffffdfefbdbfef3f7effeffffffbf7ffbfffdfffffffffffdbfffffdbf7f7dfffffffff3f7fffefbff7ffffbf7effe5ff7fdfe36fdf7effffdfffdfffcff7ffbfbfff7fef7ff3f6ffff7fefffb7ddfaeed9fffaf1ffffffffffffddefffffefbfffffffdfbdfbbffdfeefffff5bfd5fbe3fefffbffffb5fffffefbfff62f5fff7febffffeff7e7bf77fffff7fb77cffbfffcf7ffeffbfefffffadfba6fffffd7fdffffdff7f7ff7effff7feff7efff7fd57fffff5ffe7dfe7f6fffff9ffe6fdff7bfffef77fbbfebff7fd6dff6ff7ffffffffdfff7bfdf9ffed7fef3ff7fefbf3fdeffffffffef7fbffdfffefd7f67ffdfffdffffffbfffefffffbffffefff77ff7fff7fffe7ffffffffe7fdfffbf9feffdff7efbb7ffffffeffffffffffffefffffcfbbeffffffffdeffffffffffff7fbbfffeffbf7fff7ff9bfefff3ffcffffeffff7ffdffeffe7fffffffffffdff7dfffffffffffff5ffffffffbf7fffedfffff3eff9bffffff77fffbf75d77fffffffffbf6fffeffddf7fffffff6ffffffffa7dcfffffddff66ffff7dff9ffeff7ffffffffffeffffbffffffffff7fcfffeffefffffffffffffef7ffbffffeffeffffffdfffee9f33febffffef7e77fffffff9feedffdefbfffffdbfffffeddffefb7ffbfdedfff67ffbffefffffdfbfffffffffff7f7fbb9fffffff7dbffddeffffffffffdffb9efbffeffffcf5ff7feffffffefffffffffcfbffffbffbffffffdfff7f9bffffffffeefbff7eff7fffd7ffff7ffeffffbfbfffbf7effffdff7dd97ffeff9fbfffffefffffefbffefff7ffbbfffdffff7bffffffff3fffffefdefbffff7fedffdefffffff5dfffeffeffbff3ffdfff7ffbfefdffffefffbff6bffffdfeef7bfffc5bbaffff7cdfffefffdfe7ffffdff7fafffbfff9ddffffffefdf9feeef3bffbd7fdffffffdff7ffbbeffefffffeff3fefbf63ff7ffffffb6f5fff7feffe7ffbfff7ffbff7ff7bffffffffffffffff7bbffffebfffff96fbffffbff9fbfffeb7dffeff7ffffffffdfddfffebffffffdbfffffff5bfb7ffdf3bffdfffeffdffedf7bff5f7ffefbfb7dffbe6ddf7fd79ffffffbffff3beffff37cfdfffdfbfeffbffffffffbfffb7ffdf6fdfffffdffffffffffffff5fffffffffd7fcfffffffffeff97ffeffeeffff77faff76ffffff1f6fdffffffdffffdfffbfffbf7ffffde7edf3ffdbf7efedbffffffbfbffffffbfffbdfffffff3fffdf76fffff7f97dff5ffffff97effabfff7fffffffb7efbbfbdffff78fff3ffbf7fff3fff7fffef7ff7fdf7fffffbeedfff7ffffeffdff7dfffffdfff7fffff7fffffffddbffffbf3fffff7fef7bffcfbffebefffffffffeff3fffdeffefb3f7fbffffbffefffbfffdfffffffffbffffeffd33fdfbeffffff7fffbbefff7fbfffb7fffffeffb7ffffbfff7bf77f5e7ffddf7e7fffbfdddfffffffebfdffe7fb77f5fbfffdefebf7fe769f77ffdff7dfffff7dedfeffff7ff7ff7fefffffffeff7ffb7ff5ffeffdbffffdfff7fd17ff9fbffefffffffffffffbef7fedffcffafff7fefffdffef7ffffdbffffffffeffdffefffffff7f7fffeeedffffffdb6fff7fb7ffffeedff7ff7fef7fdfff6ff3fffffbefaff77ffbfffff33f7ffffbffdfffff3bffbbffffeeffffbbfe7dfffeffef7fdfbef7fffffffbeffffffffdffdfffffefffbd7ffff7ffffefffdbff7ff3bee7ffeff7fff7dffbecdf6ffd6fcdfddf3effa7fffffbef7fffeffdf7fdffffbdef7fefffeeffbdffffffffffffffbfbffffffe75fffedfbbfffff3bfbdf7ffefbf3fb7fff7fff6f7ffedfffefeff57fffffe7ff7ffffffffffdfefffffddffefebfffffdffbeedbfbffdebfeff3ffffdbdfdfff77fffffffde7fdfffffdeffffdbfe9ef7bfeffdf7f9bb6eefbffffeff6ffbef3cfffbffffffffffffdfff7ffeffe7fbff9ddfaf6dffbf4f17ffffbfffffff5fffffbffff7fff7fefff6bfb9fdffbbf7fff9ffeeffbffdffffedfeebfffdfdfff7eefffbffdffefde37e7ffdffffff77fdfffefd7ffd7ffffeff79fff7f5ffbff2fdb7ff5f9ecdfbfe7ff5fefdfff5fffffffeffdfffffefffffffffffff9fffeffffeffffefbfe6fefbffbbdfffefdf7fff7ffffdefdf7f5fe5fde6fffeffffffffffff7ffff2fefbfe77ffffeedef7fffeffff7ff7ffbfedbbeffcdff77ffbffdfbffe9ff7bfdd776fdfefdf77f7fffffeffffbfdf5fffffdffebdffffff7fffff7effff7febffffdbffbf5ffffbffd6f3ffffffdff1ffbff6bffbffeefffefff7bff7fddfffffdbf3ffdbbfffffdfeeff7ff5fffdfffeffffbdf7fdb7effbf7ffb1fefffff6dfffdfef7f4ffefbeffdff4ef7bef1fffeeffbf7fffdff1ffbfffbb7fff7ffffffffffbfefff7fcfffdfeefffffdfbdff7dffff7ffffffbfff3fffefddf6efd3ffdff6fef7fffef7bfe7ddffeffdbfbfffeefefff8ffdfffffbfffdfbeffffffbfffdfffffbffffff7ffbfffddfff8ffefbeeffffdffffffaffeffffffffffcffff7efff7ffdfd37fffffdefff77dfbff77dfb7effffbb5bddeffe77ff7fffdfff6ffbf7dddfef7bfffbfcffe7eff7ffff7fd5eff7fdfffbfddffffdefbee5ffffdfffffffdffffffff9bf7efdffffff7f77fdeffe7defbfffffefff3bf79ffffffefffffffffb3fbfffdffdfffff7bffdffffffffffffdbfe7fe7feffffbfedbfffdf7ffffddbeeffffcfdbaffff77bffdbfbdff3fffffbff6df7ffff7efffefdfcffaffdfffd9e7577ffd7ffffff7f93f7efffffefbeffbbbbfffffffffbff6fdffeffbfbffcfbe6df3fffbf27fd7ff777dffaffbfffefffffdfffceffbfafffdfd9ff7fffdfffffffffffffeffff3fffffffdffff77f9fedffffffdfff7fdfffffffefdff3dffbab7ff3fffffffeeffff7ffffefffff7f7ffdfffdefffeffadfdebfefffffdffffffdff7ffdff7fff35f7fffbffffeedeffedfffffff7f7ffdf76f7fffff7df7f9fffeeffff9dffdfffffafffbfffff7fff7fffeffdf6fdf7ff7fffffffefffffffffeffffffbf7fefffffbff1ff5dfeeeffffffff7ef7fff7dfbfefffbffffddffdffff7fffffff9fff6fdf77fffbeffeeffaffbbdddb7ed7ffffff7f2f7f77ffbbfffd7fdefff3feffbffa7fffffffbbefffff5fffdffefdf7ffdfeffdfffffffbeefffffffffaffdffdffff7feb7fd7df7f7ff7f7fdffcefdeffebddff3fff3fd9ffdfffffffffb7effffffffff7fdfdfefdf7ffff9f5feefbfdfffefeefef7fffbffff9efffff3efdfff6dee7fdfffffff7bf77df7efdfbff7fbb7fdfff6fdfb6ffbdf7ffffff6fbffffffffbfff3ffbfdefcffffffbefffffff757ffffe6bff7f7ff4cff7ffbf7eff7ffffefbffffdffdffdff3ffdeffffbff5ffbbfffbf6ffbf7ffbffffffffffdff7ffdefffeffaffdfefeefff77ffdff7dffffffbffffffff7ffffeffef7fdffbfffffbef7ff3def1dfbfebfff7fffffffeffcdffff9df7fffff7fffffeffdf77dfffeefebfeffbffefffff7bffbdfdfffffff7f7bf7fbffffbffdfffbf6ffffdfffefffbfeddffdffbeffffd7ffbfff7ffffecfebdfffff7efffb7fffffeaffbfffffbffffff7ffdbbfff9efdefbbfffff7ffbf77ddfbbfeffffff99fce7ffffffff7fefffefff3fffbffffffff76f97ffffff74fddb7fdfdffdbfffff7df7ffffffdfffdfffffff7dbdeeffefdffebffdffeeffffb7fffbfedffb7fbfbffdf6e7ffffffdbfe77f7bfffffbff7fc77fcffdf7ef7f6ffffffdfbfffef77ffdfffefdfffdff1f7f6fbf7ffbfadfffbf7fffffdfbeffeff73fdf77fffff7fdffb7fafffffffb7fdfbcefbff7f7fff33dffffa5ffbfdfff37fff7ffdbffef7ffffefbeffffffdffffefffedff5ffffffefefff7bf7dfd7ffffffbf7bfefffffffffefffdf7fff7bfdfffeffdff9efffffeffbff7ff3f7b3ffbfffbfbfffffff7ebbffdfbffffffa7dd7feffff7ffffbffdffbff5dbffffffeebffffffff77effff3fffecf5fffffb7ff7fe3fdfffffffffdee9cf777bbff5fffbffadf5ffff7fd7fbbffffbefff7ffbfd7ff6fdff7ffb6ffffffff7ffffffdffff7fffbfffbfffbff7fffffefff3ffdfb6fffbfff7fffbfffbe7fffffbefffde7fb73dfffffdff5fffbfbefdffeffffdfff9ffefffff1fbdffffeff7ffbf5ffdfffffbfbfeffbfdfeffffffffffffbefbfffdefffffff9fffdfbeef7ffbfee7bfbfff7effffffffffbfdfffeffffffdbffffdfffdffbffefffffeffffe7fff3ddf7fefffbbdffbfefcbffeffdffa6ffff7fffbfdfcf7affdfbfffbbfe7fffffadffdfffffbffbffeb7f7be7bfe7dddfff7fffadfff77fffaffddffffffdffeffd7eefff7fffbfefff9feebfdfffdbefffb37ebbf3fefffffddfffffe7ffffffff6fffdffffffff3fffcff7fefdfffcffffffffbfffff3fefffdffbffdfff3ffdfffffdfffffffffd5fffeebbbbfefff3effffff1f97ffefe7bfd3df7fbf7feffaffdfffffbff7ffffffffefffffffffffffffffffeffffeeefedbfeffffcefffeffff7fffff7fffe7fffb7fef7fdffdffaffbffffff5df7cdffe7cbf7dffbff79fbbffdae7ffffef7fffffffb7ffdffbfffffffffdf7bfdffeff7fffff5ffcdffffffffffeffbf7fff7ffbfff6fbff7deffffddcffbefffffdfffffffdbdffbf7befbffdffffe77fb7ff9dffffebbeffbefffffff7ffffdfffffeffffffdefbfefffe9fdffefffff6fffff3defffefff3b7fdd7ffffbfbfff7fffffffffffffffdfffedfbfffa67ddf73fffbfe2ffb6ffdfffff7ffb7ddffefefffffb3ffffffffecbfffff5fffdffffffffedde577fffbbfefdfffff3ffffe7ff7eff77effeffff7ffffdbffdfffffcfbdfffffeff7dfffffffffbdffff7fffdffffffffebfdbff7ff7feeebfffffffff5ffffffd3ffefbff37ddfbfffffabfdffefef7f7f7fffdfffef7ffbbeffcffeffdbffffff66dfffddfdffffefbfffffebffbfe7ffbfefdfbfbf5ffffdfcdefffffffddffffffff7effffefefff5ffbffdff3cffb77cf77ffffefffffffffffbfe77ff7fcfff7efbfbfff9f7fffcf7fdffbfbf7ffefbff7fffbfef3ff3fdfffffffdbffffbdfdfff33fbff7ffe77d7bfff7dffff7ddbfffbfffefffff7bffffffdfeffffffe9fffcdbfffbfdbff6ffbffffd6fffdbff7effffdffffffffbff8fb7eff9fe5ffbfefefffffbffedffffffafffeaffeffff77ffffffefffffebfbeffbffefff3ffeffffffffffdefff7fdff7ff7dfbfffbf7bffffffde6f7fffffbefbfffbffffffffffefffffdffffef7ff76ffff5ddf7ff7bf3fffffff5f7bff7ffdfcfbf6fffbbaffff7f77bff7dffdc7ff7fffffdf6fffbfffffe7dffffffffbfff9ffeeffe7fffff4ffdbbffffdffeeff7fffffefefffedff3ffffeffefffffdffbfffbef7fdffdfffffefff9bfeffbfefdffffffdffefff77dffbfffdffffff9f7dff7efffffbeeff7efffbfffffffdffff7ffffffdd7ffbfffff9ffefef7feedfd9ffffffefff7effffff7ffbbf7fdf7fff7ff7fdffd7fff77f9d14ffbffff7afffdfffffff3fffddffeffbfffdffffffff7fdf73feffeeeffbf7ffffefeffffbff9ffcff7ff6dffbffaffefffbffffef3efd7fbffffffffffffbffff7ffff77fb7ffdff77ffff3fbffb7eff7fffffffffbff6effff6bffbfef7f7bfffbe7fdff27fffffffffffffbf7ffbdb777ffbfeffefffff7bfefdfbfefbf77fffdeebffeffcfbeffdffe7ff6ffbeffeddff7fffdbfecfffeedfd9cffffffffd7bfddbbffffffffffff7ffbffffbeffdfffffffbbfffbbfffff7ffdfbb7ffbefdffbdffdefbaffbfffffffe7fffbfedff7efffff7bfffffff3fffffffffffffffffbdffffff7ffffffdffeffff77fffdfffddfbdbbffbdefffffbf7feddff3ffffeffeff7ffff6fdfbdfebfffffffbffdfbdffffffffdfffeffffffffffb6fdf7ffdf3afffb67fffbbf7ffbafbbfedeffffffefff6ffffffefffefdb7fdffff7dffffffcffeefbffff7b3fffffffffff7fffffef7efbffdfde7fdfffbffdbfdff7e7ffbfffffb7fefbffffffbeffdfffff7bfdfffffefbfdffefefffef9efbfffff7bfffdfffffffb7ef5feffdffff7cdf3dfffff77ff7f7fdff6fffaffdfd9ff7ffbffdfff9fffff7ffbbfefdbeffbffffffeffffff7fdff7ffcfeffffff7ffffffffffbfffdfffffb76ffdfbfffbea3fbbffefff7ffddffffffffffffffffbbefeffff7bff7fdfffff7fbffffff7ffff7bff7bfffdfff7ffffffbffff7ffffeffbfffeff9fffdffffdbffffdfffffff3fffdbfdfffffffff7efdffffff7afff9dfffffffff7fafffefffffffb7bffffff777bfcff7ffa7efffffffeddf77ffffeeff7fffffd7fefffffdb7b9ffffffffff7effbffebffffffffef9d7fefd3fffadffe7fff7ef7fffbd7fd3fdf77ff7dffff7ffffcdfafedbffffffffd9ff3fffffddfefffbfbfffffd9ebf77ffffffffff9afffff2ffbffeff7bff7ed9ffe17bdffddfefef7ffffafffffeefff5bffffffffffffff8dbb7dfcf77ecebffff7ffdffff5fffef7b7fffefdf7fe7ffffdeffe6ffffdff7fffffffe7efbfffdf6ffdfdfffdfffcfddf77ffbbfeeefffffbb7cfefeff7ff7eecbf6fdfbe5fdfbff7ffbffedfbfdffffff7dffffffeffffff2fffff7eff5ffbffffbfff3ffdbfffdfffffdfffbdffffffff77fffcffdfff7fbfffefbfffaef7fffdf96ffbfffffefef7ffffffdfffbfffffefffffffdffbcf7f7fffbbfe79f7ffff7ffffff7fffbf7ff7ffffb3bfeffefedfff7fbdffd77eb73effffefdfff7fd77fdfff77fffffeffffeffffffffffff7ffffdfbfefffffeefdf3fffdffffdffdfdddffffbff5dfffeefffa7ff9fffdfbaeffffffffdfeffeb7effff7eff7ff7fbbffdfeffcffb3dfffffffcdbfffffdfd7fff7fb9bffdffdffffbffffff7edff7fffebfdffb27dfbb7ffdbef3efffffdfffff7ff9ffdffffff77ff7fffef6fbffffbd6fffffcefffb3efdf7fffffdfffeffffbbffbffefdffff7fff3fefffbefbde7fbfffdefff7ff7fffffdffffffbffeffefffffb7fddfaecdfb7bff1fdfffffb7bfffffffdf7eff9f7bfffffffffbeffffe7d7f27ffdfedeffefeffffdfbffffbfdfbfffffff7fbfffd7d7fff6fedfdfdfffffffff3fffbfffffbfe7fdffedffb7f9ff3ffffffbfffffe7bff7ffffffefefffddfffddbeffe7fcffffffddffe7e7ff9f7ffffffed7b79fdbfebffffffffbbfffffffefbf7ffeefdffffffffffefffffcfbfffeff7ffffffffffffebffffffff7fffb7ffffffbff7ffbfdbfeffaffe3ffd77ff5bfffbfdbfffaf7ebf6ffbfffeffefd7ffb7fedfffeffbffbfffffffefff973f7ff9ff7f9fbb6ffdffffffbffcfffefffe7ffff7f7fbf3fffffd7fffffb9ffff7dfeffffdfbbf9fff7dbf6ffffdfff7fffff9ff7efd7fefffbefdbffbfff7fffdffffbfefffdff6ffeffffffbfbfeff6e5ff35ffffffff9de7dbffffffbffff3bfeff77fedfff7ff9ffffffffffbfffc7ffffffffffdbffe7fbffffffeefbaff7ffffefefffeefffffef7fffffffbfb9fffcff7fffffff7fff76efffdeefff7ffbffefff7f7fff3fffff7fffff7fff3bff7fbbffddffffb7fff7ffffe7ffefffffffbdffeffff77ffffedfff73fffff7ffff6f7fffbffffffdf6bfedaffdffeffefef3effbfffffffb6dfbbefffff3fffdfe5fffffffbffdf6ef7fffffffff7fffeafbffffffedfffffbedffeffdffbfbfffd7effffbfffff7fef77fff6fff7ffffeffff7ffff7f6ffffbf77ce7ef7fdf7ffffffdf7ddff77f77ff7bf7ffffffecfbfefffdffe7feb77f1bffefefec3fffffffefffef7bff9fff5f57ff0fffbff6ff3f7fbff7dcf7ef7ffbfddbef6dfffffddffeffdf7fdfbdfecffff7ffbfbffbfffbfb3fffffeffdbffffffbdeffff7fbb37edfeff77ff7ffffdefffffcffdffffffbf7dfffff5feeeffbfe3fffbedff93bddffffff5befdfefbdefff7dfbfefffdff3ffafbeffbeebfff7dffbfffff7f7dff6ffdfdef9ffbffffffff7ff7ffdffffdff7fffffff8ff7fffd9fffffffffff7bfd9aff7f7fffffbff77ffffeeffeffffffcffbffdffffffffff7fffffeffffff9df5fffffffff7ffff575fdfeffebffe6dfbffffbdffdfffffffff6dfbffdfff3f7dffff6f5ffdffffff5ffffffdffddffe77bf7fefbfe6eff7fdfefffee7f7f7fbfbffdfff47fdffffdf2fdfff73efffffff3bbfffeffffff77cfbffdffffffffffffdfd7fdffffffdf7fefbf7f9ffdffbfff7ff9df7fffbff7fffefffde7ebffedff7fcffff76fdffbfffeffeffdf7fdffefdfffdfb7fffbfff7fefff9ff7ff6cfeffebbfefffffffbdbffffffffdf7bfffdffff7bbfbdfb3f7ffff3e7fff7ff3feefffffdfe9effffffffdffedfffffefdd6efff9ffecfdf7ff5efdff7ed7bffffff7fbdffffffffffffdf6fffffecffd7fefffeffdffcff8fffdffffffdfffffbff7ffdffe7efffffffeffffefedff7ffff7f7f7fbfbfedfeedfff79ff3ffdffbbffffe5ffb5fbfff77efdffdeffff7fffffdfff7ff7ffceff7ffffffffcffeeffff7efbfffeffffff7ff5dffffebffbff7fefffffffffdffff6ffffff9ffffdffef7fdfffefbfffaffffffdfbfefc7f7ffbffecfffff1fffdffffedffabfedfe7fdfff7ffdf7e7ffffefffdffffffd6eff7ddffeffffffbfd9ff7dfbffdfffbfffffff7ffb7fff7fff7fd3ffffffede771febff7ffff7fdfbfeffeffbffbffffffffffdff7ffbff7ffb7fcdbffdfffdf7bf7fbfffeffffff5fdfffffffff3dfffeffffff7fdff9fffff7fd3bbeddbedffbbdfbefbf6ffebfff3feffbffefbfb7dffffffbff7ff3ff3fef7fefbfb3ffeffbfddffffffffdf7dbf7edffff5bfffffbffdffbfffffffdffeff7fffdeefdfaffdfeebffdffedeffefffff7eefeffffffdffb7faf7f5fbffffeff7ffdeddfffffff7ffbffeffffffffbff7dfffffff7ffffbfee7ff7f79bfffcbfbeffbffcdfbbffbfffbfffdf7efb7efffeffc7fffff7fffffaffeffffbffffefedf7fd7fbffffffffffbfb9fbdfefdfdbfffbfbefbbffffcdfff6ff7ffbfffffeffffedfffffffffefffffffffcef9adfdfffff9ff7f7dfffdffbff7fffb77dffff9fffefff7fdeffffffff9feeefdefffbbfdeffef73ff9f78ffeedffffffffefffbffeff9bf9dfff7fffffcdffffdfffddffffcdfbbf3ffbfdfbfff3ff3ff6defbff7ffffffbdf6ffffe5ffefdeffd77f63ffdfdff7fbdbffedfbefffffffffffcedf7e7d1ffdfdbfebfafffebffffeffefbfffffefea77ffffff5cffd67fff6ffbff7fffffffffffdfb77fafbfff3ffffffff3efbfddfffbffcffbffdbfefffaff9fff7ffffff5ff7fffffbebffbf76f7fefbfdfffefd6ffeffeffeefde7ffbfcfffffeeffffffdfbffff77fdff9ffffffeffbb5fee7fffff7bfe9fffff7bedfff7f66fdeffffbfdfbeff7ffbbfffffffffffffffffe5ffff7fbffbdf7ff7fbfbfffdfbfdffffffeffa7adbb7fffdfff5ffffffb7ffddfffdfef7ffffffffff7ffffffffffffff7fffff77ffffefbdeda7fd7ffffdd7ffdffbbf7cbbff7ffffef79de9ffffe7fffb7fdff6fcf7fbbdfffeffffff6fffffffff77ffffffffbfff6f6bff7ff7fffffdffff7fffffffdffbfdff7ffffff7fffaecfdf7cfffffeffbdfffbb6ffffffffffbf6fffbffbfeffd7fff7cfbfe7fbefffffffffdffd7ffffffffbdffffdaf7ff7fffcfffeffffffbff7fd7fffff3fffffefffffffffeffee79fffcffbdfffffe7ffbbedffecefff3dfdffbcffff7dbedfff3fffffdfffdffffef7ffffffbf7edf7ffddfdffefff7fddffefefff7fffff6fdfffffff4fdebf76dfffeffbf7fcfbff7fbbbfffebef1fffffdffbeefe77fffdfea7ffb7fdbffdffbfffffffefffcfffbffbffffeffefffffdfe7dfdfff7ffdfafffee7effbffffffbdf3ff6ffb7fffbff5ffbf7ffffee77bff7ebfeeffe77dfffbffefff77bb7e7fdd7e7effbf7ffb7ffdfffff7bff7dff35fbffe7efffef3b7fffffffeefbfffffffcfffff5bffffeffffffdfffffffee7f7fffd7ffe7effff7ffffc7ddfbdffbbffddf9f6ffff79fffeffffd7ef1f7ffdbfffdf7beffbffefdffeeffffddffbf7cbffffffff5ffdbbfffdffff9fedffdf6fffbefddff2f7f7ffbffffe7ff37effbfffcfffefefbecfffeffdff7bffffbeffbffdfdfefeedffbfffbfff777fffffffebf7ffdf7fcbfff7efffbffdfffffffffefffddfefdff7bff3fffdf7fffffe3ffffffffd77fdffedfffffbffb73fdff7fffbefffdfffef77ffffbfeffffffffffe7ffbfe59ff7fffdf7eff77efbbbffdf7ffffbfffdfbffef77bf7feff76fff7d9fbffddfefff1fffbffff66ffbfffbdff7fffffffffff7ffff27ffdeffeffe7cfff9dd7fffffffffefbebffb377fbeff97fff7fffffdfd8ffcfbeffefffefffff5fbdffecf7fff9ff7dffdff7ffbbffdfeffffbf7efddfffefff5fbffffefff7fef3d7dffbffffffffbfb9fffff7fffbdfffffffffffbaffdfe7bf37fdddef7efff6fdffffffffffdfffffdfffffffb7dfff57efffffffdfffef37ffddddfe7ff77e7fffdfb6fffffbfffffafeff7e6dff3ffbffef7fff7ffaefd7e7fffffffffeffe7fffffe7ff3febfffffeffff7fcffcefcffbff7bfefff75fffbf5fffffe9efffff1fafeefeffbffbffdff77effcf7deff777ff77dffbefffffffffffffffffffffeffdff77ff77ffde7dfceffffffbfeffeffae5fdff9fffe6fff7fffbfffcffe7efff3ffb4ff7ef1ffefff7febbffbfdffbf7fffecfbbfffefdf7fbf73ffff7bffffbfdffeffdfffdffacffeff3bfbbfffdf7fb77fffffffefecfffffbfffeffbf7ffff5dffffffffdbfedbfff6f6fffeeffeb7f9fef9fffffbdd37fffefdbb7effffb7fecffcffefffbfbbfbefff7fdff7fffffffffffffaebffe7ffffffffeffffffffffffceffffdffffdfeffbfff97ffdffcffbffffffbfafffeffffff9ffffffefeffdffffffffb7fffffcdffb7fdffbeffffffeffff7ffffffbfff9ffff6fefffedfefffffffffcbfff7dfff6fff7feeffcefdffff7bfbfffffffddbf3ffbfffbe6b7dfdf3effffbffeffff7df7fffbfefdf5ffffffffeffff7fffff7e9ffbcff7ff7ff7df7bffffffbf7fff7feffffbffdfffffffdfffbfff7ffff7ffbf7fcfefeffdffcffbffc7ffd7fffeefffffe7bffffe7fefeffbfffff7fd7bfeffbffdff5dffdffbfffcffef7df36ffdfff7fffdeedff3fe7ff3ffff9eeef3ffdff86ffffdf7fbbfffbfe7afffbffbfdf6ffbf7df7f5fffcff7eebfeffeffe5ff3bffffdfed7fffffffbfffeff7dffbffbdff6ffbff9ffffffb7fbfdddf6fdff7fbbf7afeffffbfffbffdfffd77ffffeffb77fffffff9ffffffcff9bfb7effdffbf7fe6ddfffebfeffefdfe7ffffffffbfff7ff6ffdffe7dbffffbf97fdff7ffd9f7fddfffffff76ffbffdddbffffb77ffdfe7fff3f7ffffff6fefffdfffffcfffeffbf76ffbbf7dff7f7fffbeefbfffbffffffff77fdfbf7fdffff7f39fdfff7fdbefffbffffeffe7ffffaeffeff3ff3ffeffffffdfe7ffefbfefbb7ffffeffffff77eff75dfdfffef7cfedfb3cffffeffffffeffffffffeefdf7fffbb33fffff7ffffdffffffff7fff7ffb9fffdfeffdd9faffffedfffbffffffffdfffeffffff7fe7ffbff7ffffe7dff7fdddff7fdffbffdfffbefff7f9bfffeffffff7f9f6ddbfffbff7f5dffe7ff3ffbbbf7fff7feffffbeffeff7effdfffefffffbff7bff7efeff17f3bf7ddffffffffbffffbffffbefefbffffedf7ffb3fbf7fffaffdff5ff7fffffbffd7fdfeffb7ffef7ffeffffbebbff7df6ff73df7fffffffffb777f9ffc6f7ff7fbfaffdfffdffffffdfbaffbff7bfffff7debbf7ff7ffeffff7ffffcfdfbffdfffffdffefefbfffffbfffffe7defff7dffffdfbfbefffff77fff6ffdfffe7edfffafaff7f7f7cffce3fdfffffffffffddfffffbff3df7ffffffffffbf77dffbf7fffbffedeeffeff3fffffeffd3fffbf9dfefffbfff3f7fffbeffffffefffefffd3ff1ffffeeffffdfffbfedfffd7fdffbfe94ffdfebff7bffeff37ffbfffdfedff7ffbffdff6fef3ffffdfbfffdbffefbf7ffff7fff5ff7dff7ef4ff77ff9ffbfffff4b7f7fe6fe7fe9fff7ed6fefff777cfbbefffffdff5ffcffffffdf7fcf7ffffff3fffffffffffffffdffffdff7ff9fafdcedfeffdffefbdffffffff7fddfffdf7fffb35fffff7f7dffddfefff7fef7f5ffdfff7fffffdffcffd7f7ffffffdeffeff9fff9ffe7fbff7fffde7ff6fafbbbf7fffff77fffffffd77fdff5ffedffefef3f7fbdffefffff7dffd7fffffffdbfffeffffffff7bffcbffdfff7ffff7fdffff7fffefdffff797f5ff7fffefffef7fff9effdfefeffbefffffdfbff3fffdffffbbeffffffff79ffffdfefffffffffffffffb1fffffdffdfee7effb7efffffdfdf7ff95ffffffbeeffbfffbfff7fff3fff9bf7fffbffddbdfff7effdfbf777fd7fd7be77ee7dfebfbff6dffdfcf7f7fff3bbffdf7ffffdfefdfe6fdbfffed5ffdfefefffbfbdeedfdf5ffffedffeffffeefbffbeffff7ff7ffffefffbff9f7f9ffbf7dffdffddf7e7ff7f7bbffedfbffffdfffdfdffebfffffeddfefdf7ff7b9feeeff7ffaff7feddff5febbfcffbfffffdfffefff5ff27feffedfdfff7fdfbfeffffffeffbffdffbdffdff7bfff7bdffeffd5ef15fffef7dfffd9ff7fef7f7fdffffe7df7ddfffdfdfffefdfffedffbf7bf7fffbffffefff7ffffff73ef77ffffeef77effffdffcffeefefff5ef9dffffefffd9fbfeffff77ffbf7dffffff3f7feffceffffffffffffffff6fddfbfedef7f7fb7fffddf7fefffdfbdbeffdfffddbfbbff7fef7f7beefdfffff7ffffdfffffffffd7bfffdffdffdfffeefffeffffb7fffffeeffb7fbffffffbfffcfbf65ffff7ffdff7effd7fdfb77ffdfffffff7fff7f9fffff7ffdffffffffffffffeff7fffffffdffffffffff7fdffefffffeffffff5dffeeda7f5dfdfffdeffffbfbffefeffeffffbffdfffcfffffffffffffff5effffffff37efdffddffff79ffbeffdfefff7bff5feefefff7fcf7ffeaffff5fefffcfffffefffdffbfffcbfe7fddfbffdedfffffffedfbffffb7fbfdbfeffff7fffffffdfff77fdfecffff7ffffd7f9efbff7bfeec7dbefffdbef5fffffdfeef7ffbfefdff7ff397fbfffff7fffffdbfeffefffeffb7efdfaffefff7ffbfffef7ffffdfff7ffdebff3b6ffdfefffffffeffdfffffbffff3f6dfbf6ffffbffedfef7ffff6ffffff7fb7fffdffedebffdffffdcfff3fbfbfedfef7ffdffffbfbfefdff79ff6defddfb7fb9ff7fc3fffffffeffffe6efffbffabdff7fffbdfffdfffdfefffff4dffafffffb7fefffeffffe7fefdde7ed77fdfffffd7fffffbfbfdffffdffffffffefef7ff7ffffffdbff3dffffffff77f7fefbfedbfffdffeef5fffeffbffdf3fffffdffff7f73fffe7e9bf77ff3effdefbffdf9ffffeeff7fdffeffb77ffff2ffffff67f7bfdfffffbfbefefdfff76fffffbf7ffdfffeff7ff7ffefffbdefbfdbfeffe7fdb3fffffffcffedf6dffdfffffbffffffbfffeffff7f7ffdf9eeffff7f6d7ffffff7fdbfdffeffeffff7fe7ffffdbfbbf3fddb7fd1f6fff6ffcbfab6fdffbfffffffffbbbfffb7feffffffffffffff7ffffeffbfffefdff7ffff7e7bff3ffb9feefff7e7bbffffffd7effff3ffbffdf7bdbfeddfffdff7ffddfffffbf7ffbf6ffffefbfffbfefd5fefdff7fffdfffdffff6bbf7bf7ff6bfffffffdffffffffbffff7ffbf717ffffffef77effb7ffafdf7fff73ffffeff77feffeffffffffffffafffffffffffbfeff7fffff9dfddf67dfff77ffdfffffff7ff7bb7dfffeffffffeffffffffbffffbdeefdfff95bfefdafffff3bfdfcf7fefffbff7fff7ffffffff9fffeff7fefbf7ffcefe5fed7fdffffefbfffdff9fd0ff7fff77fffdffffdef7fdfdeefdf7dfffffffffff7fbffdfdffff9ffcfefeffffff7fbffdffbefdfffbff65ff5dfefaff7e7cbbffefdff7fffeeffd7ffffff7fdffb7fffffeffbf3fffbff7dfe7fdfffffffffffddb3ffdbffffffffffff3effffffffbdffafffdfffbffffbdfbfbff7feffbfcfffffffffffbcf6ffd7fffffffef7f7ffffffffdefd5ffdff7ffffffff77ff3dff6dfbb77be7bfefff7fffbfe7ffff7bffbfffffafffb77ffbfffacddfffbffdff9efeebfffeffffeeffff7bffffffef37efbbefffff7f7dffffffbfffe7ffffafffefb9f77dffbfe7fd37fbfbfff9ffeffff7f5dffffeffefffdf7ffdfff7fffffffffffffdbfffffefefff5fffbff7eebfeffffbffffffffb9fefdfb7f7fffffedff77fffefffff7fbfbffff9bbbfffffeff3bff5feffff7e7ffffdf7ffbfeeff97fef7f7fefd7fffdd7df7fdfb9ff9ffddffffffdfb6ebffbfbbffffbfafffffffffe7fd7fffdffffffdff7fbfbeffffffffffffecdbfefff7b7fffb7affb7f7bdfffcfbf2fedfeafefffffbf7ffddbfffffffffff9feeffbeff9bffdfffffff1bfeffffeffffefffbfff9fffefffffffffbbfdef7efffffffffeffedfbfefffff9f3d7ffffffebdd17fffffffffff7fffffdffcfdbffffffdffefffacfffffbffbfbffff7ffbbffffffffdfffffbffffffff7b7fff7fdff7fffffb7fefbd57eff7ddfefffefb676dabbfefffd7fffff6fdffffdffffffffefff77ffffbffef7fff7dffebffe7feffff7dffbffbdffffbfffffdfffdffffdfffffffefffffff7ffb37fffffffffffe7cfb9ffce6ffffdffdf77bf7fef3affdff7ffbf77bdffdffff77ef3ffffdffefffffffffe7fffbffffdffeffff76dfffefbffffffbfd7ffb76fbfff3fdbd7fdf6ffffbf7fef6ee73dbdf7fbbfffffff79df9fffbffd3ffff7f7fbbf7dfffde1fef7ffffffffefcffdefbffbeffff7f7ffffffe77ff7bbf6fffffffff7feddffefdffff7fbbfeffffff57e7efdf7e7ff73ffffcfff7fffffeffeffffbfdff7dffadfffffbeffffffffff6fedffe6ff3ffebfffff7ffffddbfff797fddff7fe9ffb6ffffffffbbf7fffff7efff1fdffe7ffbffeffe5fef7f7ffdffbffdf7fcbffeffff7dffdf7effffff1fffb7fbffefffffbbfddffbfd7ffdbfbffefe7fff73fdffff7cbfdffbbff6ddffffddbffffb7ffff7ffddff7def97ffdffffefeffffbffffffffeffdbb6fffffffffffeffbf7eff77ffffdfffdff7ffbff5ff7ff7ffbffffdbfffff6f7dcfffeffffefff1ffffffcfffff7dfbfffeff7ef3fdfbfdfffebebffbffff7efbf7bdcefff7fffeddefeedefbdfbff7fefef7effffefdbff3f7f377cff6e7fff7bfbffd6dfbfe7bfffeff7f7fffffddffffff37fffdbfeeff9f75dffffdfff7ff8ff76ff7fe7fbf7fefdeeeefffabfffffeffbfbfffffffeff1fbfffffffefdfeffbffdfffefff4fdff9efffffffffffdfffffffffbfffffefdff7ffbfffdffbf6fdffbefdef7effbfffffffefff77fbffffffff7e7bffefffffeff9ffefffffffffafffffffffffffdffdf7effbffdbfecefffefbffff5ddf66ffbf7ffdffff7dffffffbeffffdef79ffffebbfffffbfffefffefbffdffddef3ffffeffeffff6ffdfffb3efffffdfffffffbfffffffffffdffefffebf7f7fddffefff6fbfdfbb7fe77fefffffee7ff7fddffffdffffffbffdffbdffdffffffee7dfdfffdff7fffbeff5ff77fbffaffdfffffdffeffdbffdbfeeffff7fff9bfedfeffff9f7bfdfdf2fffbffff9feddffffffffffbfffef7ffffffdb7fffffdfffffecfffff9ffeeffdff7ff79ffffd37f77ffbf9fffffebfffbfaffe7ffefff7ffdffff79fff7ffefffffff7bfffffffebffd7ffbbfffffffff7fafffffdeffe7dffffeff7ffffbffffffbf77dbfffff9f7fffbbff9fbdff77febff7ff7fff7efffdefff7effff3ffdfb7ffffdeffd7fbffffffdffbffdfffbfffffdbfeadfdfffbfbdfffffbffffff79be7ffddfbbfdbfffefbff7ffffea7ffeffdffdffdfff7ffffffffffeefefbfeffdfecfbffffeffffffe7ffffffffbf79ffbffffd7fffdfffbfefdfefff77fbbdfffffff7cfbffffeffffff73bfffff7ffb7fffdffbffff7fdffdfffdffafffffefff7ffaffffffffffff77ffdffdfdeff77dffffffdfffffffdfddf96ffbbe7fffdfffffb7edf7fffd3ff7fff5fefffffdffffffdbfffff37fefbff7ffffffffbf7ffdffffffffffffffffffffdfbffeffe7fffbf7fdfffffff9ffefddeffffffffffffdffdffffbfeffdffbffffffdffffff9f7fffdfffeffffdfffffff7ff7efffedfeffefff6fbdfff7f7f7fffee7feffdf7fffffbff7ff2bfe7fddfcfff9f77fffffcf7ffffaffffffdbffffb7efffdffffbf5df7fffdefff7fbfbdfedfff7ffffe7ffffffffe7fdfff6eff7fbfffbfdeffff7dbfbfffbf77ffffebfde3febdfffffdfffffffebfbe6ffffe7ffcfffffefffffbfffddfbfff77fcfdf9fffff7fffff7fffbfefffffecfbf7fef7fffdfd7f7fffffdfff7fffff77ffeffbbf4ffbffbdffeffffffff6fffffcdffffff3fedfdffffffffffdff7efff6fffdfffedddfffb73fe7ff7ffedffffff3fffffbfffbec6dfb777fbf7ffd7efff7bfefffffdfff3fffdffef7bf7fffffefffffe7efbffdfffeffeffdffeaffdfffffdffffffdf7ffffffdeefefffbfffeffffe3ff7dffffbfff7feff9fffd4ffffffffe7effffefffffdfffffdffaf7ffffe6fbe7edffffdcff7ffffff7fffffffd77ffffffeff7bffffeffc7ffffbf7beffdffffffebffdbbdfffffadfff5f9ffbffdfffffffffffdf3ffddffeffffffbfffeffff7ffffefff67fe7fbfbe7fbe6ffff7ffffffffdfffff9fefeeffffffbfffddfffffff7fcbfaffdbff7fdfffdffb7efd9fffffbeefffbff79dfeffbf7febbbffffffffefddffdfffe7edff7fdc7fff77fffd9f7efffffffffdfedff7effdf3ffe7f7ffffffa5df7fffbffffffff7fff7ffbb97ffffffff9ffdffbefbdffffffdffeffd7fffffbfffffeffffee7ddffeff7fbffffb6ffffffffafffffffff5efbdf97ff6ffbffffff6feffffffffff6ff7bfffebffbf7fffff7fcffeffdff7dff9dfeeffbf7bffbff7dbfbff9bfd9efdeffff5bfddfff5dffe2ffdd7eeefffefffeffefff37fbffbfff7eddff7ffffff7fdd77edffbeeeffffeffbfffafffffbfbfdfffffff7ffffdfffefffffbfffdfdbe7ffffff6bff3feffbbfdd9ff7ffbfdfffefdffffefefbfffbf7fffffffeeffbe7bfffffffffffff77ffffffdfffeffffffdfffffdbfbb7ffbfdfffbffebbefffffffffffb7ffbeffffff5ffffafe7f7f1fffffefff77fff7fefff7ffffd7fffffffde37cffeffeffbfff9fffffefe77ffffffdffafffbfbfffdfe65ff7effffffcfbfffddffffffff7dff97ffffbdfff77efffffd7ffbfffbafbfd7ff3fff3ffffffffffcfbfef9e6ffbffff7affffff37fbffeffffffbfffdffbfbfedfffdff7bfefff7febff7ffff7ff7ffffffbbf7fdfeffffffeefdff6bbfbff7b7ffffffffeeffffff9ffbefffefbffffbdefbeffbfffeffefffb7fbffaffdffb6ffff7fffbdffcdffffbbfe3dfffeffffefffff6ff77b6fffffcfffe7fdff9dfdffb7fefffa7fffffffffffffffdff7fefbfffdffffbfff7efffdffe7fffffcdffffffffdfffffdeffff7dfbbfff7fffffbbfddff7fe3bffffdffefddff7fffeffeffffffb7f4fffeffd7fbfffbfffeff67ebffdfffff7ffffffdfeffeffbf3ffd9ffffffef7fffffffbf7effbfdffff7ff7bf3dbbbeeffdfffdffffbfffbe7df7fc7beff7ffbffeddffffffffffff87feffbfdffffedffcfe9ffdddfffffffbdffdfe3ffdffffffddfffffffbfff7fefff7ffdff7fdfe7effff7fdffffddbffbeffffbfff77edbfffffffefbfb7fffdf7fe7fed7dfffdffe7f7fffdffffffc77cfffffbfffcbfdefdfff5ffbfefffdfff7fff7effef7fefffefdaffedffffddffffbfffeffffe7fbf7dff2ffdfdfdfffffffffffdfffffffff7f6f7fedffffeffffbfffffffffff7ffdfffffff7fffffeffbf7f7fbfffddfbfff7f4dffffb7fff7ffffefff7fffefffbf7ffffffffdffe7fffeedfffff9fff7cfffff7febfefdf6f7bfffddff7ffedffffcfffffffffffef7beffffffdf3fffdffffbfbfeffd7df7ffbfd7fff7ffffecbb77fffffffdf72effdf7fbff77feffffff5ffeffffffdcfafffbf3fefeffbfffff7fbfffef5fcfbdffdfffff77fb7dfbefe7ffffffffffeffff4fdfdffffffffdddffffffff3edbffffbffffffbfeffffeffb77ff7eeffff7a7797f3fefdf6ffffbfdfffff69ffd7deffefffbbffffdfffeff77fffeeefb7ffffedffffffffffffbfffbffefebf7bbff5dfdffffffffeffffdff77fffdffcfff3fffffefffdfbf6797bfffdfffffbffffffeddefbfefffbfeeffdefdfbfdfefffd3fefffffefffffffffffffffef6fbd7effbdfff7effdf9bfeffeff76efffffff7feffbffff7ffffbfffdfffefffff7ffddff5effffdfff9f7fe77efdbbffffefff7fbff2fffbfff77e7feffddff77fddffffffffff79ffdfdfeffdf7fbcffff7ffffffdfffecffffffffb6fbff5dffdfffeffeffdb3ffffdffffff6ffdff7feffefefffffd9ff7ffb7fffff3fffddfbf7ffeffc7ff67febf5ffeffffbdfefffffffffffffffbdfcff3fdbff75ffbfe7fff77edbafbfdf7fffdfdeff9ffefffffeefff7ffdfffdffbffff777ffbff7ffbfefffffdeffdfffb3fcfddefefdfdffffffefed7fffffefceffbfffffffdffffefffff6fff7fffff3fffbfefdfffeebbf3fdf7f7ffffffdfffffdffff7fff57ffbfffbfffffdff36ebffbdfdffffbfbfdffffffdf7f7ffffbfeffff6f9fcffff7ffffffffeff3f7fffffffdfffff3ff3ffffefdff6efe7ff7dd7ddfffdffedfbfefdfdfbbbdff6fffffdffcdfd3fffbfb7ffddfeffbbefffffffffd73ffbd67fefff77fffff7fbfffdfdb7fffbfffff7fbfffffefff3ffbdffbffdfef6f77ff3ff7ffffffffffffcff767cffefffffedf7fffbeffcfffff77fbffb7ff77ffdb6dfefffffecfbffdfb7efffefbdffef7ffff7fffffffff77ffdf7dfdbfffffbff7fdffee7fffbffff7ffdbfffbfedfcffff3fff7bddf7ffffffffcfffeffdb375ffffcdfebdffffbffffdffffffff5df7ffff7fffffffefffeffbbfefddbfbffbe7ffd7fffbfffffdffffefbbe7ffffeff6fffffff77ffffff3ffbfffff7ee7ff8bffff2fffdffddbffef7ffbffbffedfffffbfffdfffbf5fdf3efbfefeff7effdfffeefdeddffffffdffb7fff775ffdbfeefef7fdfeffddfffffffbfff9ffeff7f6fffffffffeffffbfffffff6ffff7ffdfffef7f3fffffffffbbf7ffffffbff7afbffeffffffffff7fffbfe7db36bdfbfeeffbff7ff7fffffbffffffffffefff7f7f3feffff7ffeefffffdafbff7ddbffffdefdefffffbdfb7ffbf77fffdbfbff3feffff5fd9ff7fffffffffffff7fdfdcffefffffbbfbffffff9fff9bf6febfffdffb7fefffdffffffbffffdffd7fff7be7ddffcff7bffed7eff7fffdffdff7ffffffffbbdefdff7fffff7dfffdfeffdfedbfe7effbff3be7ffefffffdfffffdfbdffffdffffcfff7fffdf3ffef7f7ffffffffe7ff7fffffff9eeeffbbffffffe6fff7dfffffeeffff77fff7ff5ceffdbbbfffff7df7f7ffff7feffe3bfffbefddfbff5fbbfecff77db7fbff95dfdffeffdadf6d7ffffdfbfeffefffeffefffdbffbdf7ffffbfbfe73ffffbfbaffbcffffbffefeff7fbf777fffdf7fef5ffff7fddffeeffffffffdffef7fff7fafff6ffffffd74ffb7fffffff3fddffffbb53fffbfefffb775fdfffcdfe7fddfffffffffffff37fbbbf7fffefbfffffeff9ffbfb7fddef7ffffffedbffffffffffcbdffddffff3fe7fdfff7ffffbfeff7ffdffdffdffff5fffffffb9f66ff76fdfb7bfdfefffffff9fff27fff77bdfbfeefcf7fdbffffffff7fffff7fffbefbf7ffd9ffdbffbfffffbbfffff6f7fbf77fffff77bfffcf9fffdfffdff1fff7dfffffffffff5ffffffdffefdffe79f77ffdffddff7ffffffeff7effffffefffffffffffb7feffffffffffff6ffffbff7bf79ddffffbf7fffffefffffb2fbeffffdd7ffff9dffff7ffdfff7ffffffffff96efffffffffffffffffeffbfff7ffebe7ffffdf7fd9bbffdfffbffcffeefff7f9bffeffffb3ff1bffffffeeafbdffffff7fef3ffffffddffff7fbfbdffffffffdbffdfff7ffbfffbfdffeffffffbbfedffbbefffbf71fdfffdbfff7ff7dffffe7efbfffffee7fdfbfffffffffffd3ffdfd7efffbf69fd5ff5ef3fffffefeffbf5fc3bfcf9b3fff777ffdfffefbff7fdf9ffffffffffffffffb5f9efffedfffffe3ffdffeffefdaf7fffbcfffaffeffbdffffffffdfffbf57fffffbfffffffdddff3fffffc7da6fff7ffffeaf76ff73fdfbf7f4efbeffdfff9f77ffffffffffffeeffffffbbffdffffefdff57fffffdf7fffebffefdffffff9ff7fffff7dff57ffbfeffffdff9fffeffb7ffffd9fffffffebdfffcffff7ffff6ffffbfff3fef9fefefffbfbdffdffffff7fffffcdff7efffffff7fcbbfffffffdfffe7ff3eefffdf6fff7fffffcffbff7fffbefd9fffffbfffbfffffffd3fdf3dfddeffff7fbffcdbd6dff7fffbfffeffff7ddffffffefe7ffb3ff9fdfffbbf37fdff3fffbbffffdefffffbfdfbfefbbfffefbffffef7effafffdfbdff7ffffebff3eff7fe7fffbffdbefffdfe7ffffbffffffdfffefff5fffff33fbeef7fffbffffbbfeeddfbefdfffdaff7ffeffee7ff7fe77ce3feffa7fdeffffb5fffdff3f7abf7fffffffeffff79edeffffbdfffff9fffff7fffffbeffffffffbeeffcf97ffbefdfffdedfffefb3feffff7fffbfffff7ff7ff3fffdfffedffffbfe7ffefd7fffffcfeffffeffbffdef3fffffff7bddfffefffffff3fffbfff7d7ffeffe7fefffbfdddfbe7ffb7ffbf3fee7ffffb9fefd9fffeff97eeffffff5fb7feddf6edfff7fbfb7ffef7fff7ffdfbfe7bfffdefdffff7fffb7ffedee5fbbeebbffffffffffffbffdfff6fe7ffdbffffefef7fdffef7df7fe77ddfeffff6fdf77fffdff3ef5fefffffffffebfff3ffeffffddfff7fc5fffffdff5fffd7f3dfbfe3dfaffffff7ef3bf6db7afff7ddff779efdff7e5fffffcfffbfffffaefff6fffffffdfffeffaf7fffffeedf63e7f9fffefbfffffffffdfff6effff7fefffffdffffffafffdffffffdf5ffffffdf7bfff9d7ecf3febffff7fffffff7bfefff7ffeffff7ddf9c7ee7fffbfefffffd7fabbfffafffff7fffffffeffffff7ffbffffff7feffff7fffff76ffeffdff7ffffdff9ffd6ffff7ff77fff7ffbfefbfffdfffffffdffeffeffffbf75fdffefefeffef7bd7ffffffff7ffefd7ffffffcf7ffffef7ffbdffffffffffcf7eeffefffffffffffbaeffff7ffffffdffddf7ffffdfbfffff73bffffffffbffbfef3fefffffffbfb7def7ffffafbeffff7fff7fffdfff6fdbe7dff9feedfff6fbfe79dffeeeff73defffffcfbffbfffffcfff6fdbbedfdffffeffffdfff8efeffffffff7feff77fffd77efffffff5fefdddfff3fe3d7fffeffff7e7fbbfffffb7f7bffffbffffffffffdfe7fcf9fffffbfeffef7ffdfdfffffff7ffffdffb7f7fffff7bdffeeffffeffbffffffff63bf7fdffff7bfffeedbf7defdadffdfeff7df7cdffeffcffbff93fffff9fffb77ff7fff66ffff77dffbfffdff7f99f7ffff7feffbfedffef7dbffcfffefffff76fffffffbebad5eb5fedffff7f7f7fedfff7efffffff55ffff7fffbffefffbfefeffffdffffffffcffdbff69ff7ffdbffefbefff7fffffdffffebfffffffffefdf7ffffffddffecffdbf7dfffe7fffffefdffffebffdffdffefdffefd7f77df7ffbfffffefdb7efef7dffffbfff7f7fd9ffdffffffffbfbfffffffffff7fffffffff37efffffecfdf7bfbdfffbffff7bfff9dff7fffffbfffbfffffb7ffbf37fffffbfffbfefff67f9ffbfeeffefffffedffdedfffffffdffdffbffffff3ffffffffdefffffffeffff7ffbfffffff7ff7fd7eedfbffee7bdffffffdffbefffffffdfffeffff75ffbffdfffffffdbfefdbfffffa7ff7fffffff7ef7dfffdf7ffffffffff7f7dbfffdd7dfffed9ffdff3ffffffffffbffeffff7ffddfe6fdeffff7b7ffdf57fbbffecffffffff97ffdfffffbbeb7ffffeffffffbbfeffeffeffffffddfb7efff6effbfefc7bbfff9fffffffb7ffffefefb3ffffb7bedfff6bf7feffffffefffbfedbfd7fe7ffbfff7ffffffffbbffdffffffdfe7fbbff7ff7fe7fbfbfefffffebffef9cfffdff77fffbffdffffff7ff7fffbfefbdf7ffd9fffffffffdffbffffffffffbe5ff7ffffffffffff7edf7ffbbbffd7fffffdffa7fffff7ff9bffff7ffffffffffffeffff77fffbfffbff9fdfffeffffffff7ffffdfbeff7ef7ffbfffffb7fefbbbdfffff7fdffeffffefffffd7fbffaefff7fefd3effeffefffbfed5bfffffffffdffffffbff7deffffffffffffb67fffffef7ffbfdfd77fbfffffbffefffff7dff3fedfeffffbff7bfffeefffe77f3df7ffafffbdefffffff7fffb6bdf6fff73bffffbb7fdff7dfffffefffffef9d7fbdefffffbfcfdff67fdfffbfff5fffee7fcffbffefffefb3befff7bfff7f7fffbfffcff7ffffffdf77f77fdffffeff6ef3dfffcfffff2f7ffffdffffff7ffffbc7fbbfeffffbbddffaeef7f7fddffff5efffebbfffe7bfdffd3f7ffdfafffbfffdffddf1ff71ff99fdfffbfef9fefffdfe6effbfffff7ffffffffcbfc7ffffedf1eff55fffffffbfdfaeffcfff7ffdfbfffffeeffa7fffff7ffdbbedfcffeffbb7bdfffe7ebffeffafffff7fff7bfffbffff6fffdfeeffeefbf7ffffffefeffbfffbf7bffafffffbfdceff7fffd2ff9df7effff7dfff97ffeff7f7ff7eff67fdffbffefff76df3fffffffefffbf6ffb8ffdfffffdbffdffffff9ffbfffdffefdfffffffbefffb7f6fbee5fdfffefffffddbdefff7fdffb9fefffffefbfffffffefffbffffd777ffffbfffffffdffbf7fff7fdfff6ffffffedffffdffbaf8dbbfffff79ffdbfccff77fdfffbfeffef7ff3feefe7fff3ffffffffff7fffdfbfffdff3f5bffffffeefffe7fbf3df7edffee7febbffffeffff7fffbfff5f7dd3efddff5fafbfff97ffff777fffffdfffffff7fbfffee6feffff7ffddfffebbfffdfafbf7effffbbfffeffdffdfffddfb7fe7fffffffdfefeffffbff7ffeff7bf7bfdffefeff766ffdbff7fdffdfffb7dfeff7f3fbfddff7fefffbff7bffeff7f7ffffffdfbffffffb7efffff77ffbbffbbffdfffdf9fff6ffbbfffff7efbfff7ffdbffffffff5bfffdfff7efff7fffffffcf7f67effffffeeedfff7fff7fbf6ff7ffcf3dffdffbfffffeddf7efffffbfdbfffedfbffbfffbfffffffffffefdffffffbfffffbeff9e6ffffff7feebfff9fff76fdfffffffefffff7fffe7bfc5f7ffeff7b9ffffefbbf75effffe6ffbf7fbfd3fffef7fffff7fffeffbfecfff7ffdfbbffdffff7ffe77df9ffeffbfffbf7ffffddfbffbe7bdff5fffffffedffdddbfef7fffffefbf7fff7fdffdffffff6fdfffdffb6fb9ffffffff6fdffbfffffffcdfffdd9fff7df7ffff8bfffdfc7ffbf77ffbfffdfdfffdf7bfffffffffb7ffdffbfe7ff6ffffffeff77efb9ffff7ffffbdbfeffffffbf3bffdfffffffff5fffefdfff3fff9ffffddfe77ffbfdffeffdffeefffffffffbf7fbfbfffdfe7fb9bfffffffe5ffbfffbff5dffffefbfffffd6facfff7dfeffefffbffffd3ffdfffe7dbdffffbbffbbfbfd9bfe7fff9f6dffeffffef7dfffbfdeffffffffff7ffffffffe7dfffedfff7bddffffff7fafffbffdffbfffbf7cdfbffffffffffdef7e5fefffdf7aeff37fcfbffffdfffffbffcffbfffcff5fffffbfef7f7fdfbf5feffffffbffffffffbfffbffffffffebfdbffffccfff7f7ef7dfeffd3fffffefdbbfef77ffffffffcffffebed7edf7fffaffbffffffed7ffb79bff4f6bfefdfffffeffdfefffeffcfff3ffbfffdfe66ff7bfffcffdffd6fbdffdffeffffffbf3fddfffe7ff5ffbff7fdee7fffff7ffdfefbfdfffdfeffffffbbebfffffd7fbfffdffefffb7ffdfdfff7bb6efb7f7ddffdffff7ffdffffff7f6f7fdf7dfff7fffbfbffff7ef7fbbfcdffdfcb7fbffdfffbff7ff7fb78ff3feffbd3feddff7fbdbbffedffef9ff3bfffff9ffefffdf7fefbdffbbffffffeffffff7bbfdfdcefff7fbbfefbff6efffffedfff7fddffffddffbfe9ffffff7dfffffefffffedffffffff77ffffff7a776fff9bffffa67ffbffffdfffdf7fffeffd7f9bffdfff4ffddf3ffff33fdfba7fffffeeaeefedfff6bfffffcffffdffbfeffffff7ffffadfbfffefdbbf5fffefffff3bfffdfffff6eefeefdcffffffffffffffffbffffffefeeffffffbffffefffffbfdff9fffffffbf7edf7cfff777bfbefffffeffddfb6ffd7faff7fffcbff5efbfffffffffef7ffff9ffdfffbffffd7ffffbffdffb3bfcfff7fdffffffefffebfbfdbfffddbeff7ffffffff7fdfbfeffffbfffff7ffffffffff7effeffeffbfefffff6fbffffcfff77fffbbfbbfffff1fb6df7fefffff6ffbffefef7ffffefffffff7fdffeffffffefffffffff7ffbfffdffffa7ffffffbfeffdfbe77ffff7ffbb3efff17ffffe6fff7ebbffafe7ff7fffffffddfffeff5fffdf7ffffbebdbffcffdf7fefbbf7df7ff77bdbfffff6fffffd7fffffcffff7dbf7ffffffffffbfdfdf7fffdf7ffffdffdfbbe7bdbffdfff6fffffdfffffbffffbfdfffefffffebffffefff3fff7fffffbfefefbffefffffeb7ffffeffeffffffdff9fff7ffeffdf7edfb7f7ffffbffbff7ffffffffb3ff7ffff7b7ffbfff7e77fffffdfcfff37ffffefffdfffff7fffff7dfffedbffddefefefbffffffbffeff7ffdfffbf7ffe7ffbfffdf6ffdff97ffdff7fedf77ffdfefeff3ffffffdff3feffff3ffdfffdac7e7efdfffffff7bdffff7df7feffbbacfffaffb7fdffbfd77effffffffffefffefefffedfdf7ff7fffbdfbf7fdf77dff9ffdcf3b6f99ffdfffff7ffbbf7efffeffffbfcfdff7ffffefffffff7fffbff3fefffe7df7fffffff9dffffffffb7feffefffbfffddfefdf9fffefffef7ff7ffffddff6fdffffbffefcdfbfffbbffffbffebbf9fedff7fefffeefffbffffff67dffffff7ff77ffffdbfff7fd7fefdbefeffff7ffffffffffffbfffffdfc7feffff7ffffe7ef7fceffefffffdfffddfefdfeffbffbff4fffeffbff6dfdff7fff3f7fff7fffbfff7ffbff7bf7fffffdbfeff67ffefffffffdfeffb77dffbfffffffffff7dffeffffb7ffff3ef7ff7fedbffdbffffffdf3efdff7ffdffdf3fffe7fff7ffbffffedef3edbd6fff77ffffefffdbffeffdf67ffefffdfff7ffbfdffb2fdeffdfbfffdffff7fffff7efffffeffbf9ffffffefffdff7dffedffffdfffffffffffffff7ffffd6f7fbffcd7defbbbfffdfffffefbefff93fffbff37fffffff7feefffefffff6ffeffbff9effef7f7efff1dffefff77dbfbfdbeeffffb7ddff7fff3f7ffbdffff7df7ebbbfdffbf7ff7ff7daffeefdf76bffffe7ef7fe2fffdff7fffdcfb7edff3fdf7ffffffffffff7fdffddfddffffddff9dfbeefdffdff7fff8f7fffffffffefefffffffffffbff77bffeffff7fffff7fffdffcffbbfffffdffdff7fffffffdbfdf7fff3fffff5fffbfdfde7ffffffffcf3dfffefff7fffbeeffeffdf7fffeff7ff7fffbfffffffffffdf3deffffffdff7ffcffef6f7fffffffffcffffffffedfffffbffefffff3feffefcbf7fffffffffbbfeffdf7fffffbdefff7fffffbdfdf7dffbf7ffffbfdf9ff3ffffffdfb7fffbfffffdff6dfffefffbdef7fff7fffbfffdffffcbb7ffffffedfeffbffbffdffffebbfe7ffefff7fbbfffbbffff3fffdfbfffff7ffdbfaffffffdfffffefcbefffffbeffbffffe7f7ffbffeeeffffff7ffffdfbff7ffffedbeffdffffffbdfffdfff7ef3fccddf7fffbdffffbf6ffff7fffffebffffffdff7fefff7ffd7faffbfffffbbfffdfff7fffffff7fffffbff7dbfffff6fef6ffdfffdef6e7fffbfcbffcffeffdfffffffffdffdfeedfffffffb3ffffffdeefffffffdffbffbfedbf6d7f77effdffffdbfefdff7effbfffffbfffffffdfdbf7feffbf7febf5e3feebffdffeddbffcfffbff7dff7edfbfffeaf6ffbfffffffbfffff7efffffffffefdbdf7fdffeeffffeefdffddff7ef9bfffdfff7fdfbffffdfffffb9fffffffffffb7dddffbcf7fffbfffffdfbf5fffffffffebeffdffbffb6f7fffffffdffdfffffffbfffdfefffffff6dfffffff77fefbfe76ff7fefbeffdffdfffffbcfdf7ffefbfe7dfffeffff7f7d7ff6efffff9d727fdbfefffbffffbffddffcabfffbfefffff73b3d7deffff7bbffcfbffffff7ffdffffff1f7fdbffff2ffefffffefbff7effff3fdfbb6ffff7ffbbfffdfffff7ffeffffff77ffbf7dfffcefbfffefffffcffff6ffffff7fffffafbfffbffe7ffe7ffefffffdefffdfdf5fff7ffd9fffefffff7eefeefff7fdfff7ffdebefffff6fdfeeffffffffdffdff3f7ff77fbfdff36ffffffffffdf7fe7ffffffffbff7f7fb73fffefe9ffdffdfffb7fbf7fffbfffefffffffb7fdff7ffffff7fbffff7fb7ffffecfedbfffff3fefffbfaeff1fffdbefffdbfbbffdf6efffffdffbdff77ff7ff9fdfff77fffbfbfffffefff7fffff7ffeffbffbffbdfff67fb7dffb9fffefbfe5bef5deffeb7fffffffcffffffbbbfffff7dffffffefffeffdffbff7fffdffbfff9ffbfffff7ff3fffffdfbffff7fffffeff7ffffffffff6febfffffffff6fd37fbf5dffeffe3ef9bbfffffeffdfbfffdfb7ff7ffff7fffffffff7fffffff6ffefbfeffffffefbfffffddbfbfff7f7bffffffff67fbffffdfdfdffbefbfffffffff7f7ffdffeff37fddf3ffdbff7d7fbff5ffbdeffffffddfeeffffff7ffeeff7f7fefffddfbf3ffffff7fffaebff6fbffb9e7efff7ff5ffdffbff7ff7b7fdffffeffffffff3fef9fffdbef7f6d73fedfffffff3fefffffffffedefffedbff7ef9dffffdbf6fdedfdfbffbeffffffaff3fffdffe4fbbffdffbceedfffefdffadffdfeffbfffdffffff7f7ffbfffeffeeffbffffcffffff3bffeffbfefffffffffeedffffffbff7dfdfff3ffffdfeefffffffddf7fd6ffffffffa77fefbfff7dffdff6ffffffff5fffdff7bfbfffffdfff7ff7ffa7ddffffffbfeedffffdfffffbbdeeeffaf7fbb4ffffeffcffdaf5efffffffbbffff7fdffffffbffffdffffdffbfeffdff9bffffcffffeefffdffddffdfffe7fffffff7fffffdfedfdff7ffbf7ffffeefdff7ffff8ffbffbfffdffddffaff7fffff75ff7ff7fffffffff7ff7ffefffdffffefffbf7ef9fe7ffffcfff5fefffc6f9dfeffbffbbfffb6eddffff7bfdfffffffffbffffeffbfffffffdfbddfbff1fffbfff9fffffdff7ff3ff6ef77febffffffffeffef3e7ffffffdff7fe7f9feffffffdfcf7dffffffdfffffafeffff7ffffff4ffbfffbbfbfe7ff77ffbff7fdfbffff77fdffff7ff7ffffdffcdffffdfffbfffbff3ffbff6ffffefffff1dfffe3fff7efbbaffeeff7fdffb4ffebffffcbf7fffee7fff7fffddeeefffff7bffddffffffcffeebdb7fddfbfffbffeefffffffffffefffefdbffcdffffdbe7efffbe7fff7dfdff7ffffdfbbffffffdd3feefffffd9ff7ffefffbdaefdcffb6fcff8fffdfffffff7ddfaefefb7f9df9df53fb7ff7be7b4ffff7f3bf5fffbfeefffeffdffefff7fdffeffffffff4dbbfeefbff7fbbfff9ffffdf7f67fef3ffffbfffdbefffdfffffdffffdb3f7ffffff7fffbdfbffb9ed7fefffaffbbf7fdffffffffffeffeedfdfff77bffecfffffdfbfdfdffceffbfe6dff7fcfffdbdfffeeeff77dfbfffde7ff6fefbff7fdf7a7f9ff9ffbfeffffdffff76fffffffbf7effbefbfff3feffefffffbfffffbffff3fcffbbf73fff3fdf7ffcffeeffffffdf9ff6ffffffbfbddffff37fffbbfffefff7effdefff67fff37ff7dfbcdfffdbfedfffffffffbfffeffefffdeffffdffffe77e4dffffcffffffff3affffffffffffeffa7ffffffffdfffddffffffffff7ff7bfffffa5bbfcfb7ffbffffeefff75cbfffffffee77f7effff8fffd7fff3ff77ffbffffbfffefdf7fdfbf7fffffcf7ffffceffefffbf7ffdffffff3f6fdbdef35ffdfff7fdcff3ff7ff2bdcfffcfb7ffffebf9cfffefffb7ffffffdffbffffffbeffdfeffffff75febffbfffbefffdf7ff3defdfffff7fffbfffffffb7fffffeffffdfbfd37ceffffffdffffd9fffedbfe75ffff7fffffffbffebfbffeffeffdffd6ffffbfbf9ffefdb5ff9fffdeddffbffbff75ff7fffffbfdfffe7ffff7fffffffffd7ffbff6fdff3fffdfefcdff6ffdf77ffffffffffb7fffebdfdff67ebbfffeff7eb3ff7ffffd7fffffffffefdfffdfffafddfbfffdff7fffdfe7ffbfffbbfffefdffff7ffefddf7fffffffafff77ff7ffdfdfffffffffdff7ffedff7ffdfd7ffef7efffbfeffdf7fab77ffb69fddfbff7e7ffffffffffffffedfffffbffbff7fe77ff32efbfbfffbfe3fff3fffdf7fff77fffddfffffefbfffffffffff7ffbfbffbfefbffffffdfdfffbfeedfbfefdfe77fbfffffffffffbffeffffffdfffefffe7effbfffffffffcefebfebfffffffffbbfffeefff7fe3feeffe7ffffe77bdbfffffffff7bbf7ff9ffffdffdaf97efffff7fbff77fdbfff6ff3ffffeffc3ffffbeffdefdfffffffffeff7ffffff7fffbfffff79fddfb675ffe1fffbff7de7fffbfffdc7fffffffff7bfffff7ff7ffff7ffb96edffefffdf7ffd3bfbce9fffdf77ffeffcfed7befdff7fdfdff7edffddf2fffefffffaffdfffdffbff7ffffffffffbb7dffffffffbb5fdfeffff7f4fbbdffdff7ffff3effdffbfff7f7ddfbffebfffffdfffeffbbfffffbfefff7ffff7ffffffedff43f6fff6f73fbffffdf9efff7f9ff77f3bdffeffffefdfe7fdfffffffffffff7afffffeffffefffb7fefffffbfffefddfffffff3dbfffffffff7799fffdffffbfeb9ffbffffbffbd7fffff7faf7fdf7bffffffffffffefff7f37fffef3fff6ff76fd7ffffffdffffffffdfef7fffdfffebff6efdffffdddebeffaffdbf2fcdffe3ff3fffdbfefefff7be9dd6eff33ef3df5ffff67eddffaffffedafbfdfbeffefff7fd7defffffffff7fbffffffefffbbedfff6fffffd3faffedfff7fcffe5ffe76ff7bbffffffef9ffbff9deeefffff7ffdf7ffbff7ffbfeffffff77dfff8fff77fffffffffffefff77fbffdfdefffef3fffdeffdef7f7fffbfeefdf3febfafbebff6fcbbff7ffffeffb3bfc9fb6fffffefbcdfffffffffbff7ffffffdfffffdff7fefffeff9dffefef7fefb5f7ff76ffffffdfff6ffde77ffeffbfeffbffdfbffffff77efffeffffffffed7fdcfff7fff7f7ffff77fffff9fffeffbff7ffd9fffff7effffffffffeeffb7ffffefdfffffffffbeff9fffbf59ffbffbff9f77fdffff7ffff3fbff6fefff7ebffff7ddf7ffffeb7ddfbfefffffdfbbffeffdcf7bf7dfdffeffffdffbff7fbebf779fbdfec7ef7ffbfff9dffff3ff7ffffaffdffadffbff7fff3fd9fffffbfffffef7fd9ee6f73fffff53fffffffcfff9fbdffff7fdfbfefff77ffffffd7ff7fbbf7fff8ffefeffffdb73dfd7fefff3bf7fffaffffbeffefffffbfffddfffffff7ffffffecfff7efeff563fff6ffb775df77fefff77fdffffff7fffffffdffdfffffbfafffffffebffffcf7fffbfd7ffbffdffbfffffff3ffd5f6df3ffffffffff7fffffbfdfff6ffffffffafbefff77ffdfefd5de7fffbff75ffbff3ff7ffebbf6fffbf7bfffb5efffffefffffde7ffefdf7ffffffefffffffbfe7eff3fffeffff7fe3ffebffbffffffffeffdefaffffffffffefffff3efbffe7effffffffb76dff7efbdffbfe9b7fffbfedfbfffeef7effdfbdfff7fffff7fffff3efff7dfffbbfffeb7effbfffdfffffefffee9ff7feffbeffffd4effff7f7bfffeeff77fff71dfbfff7ffffddfffffebfedffbfde5ed7ffebfefffffbffdf77dffcfffb7fffbfffbfffff6fdfddfffff7ffffffffffffffd79f7b9f7df1fcffbffffffffeffbfffffffdbfff6fffbffff7df9bda9fffffbfef1ff7fbf6e7fff7effff74fffffbffffe6ffffefffffffe5fffff3ffdfbbe79ffffffdffeddd77fbfffcfff2fff7bfb7fdffffffbbfeffff7e7ffefb9fffffdb7f5ff77fffffb7ff9ff9ffffeddffbefbfefef77eef5f5fef7fffbffbdffdfffcff9ffffffeefefe7fbfcfdfdff7f9fffffbfbf7ffffffdfff7fffe7fbcfffffdffbffbeebefffd7ffbffcfffff7ffdfffffffff3ffdbbffdffef7ffb7fefdfffff7bfbfefffeffffffbffffffff7ffebf7dffffffafffb3ffffefbfaffffdfffdfdfffffffef3bff7fbffefdeffefffbffedffdffffefffbefeffffffbbeffeffcf27efbe7f9f76ffffcbfdffeefe67bdff9fe9fffe7fbbfffdbe6f47fdfff7f3fffb37fb9ffdffffbfeebfeffffeef7f3ffdfbaf7dfffbf7fffeffffff9dfbdf77febfffff7df7ffff3feffaffffd7dfff5ffdffdff67fdfffffffffffff7f9dfbfffeeedbffdffffdbeffba7eff7ff7fffeffddff7fffff7badfcedff7f1fffffefff577ff7fff5dffdff3ffebf76ffffffff3bfdffff7dfbffffbffef7df7bffbafefffb7fffffbffffffffffffefff7ff7ffddffffffbf7ffdff6e7f9b7bffb5fdfffe7dbfbefbff7f7fffff8fffeffffffbffffffffff7bbf77ffa7ffffbfe9ffeffdfbeffeffffffdfbffffeffdffffefff7fefbffefff5dfffb7ffefffdbffbdffffffdfbffffd7ffffdfbffffbffefefefffbffffff6ffd7affbfffffffffebff7fff3feffdfffffff6efbfffdfffbffedb77ffbffefffd6efffb9fffffdfffffeffff1efbf7ffff7f7bfbffffbffffbffcbddfffffffffffffdfbefffffdfffdfff7ffeffffddfffff3bffbf67edeff7fffbfeeffffef7fffaeffde7dff7fff9fefcf7bfffdffcfbffffffbffffffffffff7fffbfc7ff3ffdbdfffffffff39f7ffff37ffffffeffffffebffeffddfeffff7fb9ffdefffdfff9bffdbfffdfbd6fbfffffffff7bfbff7fe7bfffffffdfba6fddfbbffdff7ff3f77bdfffe7ff7ffeff3ffffff7ff37fedf6ffff77ddfbfffefebfc9bffdffbfdfffbffcffbfeffbf73fffffefff3fefbe7fefff7fffffe7fffffdf3fffdfffeefbffefffbf7fff7ffdfffdffffdffdf3efddffffbfeeffc7bdfffbff6fffbfeeffffffffecffbfff7fbfff9ff7eff7ffffbbffffeb7efb7efff7fff7ffffffff66fd3dfff9fff6fbffffff6ffb6f6fff3bfffff7ddbffffeffbffffb3fbbbbffefffffeff77ffde7fffbfffe5bd7ffff7dfffdffcefffffffffcdffeffe5fffffbefff7d7fffffbefbf7effffdfedffffffbf6dfbeffbffd7efffeffffffffdf7ff2fd7b6ffef7ff7fff7ff77cffbedffffffbffbbffb3effdfffffeeffff7bedfff7dff7bfbffbfeefffff7bfffffffff7dfb7efffeffffffefffffeffbf77ff2dffceff7fffffffffff6ffdb7fffffedfbfbbfafefffdefffffbefcdf7f7ebffcdf7feafffffef9f3ffffffb17f7defffffffbfe7edfbdffef3feffbfffbffbffadfdd7f7f7fabfff5ef7bfffbffdfefefbffefff7ffffeffff3bbfdffffefdfff7bfbffddfffff5bddcffb7fffffffffff7febffffffffeffeffee7ffffefbbffbfb7f7ffeb6dffff7fbffffffff7efdfefbfbffffffffefb7fffffdeffff7ec77feffffdfffdfffdffeefddfffffffeccfffffcff7effbfffefbff5dff1fffbf7fffbde7ffffeddfefdffffffebffbffbfffff973ffffbfffff7fff3fffefdfff7bfffdf7ff3fe7feffdeffdf7ff3ffdff7ff7f7ffffffffffbfffbffdfffffbfffffdff7fffbf7bbffffd7fe77fdbdeffe7ffffebf2ffffefd9ffefffdfefffff6dfb7fdffefffffbeeffffef3ffdbef5f7efeb3fabfffffffff7fffbeffbfffcffdffefbffefdeffdfbbffddfbfffbffdefbfe3ffffff9ff7fdf7f7ffadfefffb7eeffffffffffffbfbbffffffdff7ff6fcbff5ffffffff7fffeffffffafbeffdefbffffffefffffffd7bfffeff7bfdbb7fffdfeefffbfdddffff77ffbbfdfe6feb7f7bffff7ffffeedffeddff7dffdfbfbdbf4fdffbf7dfefaffffff7bfffffbefbffffeefff7ffd7f1fffdf77fdf76fffefbffffffdffeeffffff7ff7dffdfffffbfffffedfffdffeff3bf7feffef3ffffffffefefb3ffbbfbfdffffffbfffffbdfbffdfffffdfffffff9fddf77ffffffff6fffebff7fdfffeffffeffffbffffffffffebfbcdff5ffffeddfe7ddf9e7de4bffbfbffc77fc7bc9ffefdffe9ebb8deefbdeffff5dfffffedffeffffffcffd7fdffffcfd7bedfbfffffffff7f3fffffdefcfffffffffbffbbffdffbffffff6ffb5fedff7febfffffdffffffbfeffffffefff67fdbfdffdfffff7bbffffbfffbffaffffefffffff9bffffff7f7ffb3ffddf7fffffffb9ffff7faffffdbffddff77fdff7fffeeeffffffdbffeefffffff7fff7fdfaffffd7dffffbff7ffdfffeffffebeffffbeffff79fffdffdfffeffbf77ffefffffffdfffeffcbbedfbfffdf5dffbdffffffffe57fb5feff9fff9ffcefbfcefff2fffffffffeffffdbff7dfeff7fffdf5cdfdffefffdfffffdffdfffbf7fddb7fffff7ffffff2ff3fe5fdffff79e7fff3bfebfffff9f73feedbff5fffffffb7ffffff7d9b7ffffffff7fefefdfffefbfffbfdfeffff3eeffffffff9efff7ffefbeeffffbffdffecffbfffefbbe7fffbffffffdeffdfefffdffddffffff7fffcfffffddff7ffdffb7fdd7fbfbfcffefffdf7effdfedffffefffbbffffe77ff3fffffeffffaefffffe5efdf3fffdff9ffdbff7b73defbffe7ffd7edffbfcffbffffdfe7eff76fbffffdf7f77ffff7dffffff7bb7ffff7efdb77abffff7fff7effbf7ff7beff9feff6dfffffbbfefff7feefff77dfbbeffffbffffffffff7efbffdff7df7fffbf77ffffffffff3f9fffffff3eabbfffefff6fd77ffffafbdefbe7fdfffedfffeedffff4ddffefdfff7fbbffffffbeeffe77fffffff9fbffbffffeff3fbfe7ff779ff7fbfdffdffbdfffbf5ff7fe35fff7feffffebffeffdfff77fbe7dfffeffcffffd3f7cdfffeffffff75ff7eefffffdfdfefffef6ffb9e7fdffef7dfffffffe79fff4ff9ffbeffffe7f77fffbffbffbbfffffa7ffff7fffffe6fdb7efff7ffffffffff77ffb9ff7ff37ff5cffeffbfffbffbffcffbeffbff5ffffffefbfeeeffffdfff7ffdd7bfffffb9fbe6dfffffefdfffdffff7bfffbf7fff7efbfeffffffe7ffbfeffbe5fffffffffffdffefefffffffddffcffbfeff3efff7efeeffffffff7effff7fdfbfbfeffff6fbfffefff77fdffeffffffff7f9fdffdff7bfff7f37ffffffffffbecffbfefdffff7ffff7ff3fffbfffecffb7fbfbefffd37fffdffcdffff6dfd3f78ffffffffffdffeff7bfafef9ffebefffeff3fff7fbeffdfeffffffdfeb7efffffffbfe7feddff7dfde7efffffff5ffffffbeeffffffffff3ffff9cddf7ffffffddffbeffbfffff7feffffffedffeedfbfffdfbbfffbfffcb77fffdffffffffe8eff77efff7fffffeffff6fffff9fedbedffb775fff7ff7fff7ffbdcffffff7ffff7cff7e7efff9ff5ffcfffbf5fffffdecfffe7bfeffdd7fffff7bdff7fefc7feffbcfbfdffffcdfffdf9ffefffdfffff7feffeffffffddffbfffbffeffbffebfffffff9befffdbffdfff9fdff7fdfbfffdeffcffbffffffffbfffbfffffb6effbeffffdfefdfffeffbeffff7c6fdb3fdfdf7ffaffefffefffeffffdfffdfffff7fefb7fdffedffb637ffbf7ffdbfffbff7ffffdfffeffefffffedffffffdfefeffbfffff7fe7ef7ffff3fdff7ffffff3effffffff7ffffdbfe7fdfffcbbdffdffbf779fffffffff7fffffffafffff7f7fff7ffdffffffff0ffbffe7fffffdfbde7efffdbfdbfeeffffffffbdffffefff9bfefffe6f7fffffffbefffff7fffb7fefff66dfbbffff8ff7f77f7fffbefbfdff7fbfffafff7fbfffffffffffdf7edfdf37cf7ff7bffff7ffb7ffbbffffffdef79ff5df9eee1bffffdbfffcfff67fff6dffff7ffebfffdf6fdffd7fbcffffeffffaffffffeefbff5f7fefddffbff9fffffbffffff5bffbeeeffffffbffdfdffdffffffeffff7dffffbefff7eef9fffffddff9fffffdbfffffffe7ffbbffefefffffea7dffbeeffff6df777ffff79fffbfffffbffdf7fffbffffefbf7dbfdbcf7bfeffffffffffffefffbffffb77fffffffbfffefff67fff7ff7fde3ffd7ebffb7ffffeffffbffebb7f777fffff7ffffffbbeffff7ebffbfffefeffbbffcffbffffffbff7ffffdfffe7ffffffffe7fffbffffffdfbeffffffbd7fff7fffffffefffc6fff7ffdffff7ffdffffdfbfe7fe3ff73fffffff7ffbfffcffb77ff36ffbeffbeffb7ffbbffffdfffeffbfedeffef93bf3ffff6effbff7fffdfcfbf7ffef37fffafefff5ffbcfedf7ffffbfffff7effffdbffffff7ffdf7bbefffefe7bfffdcfbfefefff97f9efbefdb7fdbfbffffffbdffdf1df76ffbfeffff77fffff7ffffefdfffff3ff7bdfffff6fbff7ffffebf73ffbff7eff9e6ffffffedfffee7fffffdffeebfbffdbffffeffbdfdfb7cfffeffdffff7fdffdfdff7ffff5e7edfffffffe7fbefeffffffffffafcfff2ffffbfffbffffffef7fdffffffffffffffeffff7f7fffdf77ff7bf7dfffbffffffffffeffffffeffdfffffffffdfffbfdbfffffbffffffff75fffbfc9fc7fefffedff7fefffffefbffeffffbfffffb6dfff7bffffbfdffffeffefbff7fffff7feffdfffffeff5fefbfdfff7fefbfffffffdfffbffdfffffffbffeffffffff7eedfffffffdfaffdfefffdfdebfe7fefffffdffffffffffeefeebf4fffa7efbfffff67fd7de5fbffeff5dffffffefdfff7febeefff7b7fffffff7ff7ffeffcffff7e3fb9ffbfbfeefffffff9fefbff7ff99fb7ff7ffff7f7feffbffffffe7ffffcefffffffffffcefffffffbeffff7fffdbdffff7eff7ffebebfffffefbfbfff79fffedfbf7f6dfbfffffaffffffffff7ff7bfeeffeffdfefffffff7ff6fffffdffefdf77fefffffeffffffbbfffbf67dff3ddebffffff9f7fff7feffeffefffbf5ffbffffdfffedfefefffbfffdffbffffffffbffffeff5f7e7ff7ebafbdff7fffdd7fefbfe7fffff4fff77effffffffff5ffbfdfff7ffdfffa7fffffbfdffffffaeffdfefef7bffffb57f3f7f7fffffffe7ffbfbeffcfff7ffffb4ffdf77df7fffdfff4ffffffdf7fffff7fffffbffffffff7fffffddfffc77b3fffffdeff7beeffdfbedffeffdfbffbfefefdf7bf3fb6efffb7ffff7ef7dfffedfdffffffd77b7bfefffefaf7ffdffffceefff7fbff4f5fffceffff7fdf7ffefefb5bdffffff7edfffffdffbe7fbfffffffffbffffffffdffffeebffaff7effff7bdfefffbee7ff3ffdffffffb7fffbf7ddff9fffffbfffbfb7e7fbbfffdf7ff7ff7bffff79ffff7f7ff7feddffffbffdbdfffff7f7ffefbfe7fdf7fffdffeefffffcfb7debffe7fffff6ff7ffffbfb3ffdff7dff7e6dffffedffffddff7ef9ebffff9efedffcf79ff7fffff7effdf7fbf3ffbffebfff3edfff6fffffffdfbfeafebfffdfbffdfffff7ffefdff3ef7fffffbff7efffef7dd7ffffdf7f7d7bfdfefffffffffec9f6ffffbe7ff7ffbfff7fdbfffffff7fffbbfefff7effbfeffeffff8ef3fffef6dfe7dffffffcddeeffbffffffffb7e7fffeffefbfdffffdffffddcffffff3bfedffeffff767fdffebfbbfffdbbfffffbbfffffdffbefbffffbffffffffbfe5ffb7fbfffffeefbefde7ffe7ffbfffbdeef9f5dffff7e6ff7febff3fffbfffeebbf7fdffdcfffd7dfbfffffffffbfffef7ffffbffbffffffffffbffffffefffbfffdfefffff7fdfbfefdebff7fffffefdf7ffffbfffffffffffffffbfeff6ffeffdfedfdfeff3ffbfffef7ffe7f7b7fb5ffdcf3ffffdeffdffdf3efffcffdf7fb7feff9ffdff7dffbffb77ffffdfffbf9cefffffdffffffff7eaffff9ff7dfffd4fffbbfcf9effbffffdffffffffff3ffbfffffffb67fff5fbfffffff1feffbffd77effbbdfffffbfff7fdff7ff9777fbfedfb1eedffffffbf777feffffff5d6fff73fdffffdcfffdff7ffffffffbffcddfdbffefbfbffcf77ffffffff1ff7fdffffffff7dffffffff7f7fffffdefd67ffffedff7f7fff7ffd9f77ffffffffbffc5ef7e7dbfffff7ff7fffffefff7fff7fffdcf7dffbf7ffdfefb9ffffff9ff5dffdffdff1ffffff7fdbf77ffff7f6fff7ddffa7fff7fff9ffffffffffdffdffbffefffef7fbfbeffdff7ffbffefffbeffbfebfffff7fffffffbeffffbfffbfbfffff7ff7ffdffd7fbeffffefffbfcffffdf7ffffede7fe7df5fbe7fffff5bfcbfefffffdf7ffddbfffbfffffdfffffbfff6ffdffedffaff7ffbfdfffeffffeffbffffdffff7fffa7ebeffffff6affffffffffffff7fffdf77ff7ffedff3efff7fff7ffeffdf3fdfffffb7ffff977ffdffefefffffffff37ffdfffbfdffdefe7277bff5ffb7e7fffbffdfff7e77ff7d9ffef7ffffdbfbeedfdfeffffbfddd36ffff7fffdffdefbffffffbfffffffffffcfffffff7fffffdfd7fff7ffffbffffffbfebff7cedabfbeffffdfff7fff7fffdffff6ef7fe67deffffbfffff7ffdffeffff3bffedfbbffff6aff7ffffeffff3bfbfe7fff7fffffffde77efffffdf7ffefbf7fffffeffffffffffffdfffffff73ffdbffddffff7fffefdcff6ffffff7fff7ff5fffffd7fffffffef7dff7fefbebcdfffff7f7fcfffffffb7fffdffffebfffcfbffffbfffddffffffffffff7fef779ffffffffffffddffdefcf3bfffbfeffdfff7fdfffffbf7ffffbffffffff7fbf7cbbfcbeeffff7fff7fff5fff7ffffffff7ffb7effffffffff77bdffffddffdf7effeefbf6febff7dbbffeeffffffdf5dffeeffffffffdfff6dfbf7ffefffffbbffebffffeffbe77eb7ff7df77fffeffdeffffffc7fdefffffdffdfffffbde7fefffffbedffffdffffffffffffdff7cfffffdcff777ffffdffd7f7fe7bfbbffffdbffafffffcfff777ffff7ffffeffffffafbef7ffbbbffdff7ffffffffffffcbfffffbffefdf7effffeffeffe6dfb3fdffdbdedf67bffb3fefbfffdff9fffffffdfbffdff3ffefefffe7bfaffd7df7ff7bfcdfe7fefbfdfeff7f7ffe7fdffedeefffaf5f7ffdd7ffffefdbffdfbfef7ff7bfefdfffeb7df3fffcfbfef7fdfeeffffffbffffffef6efffffffbbcfffffaffbfeffff6f7fffdffedfbffff7eedfffffffde7ffb7fcffffefffbffdffffffffff9fffffeffffef9feffff7fffffb6dffffef73eeffeffefffffeadff5fffffdfffffdefd17efff3ff7ffffff7feebffbc6fbfffffffffdfdfffffefffd9fefdfffdfffdfffffffffdffeffcff3fffff5dfefffffffffffff6bdbb7fffcdffdbf6f6fffdfffefff7ffffdfffef75f7fffffeefffb7f7fffdffffebfff7fefdffefffff7fbfbf6ffffffffef5fefff6f3ff7ffbfffdffbff4fff7ffff77fffdefffff7ed5ffffdffff7bffffffffffdffdeffdfffff77f9bfbdffcff7f7bffdfdd3ef7bfbffffff7fff7ffffeebfe7f7feeffce9defefff7ffdfff7ffffffffffffdffbffff7feff3ff6fffbefffffffbfe73fd7ffeefffbff7ffffcebfffbb3eddfbffdffdeffbfffff6ffffffffcffffffff7efdfffee7fffffff7fffff6fffbf7ffffff7fbf9edffffbbffffffffefeffffffcffeffff7fffbffffbff7fffffedfff7ffff3ffdbffffffff4ff5deeffff6f5bfffcf7ff7fffffedfeffffffbffafdc7ffffbffffdddfffe7fdbffffbeffeff3bfdfdefffb3ffefffef7ffffffff7fdf77eedffffffbfffefff7ffbffbdfbffefefadfffffffffffbdfb6ffffffbcdbfe6fffdef7fffbfffffffafbfddfbfbfff7fffffffd7f3fbffffffffebfebbff7ff3e6ffebfff9be7eef7f7f9dffff7ff7cfefffffff7777bb77ffffe7bffabedffffffff7fffcdeeffbfff7ffffff77ffbfff3effb6ede7fffffffedfffffdfffcff9ff3bffffe7bffffb7bebff9ce6fff3df7fe5ddb5ff6fffff77fefdffbd77fdf6effff73fffdffdffb7f9bfa6dff7e7ffbfffbdefffffffffefffefff7fd9fbfffceffffffffdffefffffffdffffacfbfff9fffffcffbfcf7ffffdfffeffbf7eef7efffffff9d7ff6febf7fffbeffbef77d7f7fffe3fffff9ffeddfafdf7fffbff6fffff77e7bffffffedfffebcffeeefdf7bfbbff7fdffbffbff7ff7feffff3ffffff7ff77fffff7f6ff6fffffcffc9ff7ffdffdcfd7ffdffbffffffdfe7f7ffffffefff77f7ff7ffdd7ffff7ffffdfef7f7fddfdbfefd7fe7f975ffddfefdf75feffbfffffffffffff6dbfbebfddfffeff6fffffeddfdffd7ffff2ffffffb7ffdffdfffffefffff77ffefffffff7fcffdfcf7ff7fdffeffff7fdffbffdffffff9bf6cffeff9ffbfffffffffbffbff7dfedeffffdfffffff7fff7ffffffceffe7fdffddfeeffbfefff7ffbfef37dfff7ffefffbffebefffe7ff5ff5bfadfdfffffd7b76ffff7effff7bfdf77fdfffdfffeffdff7effffedfffbfbffffffffffffffff7faffe7fdfbffff9ffeeffdffdbfeffdfffafffdf7ffffff7bfffff37fffef6ffdffdfdf7dfffefbfdff7fdffffffbfffdfef7ffffffcbefffff3bffdffdeffff77ffffffeffffffbffd9f7f6ffffffddffbdffebffdfbfeff7fff7fffffeffbfffbf6bdfffeffff7effbe7ffbbefffc3fbffffbfdff9ffee7ffffbfbffffbedfdfbfffbfbfddbff7dfeffcffb7ffffff5ffffff5efffefddf7def7afffffedfffff9bfaffe9f7f7f3fffdfd5fffff4fffffe7ef77fbfff7bfffffffd7fbfffffff7fffffdfffff3fffbbfffffdfffefffffefbefffffff4ff77fdefbfbfdffeefd7fffffdffdf7ef67dffffffefffffbffdbdffff7ffeffb7fe6feffefdfbefcffffffdfffdbd6ffeffdffdbfefffff7ffffddfffffffbff2dd7dce7ff7fffdffdffa3befffdfefffffffbbedfebffbffffffdfefffbfffffbff7def7fe9dfffeff6fe7f7ff7dfeffefff7dffffffffbffffffffdfffeef9fffffffff3ffeffefffefff7ff9ff5ffffdf7fdbfefdbffedfffbffd9effefffeffbffffffbff4fbfbfdffff7fbbf7dfdffffffffffbdefffbbedbbdfffffdf7f5bfefffffbf7fbbfdffbfeffff7bffffff5f7fefbb7ffffff7ff7fcf7df77d6fffffde3effefffffffffdffffff7fffdfbfffbdf7f7ffffffdffffff7bfebfff2fbbfffbdffeffabffefff76dfffff7dfffdfffbf7fffdfffe7dffffffedfbf7fffffcfdff7ffff7ffbfbf7effffbbff6fffffefff7f7f9fbffff777d7fffbcff7fffffffeefeffbf3bfdbfdffeffbfffdffdeffb7ffbf9ffddffc6f9fb7ffff7fbff9bedff7feb3ffbffffffffefeffbbe7ffeffdffbffddffefffffffffbfffffffffff3dffffffff7ffefff7efbfeffffbfffffff7ffdfffeeff6efffbffbbbeffffbffbdffefdbffadf7ddefdfb7ffaffdff3ffeffbffffdff7ffdeefdeffeffff77ddffefbbfefff7d7dfff7fffff7fffffffedf7fdfffff67def7ffffffffffecfbb7fdfff7ffef7fffdfefeffbffdff7df6ffffefffff7fff7ebfffffdffffdfff77fbedeefffffffffaffffe9bfffffbff7ffff7eff7bfffefb3feddffffffffeffffffffffffbffeffe97eefff7fdfb7effff77f7fbefcffffffffbaffff2feb9ffffffffeffebef7ffffdfffdfffe77ffbfefffffefffbfe7fffffffbffff7f7ffffbfffffffffff7ffffff7befffdbfff7edfffffdb7ffffeffa7fbfecffaefffbffffefffdffff6dffdedf7ffffd6fffded6fdfbfff9fffefff77dfbff7ffffbf7fffffeffa663bffdf79bf2ffffffbfdffef7fffffff7eff77fefffffeeff7fff7fcfffffdfffdffadfbfffff6fffffffdfffffffff7fffffffbffefffddffeffefddfbbffdfffb7f9effeffefdffffff3ffebff3ffddf7fdb7fefffbffdbfffdf37deffdffefffbffffbd6ffeffeffbffddfdbefffffffdfff3de7fffbff5fe6fff7fbffe7ffff7dffdfffffff7fffffffcbff7ffefffffefffcff5ffbffffff7ffb7ffffdffe6deb7dffdeffce7bfffbbbedf9fffffdfbffaf7eeffff9ddfffe8ff3ffbbfdffefbffffa3eefffefffb7e3defffcfffffefbde7ddff9fffbbbdfbcffafffffddefe7f7fff9fdffd7ffbf7dfbafdfffef7fbbfdfbe76eeb7fbf9fffbfff7ffffafffdf7fffbfe7dffeffdfffffefffeff7f7ffff7ffcfdeff37beffff76bfd1fffffdcffffffdfbdeffed7efdbfffffffeffffffedfffffffffffbffeefdffffbbbbdaffe67fffffcdfffffff7b7df7ffffbfedff6fffffff7ffbfdffeefeffffffdffbefdffffff1ffefffffffff9ffddffeffff76fdfff7fdbfffefde7fff7ff7fcdbc7ff7fb5bfbfffe7f7ffffffff6efbbffdbfbfffdeffffdff7ffffff7ffbbff7ef7fdf7fffffffcffdb77fbffffdfff7efdf7fffffef7f7ffffdfffffb7e7ff3ffffffffffff7fdf7fff7febeffffffff7feffdfffcffffffff6cfffff6fffffdbbf7ffe7fffff7fffed777fbfffbffffffdfffffffffbfffbfffff7ffff77fffbbfffffffffffeffffff7fe7bff5bbffffb6fffffdefdefffebbdefdf7f7fb9fbbdffd7fffffffd9ffeffffe7fffddfdff7ff7fbedfffe7fbfdffdefd7fff7ffffdffbef7f7ffbffefffbffffffff9fffeed373fffffffffbbf7ffff7effe7fffbfcfd9fffdff8ffb9f39fb9ffdffffffdffbfedffbfff3ff7fffb7dfdf6fdffffbfdffdfff7fdffffffffffff7fffeff9feffffbffdbffaedfef7ffffddffef7ffbfeffff7fffffbfefffffdbffefbfffffffcffdffbffa9fffdffd7fffffeff3b7ffdfff7ddf7ffffffffffcf7ffdbfffffefe77fffd9ffeffffffbfdbfd5effee9fbafffb7f7bffffffff7ffff7f7ddfbefffffffffffddcffeffdff7df3fffaff3bddffe6fdfbff9fffeffbeffddbdeffd77efff7b7cfffedfdfffffdbfafffffefbff9ffffeffeffffffbecdf7fbffdfffe7fb7afdfffffdffffdf37dffdeffef7dbfefbfeeffffeffb5ffddfb6e9df7fffefffff7dffffcfefffffbdfffdffff7fcbfefffffb7ffffffefcbfe9ff7bffdff7effff7feffff7ff77f9fffffffffffbffffffeeecdf3bfdfdbdfff3bffd3fffffff3fffffffdf6ff7bfffffffffffffffffffffebf6eff7f7defffffdffffdc7b7ffffffffdbbfcfffffffefd9fbffffffbfefff7ffefffffdffdfddf7febffffd7ff7f7ffffffff7fefffdffdfffff3fffbd9fffffffffd3feffff7dffff7fffff67ffffefffffeffff7f5dfffdfff7effbef5ffffeefff6ff5bfffefbbfdfb7ffffffefffffcdffffdfff97fddfdeffd3fbff3feffdfbfffbfbffeffe7ff3ffefff6fdff7ebfffffffdffefbfffffeffff3bbfdffb2eefff7feffff6efbf7ffffffe7fffffbbfeffffdefffb7fffffffdff7dfdfffeffdf7f5ffbdffdef7ffffffffffffdffbfffff7ffff7ffbfef7ff7fffeffffffffed7fffffbffb9ffff7ffff2ffdff7ffdff7fdffeffffb7ffffffefbbff7fe7fefff7ffdfbfeffefff6ffaf9dff7fefff7ffbddfffffff7fffffffff7ffffaeeddfeeffff7fcebeffd7f7ef7fb7ecfd7ffdbfffdffff3fffff7fffffffff3ffff6ffffffffffffdd6fffffbffefdf6ffef77ffdffcdffffffff7ffebffbefdffd7dffff7ffbfff9ed73ffdedffdfbfe7f7ffffffeffef9fefdbffffbeffffff7ffffeffffff7ff77ed7feffffbffffffff779a7fdfdf7fbd7ffeffdedeff5dffbf9fffefd76ffbfefffefffffffffdbf7ffefeffdfffeffff7ffffffdfeffefbfefebfefffcff9bfbfffdffbfffffffffbef7bff7ff7fffeffff739dbff4ffb7fffffffbbffdfffffbfffbfeffffefff9fffdfffbffbffdffffffdbf9fdcffffbdffffbdf6fffffffdfffdfdffbffdfffffffe5ff3fffdfffff3ffffe7ffefffbf7fffbffdeffefdfffffffbfff7bfffefb7ffdffffffffff7ffbfffff6dffbffffef3effffbfff7ffffefffffff7fbbbbffdeff7ef9f7effff7cfefffbdff67effff6fbfffc7bce7fff7efffffefffbbfeffff7fefffbf9fff7db77fddfbfffdf7edffbf4bff7effbf7fffbfffefdffffff6feffffffefffefb76fff7efffdffefb7ff9fbfdefffffff1bff7dfbfffdffbffffa7ff7ffdfffbf6ffffffcffffffffff759fffdfb3fedff3ff9ff77dff7e6fffffcf7ff7ffffffdffbeffffffbfffefdff7defaffffffbffdfdbffd7ffeffffffffffdfff73fffbdf7fffff5fbfffdffff7fffbd7ffdf77ff7bfddffffdfbffbfffffffffffdfff7df5ffeffffffffeffff3bbbfffff77ff7fffffffcffffffbffbffbffff7f7f7bbffeffbfffbffdfceff7fef3feffff7cfffbfdfdfdefdfffdffbffffff777fffefff7ff7fffff7ffbefdfff7fffffeffff7fdbfeffdf7fffd9fffff9f7fffbffffff3ffffff6ffffffffefeffbfbffffffffff3fefffffcb3ebffeffe56be7edfffffdfffcffdffffff7efbffbef3fff37effff9fbffdfffffdffffdfe7fff7ff7f7fffffddff3ffbfffffffff7fb6fdbbef6ffbff7bffbfefbf7fff5ffffef7ffbfbfffffb6ffbffffff7f6ffff6fbabf7eff7fefffffffdbfffddf5fedfffbf77fbfffbefff7fe7df9ff7ffd7fdfff7f9ffbfff9fffffc7f7dffbffffff7dfbfffbbfffeefff7fd7b7faef6f37ffffdff7ffffedefdbfffefbffdbffffedffbffffbff5fb7efffb79ffffffffffffdfffffffeffffffdfffdfffffdfffff7fffff71fffdfbffff76bbdfffffff6fffffdffdfefd7f7fffff5dffffecffbdefff3ffddffffffeeffffbff3fffbfff7fffefdfffffffdf7befffbf7e7dfb3dfbdefbffffffbffeffffeffffffeefff7fffdf7fdffff7fef9f9ffeffffffffffffffbfe7bdb7fff96efeff9fffffceffff7bfbfffbfeffefffb9edff7fffffb7fddfffff3ffbffffeffff6fddf97fb5f77ffffffebefffdfdfffb7fe5edfff7dfffffafef7efff6afdffe7fbfbfffff7fff73fffb7ffeffffffbfbfffdffefffffefdf6ef57efbefdffbfd7fffffffffefff7beffffb7e6ceff7fffdf5effffffff5f7dffb7ffffba7ffffffffbbfffff7ffbffeffbffdffbfffffbfdfbeffffffffefffff7df7fcffdffedffb7ffffbffcef7fffbfefff7fdfff37bfdffdffffffff9ffcdffbefdffd7fefb7fffbfffdfa7ef7fffbfff9fecfffffddd7d7ffb77ffbfedfc7ffef7aff9ffffff9fffbffdef5ffffffbff5bffff75dfffffff7fdffefcff7ffffff7fdffeffdcffffffffed7fffffffbffbbf7ffffffffff77ffdffffbbf67fdff76ffeff9fff77dffffffbcfffffef7bbf7dfe7ff3ff7feffff7ff3ff7bfffff3fdf7ffffb7fffffbfdffffeffef7efffff8ffffff7fffaffdffdffff7ffffffffdebbfffffdffe7fdf37fff7febff776ffbdffbff97efbfffffbfeffff7ff7fefffeffffbfffffbfeffeffbebfe7ffdffffdfdfefffefffbffcfe5fb377ff9ffffbffeffddffddf3fefdfbbfffff7ffb7feffbfffffff7fffffffdeffffbf6fffffdf7fff7bfbffffdf77fbffffffffe7ff77effbf7feffbfffd9fbffef7ffffddffe7ff7fdbffdf1fff7cffbfffffacf3befdffff6ffff7ffbfffdff7ff7ff3ffffbeffffeffffffec7f7ffdbf4dfdffeafffffe7f7ffffff3fffbfffbcffffffcfefffe675dffefdfefffffb7ffdff6ffba7ffffff7dfd76ff9ffffdfbe7fdfffeffefafff7ff7fffeffffffffb1fffeff5ffffe6dfffeffffdffb7bafdf1b7fddf7fff7ef7ffbbefeebffffba7fffbdeefe7ffffdfffeffff7dffffffbffadbffffdfe7ff7fffbffbfeffd7ffdbfeffdff9ffedf7dfff7f77fffff8fbbeffbfefffdff7effbff7bf6dffffffff7ffffff7ffdbfffefffffffbffdffafffefffffbffefff6e7ff7ffffbeefdffaffbaffffffdbfffffffdffdefffe7ffffffffdf7fbfb7fffffbf7bfffefeffffffffffbff7ffbfffffffffdffbffeffbefd7ffffff3befffeffeffb7fffbf5fdfffbfffffebfff7fbdbe5efffffffb3ff7ffefefffffdffffeddbffdffc5ffffeffffffffdffef1fbf7ffdffbffbbefffffedfd77fffbfffff7fceffffbffffeffeff9ff3dfd7ffff7fdb2fefbef7cffdfffffffffffd7ffbffeff3fdfffffffbffffdffbfedffff6fbdffefffeffff75ffffffffffef7ffffddfff77f7ff7fff7f7d3dfbbffffffbffffffffffeff6fabfb7fff5fdbffffffbffffffffedfffde7fefffdbfedbeefffff7bfffbfffdfb7effffff5fbaffdfbadfffef7efeff6dffffebfddbfdbfefdeb7fcffedfffbff7fdbffffffffffdfffdfffffffffdff72fdeffefecbfd7dfbfffdfffffdff7fcfffffffbdf5ff3ff5fbb7ffffffefff7ffff7ffff7fbffffeefffffffffbeffdfffffbdf7bfffff7fffffffffdd3bffdfefff5fffffdbfbdffffffffffffbff7feffffffdffffefbfe9bdfffeff7ffffb7fffffff7fffffffbfff7fff7ffffffffff7fdbfffeeffffffbffffffe6df7efffcffef7de7fbbbf7ffafbfffff75fff7ffffffffffff7ffffffffe7fefff7dffbfd7ff77fdfff9bbfffafdfffcf5defeefdbff9fffefd7fefefbffffff7effff77fffff6ff7bfffffffe7ffffffb7fefff7fffffffdffbfffbfffdfeffffdfbffffff5ddf7f76ffbfedf7ffffffdbfff9fffeffdffffffeefd7f79ffddfbfefdfffcfeffeffdfbfffffbddffef7fddffffeffe7dffbbedffeffffffffdff7ffff77ffbbfffbff3efffefffbfeffff7ffffff6dff3effff7dfdffffffff9fbff7fd7ff7efffff6fdffffdfdbf7ffffefffefeff7f7fffbfffffffffff7bffdfff7ffffdf7bfebf37ffd9ffffffffff7efffffff7ffb7ffffffffddefffffbf7ffffeffbfbbddfcf7fffaef79fffefffff9fffffdff7efffbfedffefffffbfffbffffff7f3bfffffff97ffdfbfcfff7fffb3ffbefffffffffffbfffdffff7dff7fddffffffff7fcffffff7fffffffdc7fffffffffff7fffefdffeefbfffdfffbfdffffffffefbfbdff5dfffffbbfdfffffefe9ffeff9ff95ffffffffaecffffdbffff5ff7ef93f76fdfffffde7ffffff7fff9f77fbfffbffffedfffffff6ffff9ffdfefeffbfffffbffffff36fdff7ffdbffbffbfffbbfeefffaf7fffeeeffff77ffbffffff6fffff2fffefffff3efbfffeefffffbfbbfffffffffffffdfeffffdf7fffffffffff5ffbdfeefbf7fffffdffefb7bffb7fddffeffffb6cfffffeffbf5ffefffeff77dffbffffffefbffff5ffe7efff7dffbbf7cfb75ef97d7f5effeffbffffbffccf7ffffdbffeffd7ffbfdfffbfbeff9f7edfffffdffffff7fffffbfefffedfffff7fffd7fff9ffffff7fedfffffffff7ffddfffaff67dffbddffffbff7fffdffffefbfffffffefeff3ffbdfffefffbfffffbffffffffffff5fffeffbff7ff3ffefdfbf7ddfedfd7ff7ffffffffeffff7f77bfbffffff7ef7fdffdcffeff9ffedfffffbfffffefefedfffff9ffdfdffff7ff7fffbfffedfdf7feffffdfdfffffffffeff3fefffbfefefffffffff5df7def5ffffffffe7ff7fefaebdff7f67fff7fefdeffefbbfffdfbfdfdfffffdff7bffffedfb2fdffff7ffbfe7fdfffffff7ffff7ff7ff7effffffff7f77f9fbceffeffefffffbdfffffb7effffffe7fff3dff79ddeeffefddfffddf7fdfffdfffbffe7fff7fffffffaef7ffdbf5fdfddfbffffefdffffffffdfbfbfefffffbfff6fddfffeffdefdffeffbfffffffffeffebef7ffffffffefbffffcfdf7ff7ff77fef7fff7fffcfb9fefffdeffdaf6effefffffbdffdf777ffbf33b7fffbfefffdbfffffffffff73fcffa7fdf77cffbfffffffefdfbffffffffdf3ffffdf7fe7ffffffffeffff7fffbffdffdfffffbfff7dfffebf3ffedbeeff9ff3bffdffffff7cfbfefff7fff7ffbfffdf7ffff7fffff7ff5fff7dfff7fdfffeff9fffffffeffbfdfffffffefffedfffdfebfffbdfdffffdffeeffff7ffbaffeffffffbffffffaffdff7fffbfffeffbfefffbefbffbfff3fffff77ffffc7fddbffffdbfddfeffffffbffcfbffefdf77fffdff7febffffff9e7ffffffffdddfb6bfb7dedfdbfcffffffeddbfdeffbeffdffedffff7ff7fffffffeffff7dbffffeffef6ffbfefffefeffffffbfffebff3f7fffffdeffdfffff6fffffffffbfefdefbffb7ffffeb9fffe3fffbffffcffdfffd9feffbf3ffffbffddfff7effffffdffffffefedbf7ffeffffffbfcfffffefffffffdf7fe79d7ffffcffddfffefdfffdffef5dffbbf7fff3ffffe79ffffffd537ffffeffffff7ffbffffff6feff7dffdffdffff7ffffbdfdcffffffffdfdb7efff7fffffff7fef7ffffcfff5ffdfff7ffffffeff7f7ffffffdffdbf7fffdffcdfbfffff6ffffff7fff3f7fdfffdff7d7fdffefffbffdffefff7fbfffff7befffffbff7ffdffffff3fffbffffefff5ffd7fe5ffef7f7fff7effbffffffebfbfffdff7fffdf7fffdffffbbff7dfffffdff5bffffcffbf7ef37fffffffefffbbfcfefffffffffffffffbfff9ffbdfefee7fffff3fdf7ffbff7befffefefb7bffbfdfeffff6fffffdffff7fffdbf6dfffedbfebffdfd76effbffffbbefbffefedbfffffeffffffefffb777ffffdffdffecff97efffdffffffbffbff7dffffdf77fbffbfeedff3fdfffffffef7ffffbdfdf7ffffffffdffffdffff98f7fffeff7ff3feefeffbffeffffffdfffeb7fffbbfbeffff3fffbfffeffb7ff9ff7bf9fffebffdfddff2ef7ffffffbfffdffefbbffdfff7e7ffbff9cfeffffffdff9dffeefe7f5df77fff67fff7ffeddffffffcbffbffefdfbfffffefffdffe7ffffbfffdfffffff3dfffe6efffefbbfe7fefb7ff7bfffffffffdfffffff77fdffffddffffffb6dfbffffcffbdff9ffffffbff7ffbfebdfffeffffffff9ff7bfffdfffd59cbfee3ffbfedbeefbf7bffffdffbfc577bfefeffdfffeffffdddfffeffff7fdfffffff3fdbb7dffeffafdfbfffdbffffffd7ffff1cff77fffffeff7febfffbf7fffbffffff3fefff7ffffffbfffbeefeeffffbfefddff7ffffb97ffbffbff3fefffbfefff7ffbbfffffa7fff7ffffff7f2ffffffdffefffbf1ff9fffeffbfbfa7ffffffffeffffffff6effbfffffffffdff3ff9ffffdffdff79ffffffffedfffffdeed6ef3b7bffbfdffef7edadffdfffff7ddbbafffe7fdeffeffeffeff9fffdfbdfeffffbfffbecffeeff7ffffff7ffcef37fefdb7fb7feb7fdffeddff7ffdffffddfbfedf7fff7cffffffffffff5ffff7fafdffffffffeffdf76fffdf7fff7feffefeef7ffffdff7ffdffcefffffffffeefbbfdffddfeeffffffbfe7dffff5fffbff7ef7feffefffffff7f9f7ffb7effbef7fffff7fdffcfffff75fffee7ffbfffdffdff7fff7cdbffffdffeffff7fcfbfe7ff7eff5fff6fffdfffff7fffffff7bbbffdfff7f7fffbfefffffdffffffdffefffd7fffbfffef7f7ffffeddffefefff7cffffffffbff7ff6dfffff77f7fffbff6fff7fffebffefffe7fd9f7ffaffdf77bff7ffff7efe7be7dffeefbfbf5ffbffefffffeffffffffbffff97fcffeefdfffffbdfffeffff69bfddfdffe7fffbffdffddebff7fdbfd77effffebbef7ceff77fd7bdfff7fffffdfffffeffdb7fdfffffffff7fffffdffffffb7efbfe9ff7ffffeefffffc6fff6fdff9f7fffefffff70ffffffbffbfffbf3fef7fffdffffffffffffbffedffffb7f977fdfbfdffffdffcfff5fbfff7ff5fffff77afbfb3fff7fefff7ffffde77fb7f71fff7f7f96fffffeffff7ffff7ff9fffefffff7dffffffffffebfd7fffbffffffffffde7fdffefbfdffdefffffbfffffdeff67fdb7ecfbe6fbdfffffdff7effffbfffbffffffffe3f5fffffefffe7b8fffeffd7f7fddeffffffffdbf7fefefffeffbff7ffffffff7fffff6fffb7fdfbf7fd4ffeffffffffeeffb7ffffeff7efffffffffdfeffebfebbffdfdf7effdfbfdfffffe77fb7effbffdfb7fefffbfcdfffffbffeefb7efbff7ffffffee63fefffdffefff66ff7f6f7d77dffff7f4dfb7ffff7fdffffbffdfffcdbd7dfffffffffefdde7fdffffffeffbffbfffefffffcffe1fbfbfffffffff7ff7ffdfdeffbff7ffffffffbfffffbffffffe7fffbfeefffffffabfdffdffffe7fbfffeff7ffeffbffffff5ffbff3ffbffffefff77fff3ff3fff7ffd7ffffffffffdffefff7fffffcfb9ffffffeffffffbfffff7cffafffff6fd59ffbdfffeffafffe3ff7fe6ff77fcfffffbeff7f7bf75dffe77ffffefbfefdffffffdfffeffffffffbfefffffffffffdffbeffff7ffff9ff9dfa7fdffffffb6ff6f75ffb9efffffffefff7feffff7efffefffefeffffffedfeefff77fffffff7fffe7fd3fceffff7ff3bfdcfffefdbfbfdffdfffeff77bdfffffffeffff7effdffff7fffffff7fffd6ffdffffecefbfeffffddfbef77ffffefffefeffeffeff7eedffffafffefffffffffbffddffff9ffb7fdfffeffffffff6fef77cf7dff3effd7fffffbffdffeaedd7ffffdffeffb3f7da7ffffefb3ff3ffffeffefdff97fdfffffffbfd7fffffefffbf9fffefbfffebf3ffedff3fffffffffbfffffbffdbffffefffbff7beafdffffbfefffffffffdbffe7ffffdfff4f7dffedffeffffff7ecdfb9ff37fffdbbfebfff7dffff7dfffdb7bfffeffffffff7dffdfffffffffdbf3deffffffd7be7fdffedfbef7f5fffefb77fffffcffffcffffbbfdffeffb7ff7fdffeffffbfffff5ffffffef3bffbfffdeffffffeffeefcf3effffef7ffd7ffefffef8fffcfb9fffffffeffff7ff5fbfcffffffffbffffffffffbfe7bf7ffffceffeffb7fdfffcff5dfffff7ffbffddffdffffdbfbeffffeff7f77ff5ff7ff77eeffffdfffffefd7f6fffeffdfffffffffefffefffffffdfffcffffdfffeffff7ff7fffffffdbfffefffbffff7ffddfbdefbffdd7fb7ffffcfffffbeffdffacffff5fffbffffff7febfcfffffeffff7fcfffeff9f7ffdeff7ffffe7fffefffffffffdfef7ffffffbffffffdcfdf3ffdfffffffff7ffdbfeefefbffffeffd9ffcfdbef7ffffdbfff7bfbbffdffffe77ffffeffeffefffffff7fdfffb7fdffefffdffbfff9fdffdfffff7fffeff7efe9fffffffde7fbffefffffdffffe7ffefadfefffbfffffdffaeff3fffffffffff6eefbdfdcfffffffadffdfffefff3fffff7feffff7fdfffffffff7ffbffdbff7ffbf7ffff3fffff33fdfbbdffffffffffbffffffff7fffddfdd6ffffefdfeffafffffedf7deffff7e7f5fe5dff7ff3bffd9ffff6ff7ffdfff7ff7fff7befefdbffcffff7fdec7fcf7f7fbffff7deffdbfbdffffe7dffffffff9fef7d77feffebdff7dffdbfffddefffdffbffffffff3fef9fff5fffff7ff8bffdffffffdefbfffef7ffffff7efffdffd7f7fffdffd4ff9f7fffdffbfeffff3ffedffeebbfe7fffbfffdf7edfffefffeffffffff9ffb6ffbfffeff7f7efd3f77dffffdfffbfffafeffd2fffffbffefffeffbf7fdfeffdffff7fd3fbfdbeffdffbffdff7fffbffffbbdeeffe7fffff7fdddfffffffffdffedcf76dffeffeffbffffbbefdbff7fff9ffdffffffbfffbffffffff7fffdffb7efff7ffbbfcdfafffeffd3f6fff76fdffffddbf7ffffeebbf75fcfffbff9fffdcffff5bfbdfefff6fff7ffdddffeefd7ffbffdf59feffffdfefdfffffbf7fff75fd9ff3df7ff6fffffffff7f7ffff7fdfffeffef3fffff7efffffffefffffbfffdfdfff3fffdffbff6ff77ffdf77df7feffffff6fff7fdffb9ffdffdffffffff9ddf7ffff6dddbfffffffff7fbffcff7feffffbffdffe5ffffeffffecdffffbffb7effeffbfffffffffefefff7bffdff1cff7fbff7fffff777fff9edfb7fdfbfd7fffbfffdfbfbfbdffddffeffff77fbbaff7ff6ffffff6efffffbffffe7ff7fffbf7fdbffef7fd7f7ef9efffef6ffffffeebffffbfdefdbf7bfefbf5ff73ff7ff7ffffff6fffff6ffaffffffffdfbfdfd9bffffffffdbfffeffffcffffeeddf7f6fbfffffeeefff7fbefff7fffffbffbffedfffb7e97f77d7ffdffdbfbfedbfe9ffffffbffefb7befffffff7de7ffddfffbe3fffffb7ffdbfeffbffeffbffddfbb77dffeef37ff77fbb76ffef7dfffffffdde7fff3fffffffedff77ffffdeffffffdffffd8bbeffffe7bffdffffffe7bbfeffafff6dff7fcffaefdffffffeffeffffeffffffffffffff9bfedfbff7fffdfefbfffff977fbf3ffffff7ff5fff7fbf7df7bf7fefffffffffffff7fecfff7ffdbfdfefff7fffbffdfb37fb7fdbf7dfeffffbfffebf7ffbf777edfcfffffbdfffffdfffefffffdfff7fffdf3773f76dfefff7ffffffffefeff7bffeffdfdfef7fdff4efeffffe7dbffdfffefbffffffdfffffff7f7ffbfeedf7ffb97ffdef7fd7fffffeffffeff7fffbffffffbff5b7ffffdff95ffffedff7fffff7bffffffdf3bedbbebfeffe6ffff7fffbfffffbb75fdbfefff77fffffff4ffbfdfffeffdffefbffffffdc6fdfffffffbfffdebffdffdfffefffffdfffebefffdffbffdffffffbfffbbdfff7fbfbf7fffefdfffefff3fefffffffffdffbfffffdbffdfffeffbffffffbf5bfffefbffffddfdf7effffefefffeffd37fdfbfffdfffff7bff9dfffffff6fffffffffffff3ff7edfffefff77cdffd7eef7efddfbbf7df6f7fffffffff7fff7bfefb76ff5ff7ffd7ff7ff5fef5fff4dfbffffffeedbe7fdf7ffbfeffcefff3fdfffdf66fdfffffbefe7ffff7dfef7dffff6ffbfdffffddfdbfddbfefffafff7fd7fddfffffcffdfffdffefddffdfbf9ff7fffefbbd7fffdef7dfbffffff66f7fffffdfbffffbffefffffbdf7fffdffeffffff3affffdfff7cf7bffdf7ffffdfb7ff7bebfeffffdfa7fdfffff9ffffbbfff5cf3f7fffffffffffff7bbffdff37feffbfff7fe7ffb3ff3fbeffffe3f9affdffdbffff75ffdeffeffb7edfbfb7fdf77f7fbbfffefff77b77fdfffffdf7bfbbcff7ffffffdfbefeff7fbffbffddfff7ebffbbf7df7fefbfffdff7fefdfffffbb6ffdffebfff7fdfffefdffffbffffd5fdbe7dfbffffbfffffbfffffb3ffbff7fffffebdfffeeffbfeefffffe47fcffbfffffffffdbffefdbff3fffff7fceeffadff7febff6ebbfffffeffffbffffff7effbfffdfffffffff5ff9fbcfff6fffff5ffffffaef3fffd9fffffffbfeb5777ffefef7bffefffefffdffdfdbefffffd77ddf77fffff3ffdffffffffff7fbffffff7ffffffbff7ddfff7eefff6ffeffff7dbffcfff6ffbff6ffa7ffffff77ffdfffffb57dfffeefffffebffcffefffffcfffffffef7efff7ffefbfffffffff7bbefff7eefff7fffffffefffcf3b5fddefe6fffbfefffff7b7fefffefdeffbf7dbffffdffeffffffafff7ff7fff7eebfe7fefbfdbdaffd7ff77ffffdcffffeffff7ffdfbffd3ff8ffffffdefb7f8fff7ffbfffffb7ffffbffefff7fbcfbff7fffffffbffffffffebf3ffdfefffff7ffdaffff67f77ffbffeffff7fdffefdff7fffff7fffdeef7f77fff7dffdfff6ffbbffddbfebeebfffffb7dfffeffffffe5df777fbffffffff7ff9fffff9ffd9ffbffffff7fdff77effdfbdffbffbfffffd3feffff7febbfffffffffd8f7dffff7fef7bcffefffffd3bedff6ffdfbbffeff7eddbffffff3ffffefff7fff5dfeffffddbfcfbdefdf7ffffddfcfffdffffbfffd77afff3bfffff7edfffffffffffdfb7ffffffbd6fb3ffdbffefff7fcfffffffffffdef77ffdffebff7fdffb3bfffff7fdfbbfdbe7fdfffffdff7fefebffaf7dfffdffffffbfedff7effffffeb9dffff7fffbffffffffbeddffeffd7bfffbd7fffffeefffefffbfff4fffefffbfffddefffffff7ffb7fff7fdbfeff7fff7bffbdbdfffffeffff7edff6ff9ff7fffdf7cff9fe7bffffffff3bfffffdff7fff7f7fe6ffffeff7f7fbdfffeff7ffefbe7fffffbffdffaffbd7efffbbffffffffef7fdffdebfff77ffff7dff3efff7fbfbffeaffff7cffffffd7dff7fff7fff5ffdff3ffffff7fffffffffffefefb77f5befffbfffffeffe5bff7ffdffffedfbfeffffdafffffeff7ffbffedcf7ff7ffdffdbfdfeff7f7ffffffeffff4ffbbffdefceffbffdffbdfefdffff3fdffef3ffebbffffffcf7ffffbdfeffdfffbffedfff7dfeffffdfffefff77fff6ce7feffffb7ffdfbffffbffbbedfffffffffffb7ffffff7fdffce5ff7fdbbbff7fffcff77ffff99fffff77e7bbf5fd3fc77f7ffcddfffffdfffdfffeef9ffffffedfcff76ffdffcebbfffdffbffdfff7ffbfffbff7e6ffffff5bfffdff7ffff95fefdffefffee7fdf7ffff63fff71dfffedfffbff1fff3fffffffef7fffff7ffdfff7ffffffffdbfedddff7ff66efdb7ffe7bffbffddfedffbfdffff7fffff77f7bfefff7eef3effd8f7ffffbffffffeffffffefdbf7cffffffffffe9ffffdff7f7fffffcfff7fffb7fffcffeffbfffcfbff77fffffffffbeefb7ff5fffff7fff67fffefff6fffff6fffdfe3ff77fcbfeffd7ffefdf7faffbeff7ffcfff5eff7bfffbbff8fbcefbff9ff7ffff7e5fffbbdfff77f3fffffeffefb9ff7fb3dfffeff7f7fdfffffffffff7ff7bfe7fff7ffff7bffffff7fff8effbffff7fdfefff9bfffffffbbffdeffffffee7fbffff77ffff7dfbfffffeffffffffdffbffffeffff3bffebffffddfffebffffbffb6fdbffeffddffdff77ffffedd9bffffeffbfbddf7ef7d7fffbddefdfbcfff9ffdfffffffffcfffef7f7fbdfdff76effbf3ffbdff7fb7fefff6ffe7ffedfffffdffeffffbeffdefffffaf7fbbfefdfefaf7bfffbfffffdfeffffbffeffffefbfdffbfffffff7feffdfefefffffbfbfcf7fbfff7bfeedfe77f7bfefffff7ffdbbf7fff77effff7afdffffdfffdfdfdfefeffffdf3fddffffdff3ffadfffefff73bffffffffa7dfbfffdfe5fffff3fbbfee7fcff6f5ffffefbff7dbfffffffffffbffebff7ff7bf7fffbff7dff7edffaffffffbff5ffffdff7fc7f5fefffbfffffefff37ffdeffe7bffffff77efdff5fffdfefffff6ffffffffdf7fefbbffffddfff9fbfffb6fffff77ff7ffeff7fe7bfffff5efbef9ffedef7dfffffffdfffeffff77fffdfbefdf7f7fb7cfffff7ff5fe69fffbffffffdf5dfffd73dfbfef7c7ff3affffcfdf7ffff797decfaeeffffefff3ffdff77fffe77fffffdffffffffff7effff7ffffefff7ffdf7aff7afffffd7fefff7ffbffbffffffffebf735bbfff7ffefcfffefdd3eefbdb7fefbf7fffffdbfffbfdfffe6ddbffffbffbfffbf7dbfffefffbfefbffdfff3fffffff9fffefdffffeffffffffbf7ff7f6ffff7ffffffffffbffddf67ff7ff7ffffffbfbfffdfeefbfff5fff37fdfffffdff77ffbff5dde7f77ff1fffdfffdf7fffbfffefffefbfbbffffff7fffffffffff7ffbffcffddfefffd6efbf3fdffffb7f7bf7fdbfeffbffbdbdfefedffffffffef7ffefffffcfffeeef7fdbffff7ff97fbbffbdf7effefffffbffe7af3fffbfffbeeeffbdcffdffc6ffebe5fffffdfffafffbf7cff7ffffffdffffaedfffffbfffff7ff7fffdfffffefefff7beeffecf7bf6efbfffafffeff7fffdffeffffdf7ffdff7fffff73ddffeffcb77dbffffffff7fffffeffffffffff3fdffbfff3f7ddf7fffaff7fffb37ffdb6ff7fffeffedffdfbffffe7fefffffffbfe76efff7ffff7fffff7ff7ff7f9fffbff7ffefffdfffffbffffffcffffbfffbffc9fbfffeffefbffe80cff7feff9ffbbff7ff9bffffdfefffffdfebffefb73effffbfdffeedffffcefffffdfffffe8f3fef9f7ffbffffeff7ffbbf7fff6ff7ffbffdfbefefffffffff7ffdff6fcffbfdcffe3fefbfefdfffebbf9fffff77fdf7fffdfffeffffeff7deeffefeffbdf7edff6edfffeefffffefbfff7ffbfffbffffebfeffdf7effbdff7ffff7df7fefffeffefffefffbffefdfffdf3ffffdff6ffb7fbbfdfffffffffbffffffffefffbbffffffffffffffdfffffbf7effffffffffeffbfb5ffdffebdffffdbfffef77ffbfdffffff7fef3fe9ffffff7ffffe6ff7fdbffeffdeffffffffbbffffffffdffdefebfbffef5ffff59fffffb7fffff7ffffff7fefefdfdfeffdf7ff3fffeef1ffddfffffdff3ffdff67ff3fefffffffff6ffef7fffbffffeffbfe5fffffeffeffffffaef97ffbff7f7fbfffffbeff3ff7fef7cffcfbf77fdfffff73fdefbffff5f7afdeeffffffffddffffffe7bffbf7d9ffffffffffffbdf7fffee8fffffffff6fcff3effbffffffbffdffbcffbffcff7ffffebf3fffe4dfffcfe7ff3fffffefff7ffffffffeffe7fffb3ffce7f9ff97bffd7bfdfff7f7dfffefe7f7fbfffdffff77edfffedfff6ffdff7fffdf7fd7f7ffd7ffffdfffffffdffbfffff3fffdfffeffffffffbffeffb7ffffdffafffeffdffdfefefeafffeffdfe7fffff7ff79ff4ffeffffbf5febdef7ffffbb9ffefff7ffff7feeffff7ffbbffffffffffff1dddffeff7ffd79cffffb7efbfb6ff6ffffefffedfef7eefffbfc9fdffff7b4ffdffeebfffffbffeffeff7fffbfffd2ffe9ffb7f75ffcdf7befbbff7defcfffbfbfdffffedffffdffffdfffff9ffffffeff7ffdfffcffffffbfffffbdfffff7fffffff6efdbffffbfffdfffefdf3fffdffff7fbbaffdfffff7fffffdffebff7fdf3befddffef7ffffdfbf7fdffffffaa7fefff7ffff7fffff77ffdffefff7ff73fffddfffff7ffedffff7efff7ffdbffffa7fff77dfffdf9effbfffffbffe7dd3efffff7fff7fbffb7feffee7ffff7bfdebee7fff7effdeff7ffb7f9ff7dfbff6ffbfeffff7fbffbe7ffffdfebff7ff3ffffdff77fffffffffeff7ff7ffdff6dffbffef7aeffff7beffffffdfdfcfff3befffefdefffdbfb7fdfff7fddf7ffffdfddff7f7b9dfeffdbfffffdf7efff7ffffafffbf7fafe7ffbffffcf7f7bfb1feffdf7efffdffffe7ff7dfff7ff7fffbff3ffffbeff7f7ff7bbdfffd77ffffffdffffefff7fddbfefff7ffbf7ffffffffed9fffeffef6ffbb77ffbfff7fffbffdfdffdb7fffbfefffffffdf7beffbafeff7ffffffffff7fffebbdfffffbffffdbddf7fff8ffffeddeefff7ff7ffbfbffef7befffffbeffefffbffdff7f7fffdfffbfbf7fffffbff7ffffff3ff7f7fddffdbfb3fffffdffef7ff9ffbffdfbb6febfffffdf775ffbfffffffffffffed3fefffffdeffbffffff7fff99fdf8fffb7fdfffefffffffffff9ffffcfff7fffbffffffffbf7eefffbfd3fce7faffcfdffffffffffffffe7fbb7fdfbf7ff7fffffbb7ef77bffbd3ffdffebfefff6fdfffeffffffeffe6fdffe3fdddfffff6fefffbfffff7fffbffffffeeffff7bfe3ff7fe7fefb9ffffdffffdff36fff6ff6fdeffdffffffffffffdffffff7eeddffffdefefffbffbffcf6f7ffefdefff8fffffdfffefdffbf7f7f7eeffde7fffffffbfdfdd7fffdfbfffffe7effffefff9feffbffbd7fda7fbfffffbf7fedfeffbf77efcffecffdff5ddf7a7fbfff7d7deddfffefffdfffcffefffffffffeffff7bd6fffbddfbfffffbff7effbefbfeefbdbffedffbefdfff7ef3fffceffceffbbfd7fdffdefff77bdbeffbeffbfef7fedeffeefffdffffdefbfff7ffff5dfff97ffbffdfffffffff5ffdefd7fbff7fffeffdbffaf7ff7ffffffef9f59fcfff7fd3ffffbbfdff7d6fffbfbdd3f7fdf7bfffbfbfff97ffdffffefffffffffcdff7dff7ffffef7f77df7df7bffffedd7ffffffffeffefefdfbfff3ef7fff1effffffffffe7ffffffeff7ffdfffffff7fffffffedfe6ff9ffdffff7feffbffdffedefffe5fe9dfffdfffffff3bffffefffef6fffffff9fdf7fd7ffdfdfffaffbffdffffefaf7bdf3ffffff7ff3bffffdffd7ffffffdfdefeb7fffff7f6fdbfffffbdffdefff7f9fff5ebfffffff7fdffe77efbffffbffeeffffebffefff7defffdfbfffe6ddf7bbfffffffff3ff7fdbfffdf7fffdee7fff6fe7ff7ffdbfffffffeeffbffdfff6ffe3f6efdfffffffe7cffffffbfffffbffffff7fffbbffffffffffbbffffff7fffedffefffefff77ffbdff9ffef7fffb9dffbfeffffffffffbdbb7befff9fefff7ffdffffffbfffffbffcfff7efd7ffffffffffffffb9ffdffbeffffbfff7ffffffbf3ffff9ffdef7dfffe7dffd97fffbffffffeff7ffffbffffffdfff7fbf6ffffbbfff9ffdd3bf7ffbbfdffefffffff3ffffffffffefffa7fbfff7ffbfffeffefffffbbffdffdfbf7f3dbffffffbf7ddffffddfffffff7ffdbffffb77f7ffff6ffffffcfe7df79fffffbfffbf7ffffffffcbdbffffbfffbffffffff773ff7fdffe7edffffffdffffdfe6cffbf7cdfff6f8fff7ff6fff7ffbeffff7fffb3f7f6fff7fffffdfb2cdfeffff5ff79fefff7edffdffbeffffeff5fef77efdfffebfb7fff2feffbfffcfff7fdffffdf9dfdf7fffddff7efffff7f7bffffdbb7fbff3fdffff7effffffbfffefbefffbf7efdffffffbfffdbfffffffffffb7fffeffeffba75ffffdd7ff7fffffffffbff7fdfffeefbffdfbbddfef3fffbffecfdeebffffffffffefe7feffdffcf7fff7fbff7ffffffe7f3ffdfbfefbe7feedfbffffff76dbf7dffff7f7dbfefbfbfbefffbff5bfbffff37fbbffdfffd77fbf7ffffffffff7ffdfffffffff7fffffffffbf7fdfbffd7fffbfbfffffefedffffffdfbf7eff7e7fffffbeee6ff9fffcfdfefffbdffdffffdfff7fdffdfffffffffbbffe9fffffdb7ffbdde7dff7d7fbefbefbb7e9fffffdbffffff96fbffbef7fff96fffefff7fffffeffdfffffeeb3effbfffffbdffdbdfcffbffc9ffffdfff7ffdfff7fefffbfdffdffff7fff7fffff7f9fcd36fffbfffcfffdeffbffdfefffffffffddff6ffbffdffffdeffeffffbffdfdffeef7ffeefff7fbf77bfffefff7bef7dffffffffffffdbffbffbff7ffffdffffeff7f77fd6feffffefffbfeeffbfafffffffdfb6ffbffffdfdfeeff76ffdfe5ff7fffeffffeffe7ff5fbffffffffffaffe7ffffeef7f7f9fbfdef5ffdfefbfffffffeffffdfbffffffffffbd7ffc7ffdffffffdffeffdfff7fffffeef6efffffefffff7ff37fddffefebfd37fefdefffffdffbefffffffffff7fffffffd7ffffddfbffffffffffbfefff7f7dbfffffeff7dffffff9eefff7777ffff7fffff7fdffefde7bfffbbf7ffb7ffbff7ff7fbfe5f7fffdffffdffdffef7fef7f7ffbfdeffffff7f6fffff9bbfefffbfffdbffffff7b7ffdfffff7ff3bbf7fffffffff32fffffff7fff7fcbbfffdeffff7bfffdffffefff7bffffffefffffff7deb7fffff77edbceffffbbffffdfeeffef6febfffddffffffffeffb7f7ffffff3ff7efefbff9fffff7fef7ff5fe7fff77efffffedffeefe7ffffffffffeff7dbf5ffddebffefbff9fffef7ff6fa97fdffff7eddbfbecff7679dffffdfeffffe7ffbfff7ff9ffffbddefeffffff9fffefedff7ebfefdff7fdffbeffddfc7fff77df7fffefffaef7bfedffe7ffffbff7df77f7baf5ef7ffffffb7ffffefffffffffffefdffffdb7ffffcffedffdfeaffdefd7fffffbf7fffadffffffffffddfffb7feb9fefcfffffdfffedfdfffdf7cfffffbefdbf7bfff9f4ffbb7ddfffedfeff7febffedbcf7ef7afeffff7eff7feffddeffff3ffffffbfdfbfebffbff5cffbff5ef7ffbfeffff3fffbfffd9bffffbfffdfff76fff7df7dffffffffffbfffeffff7dffff7dff7ffbfffffffff5cffeebfdfffcffffffffbfffebfdef7fffb5ff66fdf7fffffffffffffdbf77ffffffdffbf7bffffffff5fffffdffdff6ffbfffffffffefbefdfffffff7bff7ffe7fffbffbefffffffffedfbeeddfffbfff7ffff977cfff3fffffb7ffb7fffbffdec7fbdffbfffffaed7bfffffffffefffcdfdffffffd27fbfffdfffff7f7ffff9ffaefb77fef3bf7fffffffff3bff7ffffeffbf7de7effbdfffbffecff7ffdfb56ffff77bfffffffffefffefdffffffffb5febfbffffffe7fdbffeffefdff5ffffffaefddf7fff9dfedff73ffffbffdfff3ff7ffefffffebf7fffdfdefffffeffffffffff7fbfffffff7ffff7ffffffbfdfffffffffff7fffeefbfeffffffdfff7eeffef7fbfffdbeffeff5f7fdfffffedff7ffbfffdfbfefdff7dffdfffffff7fdffffefff76ffff5dffbfff7fe7fffffdfff7fe7fffffffffff9fffdefffcbffff7fffafddffd7ffdbf77dfbfffffdffefffffef7ffffffffffbfffdefffefdf73bfdffffff3ef7fffdfffdeffffffdfdf76ff7fdffefffefffffffffefdbfffff9fb6cfffff9fff2bffffeffb7ffdff7effffffffbfdffffff7fbffffffff777fffff9d7feff77efbff7f7ff33ff5bffdfffffffeffffff7fdfbffffffffbeff7fffffcff97e7ffffe3cfb7ef4bffdadd7ffffb3effff7ffffff7fffffffff7fffffdffbfffffff7fffbbeffffed7ddfffdffb7fffff7ee9efbff3ffffff7ffffd7fefbffddddf7f7ffffffff6febf7ffffffffffff7fffffdffff7fffbf79fffefffbf7cd9faffbff7dbfffdfffff7fff7af9ff7fffffeffffbfe5bff3bff7fdf7f7fffff7fdf2efffffbfcfbf7fef7f7ffbff9efb77eebfffffcff6fbbfffcf7fffffffff5dfbbffff77fffffffff67ffffedf9377fffffffffffedbbfefffdffffb87ffdfe7ffffe7ffffffdffffffff7fffbffeffffeefdbddffff77e9bfefffffefdf9ffdff7ffdff7ffffffefffbfffbfbfcf7feffeffffffdfffbbfdffdfffbffefffffffffef73fffb76eff6fefffffffbf7eefbffaffb7fffdfffefbfafdfffe7fff7f5ffe7ffeffffffdffeff6f7bdfffffbffffffffbfdf7ffffffffffffffffbfffffffff7fffffffeffff6fdff7ffdfffffebfedfffffefeff7ffffffee7bff7ffbffdff7fdffbffffffffffffadbfefffef63f7bb7fdfbffffef7ffdb7beefffffdfb7ffefff7edffffff7fdf7ff6ffffffffb7ffffdffdfff7f7dfff5fffffefdffffffff7efffffdfff7ffff7fffdf7ecfff7fffffdfdbffedffefffdbfeffdbfbffffeffffbff7ffefffeffffff3ffffb7eeffff3ffffecffff7fffdffdffbd73daef5fbf7fffff7ff9ffff97f77fdfffffffefef3bffdd7fffffb7ffffbef6bfdbffbfffeffffdbff7fffffffeffbfffff7ffffefff7ffc7fffffff9fffeefff7fff7effffffdffbffbffffffbf7effbdfffffef7ffe76ffbfefbfdfffffb7ffff67fdbfbfffef7dbffdfbfeefdf5dffeff5deefdfbfffbff7ffbbeffbbefef7feffffde6df6ffffbff7ff1d6fef7b7dffdff67ff7fbbfddffdffffff7fffdf5eeefff6ffdfe5fff7ffdbefffebffffdfffffffefdf7dfffffffffbfffff7bffefff3fffffdffffdfdffafeffb7f7fffeffff7fdfff7fdfb6fffffbeff5f7fdffdffbfffbfffffeddb7fcddfffffbfbfdfffddbdefef7fdffdcbcffdff7fffdbffdfbf7edf7befffeffffffffdefffffbef7ff5ff6ffb7fffffff7fdffefdfffdfeff7ffffffedfffffffffff7efffdf7ffbfbfffffaffdf7fff7ffffffff6bffffeeffefffffbffcfff7effbfedf7ffffffbdf7ff77ff3fffffcfddfdf7fffd7efdfbfffffff7f7fee7bf77eff9ffffffffefffddff7fffff7fe7ffdfeffffffffdfffdff3fdffffffefffffffffefdffdf7dbf7dfffeef7effdfdfffefff7fbbffdffbffffffffc5fe7fffbff7fbfffffffffdfdffffebffff9fffffd7ffbbfbef7dffefdbff7fbffffffd77fffffdff77efdffbfdf5fff7fffdff9fe7fff3effffbfffbfefffdffaff77fe7fb7bffbfefffb7efddb7bfdfb77ffffcffd6f7ef7ffedfffeff9fffff5effffffffb7ffde76fff3ff7fddde7ffffff5fffffe7d7f5bb7ffffef77ffbff7dff76ff3ffffdfdefff7fe79effefdff77efffeffbf6df79fffefff67ffff76fbfffdf7ff7fff5ffeef7b5ffffe7dffeffffbfffffdffdfffffbef7fffffffff3def9efe7ff3bfedf97dbffe7dfefffffbfbff9d6cdfff77df3bfcfffffef7f17dbfbedfe7ffdffafffffffffc3fbfffbedf7fbfebefefff7fffffffffedffffdfffffdffbdfffffff7be73b7deffffffffffff5ff7fffbeffeedf77ffd7ff7dfffcdffdcffffffffdfff6ffe7fffff7bfffefffbffedfff7fbfbdff7ffe7ffffebbffffd7ffffefbfffde7fdf7cffffffefd4f7fffffffffdfbffff7ddffffffffffffffffdf3fffffd3ffffef7fcfbff9ed7efffb3fdfdeefffffcffff7fafffffdfb7f6dfff6eff7f9fdffffffe7be9ffffff37ffffef7ff7fe6fdbf8efdfffffffffffeffffd7ffbfffff5ffefd7bf7ecffeeffffbefffaffdbfff7fbfbffffb7abfbbffdfffefffffdffdfff77ff7fdffef7ff7e5ffbffe79fefefdbf7fffffefffffffffffdd7fcfffefffeffff6fbffffffefff9fffffffffffffbefdf77dff77ddfcffeeffefffbfb7faeff7ff7bffffffebdff7ffffdfffff7fbfa7fef77fffffbdffdfe5df7ff7fffdffdff7effffffdfff7fddffffffefffefb9ffffe5fffff7fff7ff7fd7bffff7ffeffffffffffffffffffffffff7fcfffffdfffff7efef7ff9f7ffffffd777ffffffefdbff5bfeffcfff77fbf7fffdfffd7fbfffdb7fbfbfffff99feffbfff7bff8ff7fefbff7fdfbffecf7fdffbffe7ffbfffffeffefeffffbffffffffffff77ffdfffefbff7dfff57ffff7ffbfffffffefff7f7fffafffff7fffedfdfffff7dfffcffaff7fffbf3ffbbfffffbfbffff7fbf7ffffefffffff7ffbbeefbf3ff7ff3fdffceefffff9fbffffdbbff99ff7ffbfd7fed9fffff7ffffffffffffffdff7df7fffffffcfffd7fdffeffb9ffffbffffffbfefbfbffffbf7fffffebfdffdfdfeffdf9fffff7ffffbfdefffd77ddf7ffdfff7efdbf7dff7ffffbffff7deffff7fff9fffcffefffffbefdd7fffffffffbff7ffffefbffdefffffffdffffdf3bff7ff7fefbfefdfbff7ffffeeddfffeffffffffbbffbffddffbffeeffbdfffefe6b7ffffffefffeffdfdfeffd7fcefffffbdbfeefdfffffbbf7eff9ffdbbfeffbeffefbfefbffffff7ffbffffeffffffffdfffdffff7effbdffd77f6fffffddffffffbffffffffdfff7e3bffffeb7fbfdfffebdffffedfefffdffeff77ffffffd9fffef7fbffffffffbf7fdffdef9fdbffffdffffffffffffbff6efffdffffffdfa7ebfffffffdfffdf7fff9bbeffafe7fffffedef35f9fffbfffff7ee7ffffbdbfffff7ffff3ffedbffdfb9ffd7ffffd9f73db9feefcf3f7bbaefffbfeffffbf75ffffff7f77fffbdfdff7f5fbffffbffffdfdf5cfbeefdffbffddbf7febf7fbff7fffffffffff6fbffffffff7ffdffff8fffdf9fffbffffffdfffffffffbfffb7ffe3fefffe7bffbfeffff7ffffcffffbf6fddf3f5ff7efdffb77ddff3ffffffffddeefdfffffdf7ffdffffffffecfdffeffbfefffffbffffffffbfffdffffff9fffcfafffbdffffdfbbfff3f7fdffbfff9f77ff7fffffebfff7ffe5ffb7e9effbffbdf6ff7fffbffeef97fffeffff7dbf5ffffffbfdfff5fff7ffffffffff7fffdbbfffaeff7fbff7fff7fdfff76fffffe7ffbeebbdfffffffbfff7ffffffeefff7ffdcffffffffdd3bffcffbffffffedff3fffffbff7fffeefffffffffffffed7dfffffdfffffffb9feffeffff7ffffffffffffffdfffffffe72dffbffdfff6fffffffffffdfe7fef5df7fdfffef9ff7effbefffffdff9ffeefdff7fefbdff9fbfefbffefebbffffffbffffffebf7fffdfffffffffffd70ffddffdffdfb7dffaffff7fff59ffffe3fff7fffeefffecfbff6fbfffe7fbfffffffe6dfbeeffdfffdd7ff6ffffff7dff7ffbfe3fdfffffffffffffffffffffdfeffcfffffffffffde6fcfffdfffffbe7fff7ff3ffe7ffbfefb9f7fff7f7ffefffdfdff6dbfef7fdfbcffff7f7fffffeffffffff3ffffffdf7bf7ffdfffcfbffbfffbfeffffefbf56dfefffe7ffffeebd6ffbfbfdfdffbeffffe9d3ffffffefffffff5ffbfff7f7fffb9f6fff7f7fbfffffffefff7eeebefffbf7fffdfffeffbfffff7ffdf7ffff79f7effff6fbedf7fdfefedfbffffbffffdcfffdffbbffffffffff7bdbffffdf77ef7fffeefbfffbffeff7ff77ffbffdbfffeeffbbfcfbe7ff1f7fffeff7effeffdff6efbdf7fefbf7effdfffd7dfbfbff67fffffffffdfeebf7fffbfbffdfffff7fff57fffff57fb9f9beffff7ff7bffbefff7efffff5bfffeffffffbffbfffff7fffffff9fff77ffbeffebef7fffff7dfffffdffffddffffffeb7ffffffffffffffdfffffffffffffffbfffbdfff6dff3effeebfddfbeedffffffbffbffdffeefffeafbb7fffbff7effbef7fffd5ffff7ffbfefff77ffbf9daddd7ffffeffffedf7ffbbf7fffffe7fbdffef5dffdb6fffbdbffffdaef7fffdd7fffbff7bffffa7ffbf7fffdbfffdfffffbffffbf7efffeffcfdfffdf7ffefbffffffb6ff9ffeffff76ffbfffdfffffdfff7fefd76fefbe7ffffecffbffffbfafffeffffdde7fff3bffbf7bffbffeffff3fdbf7fffffff7f7ffefffefdfffffaefbaffd7ffef9dfffffffffdff7ffeeffffffdfffffbefffffeffbdffff7bf9bfdfef6ff7fffffdfffffefffdffbfffff7f7f5ff7fffdfeffbbbffdfdffffffffffffffeffffffdffddf7ff7cfb77ffdf7feff3fefffb7fb377fffbdf7deebffd7f76dd7ffffffddcdf6efef79eff7bdfff9fffffffeffe7feffff7ddffffffffaff7ff37ef7ef7ffffffffff7fdfffffffffdfdf7fdffe6ffffffdffffeffffffffffdff9febffdff7fff7fffffffefbfefffff7ffbff9ff7ef7f9ffdfff77efffff7ffbbfffff7e9bfffffef7ffffeefffff67f5ff6dfbfffffffd7fbffeffff77bffffeecffefbdfffdffefffffbfffdff76dffffbfffecff7f7efffefdfffc7ffff3effdefdbffdfffffdfff96ffffaffbc7ffff7ff6d9bbfefbf3bffff57ff7feffffffdfdfffffffeffff7f4ffdff7dffffdffffff97b7dfbb4ebfeffefffefffb7fef9f7ff73defbfffffdeffffffffb9f7beffffffffbffffdffffffff7ffbbf77fd7fcffefbedbfcfffffdfffffffffffff5fffaffffddfffffdbfbdffef77ffffff7ffffffbf77fffff7fff7efffbfffbff7ffdbfffffe77e7fbffffffeffff7ffdf7fedfffff7bfbffbffffeff3fefdf7fefffbffdffffffffedfdedfeff7efdddefff77ffeffffffffe7effffbfff7f7ffffefdbf7fdf7ffbffdf7efff7fffffdff9dedef777ffffefffffffffef77dff7fefbf7ffd9ff6fd7bfbff7f9ffffd7fdffefdfffefffbffdffffff376fffbfefdfffff7bbfedf7feffffffdbff7fdebffffff9fffff7fefbdfffefffffdffffffdfbbdffeffdf7fefbbf7fffffffffffffbfeffeefffff77fffff7fdff757dedffdffdf79ff7fffef3afeffbfdff77efffffffffd7fdffeeffeffeef7f7ddfbfffff7ffffef7fffbddffef3ffb7ffeff77f7bffeffbffffbbbfffff7ffffe7bfffbfdfff7fddffffdffb6fdffffffffefbfffffb9ffeffff77f79ffffff77ff3b9dffffdffdffffffeefef7ffffdf7fedbffffbfdddbfd7ffffdffdfffefb7fbdfffdb6dfffeffdeffd67fffdf7fecfffffd7befffdfceffffffbfffffc7fffffffffffe7e7ffffffffeffffffdffdffffff7ffffffff6fdffffffffdfb77ffff37fbffe7fffffffd7ffffff77ffbfffffff7fffa7f4bf6ffbffe6ffbfffffdbf7dbffffedfff7fff6fdffbff7beffffbffffdf7eefffffe7ffffdfbbeffffffffbfffdfffbffbbfbfb9dffdffef7fff77dffffffffffffdeffcf73fbddffeeff7fedbfdeffedfbedbfffdf3fffdfbffffff6fdfbb7ffdfbfffff37fbfffdfcf7eeffbffaffefeff7effffffecff2ffffffffdffe7f7fff5ffffffbff7fffeff7dfffef7ff7f9fff7fefff7ffffffffeb77ddfffffdfefffdffffffffef9ffeefffffff3f9effd77d6ffdfbfffeffdf7fcfbff7fefff7fff75dff4efdfeb7fbff7fdfbffdbfffffdffffffffeffdffffffffffffeefdff76ffffffffb3fe9fffefbfffffffbffbffbfff7ffffdffeffff77fbdb7fe7ffd7ffff6efdafdfe7effffffeffbf74df9dfffdf7fdfbf79ffdff7ff7fef7ff7ffffbffffffffeff7f9ff8cfdc7f9fffff7fffffffffde7dfffddfff6fffffeffff77f9bfe7df7feffffffffdefffffbffffffdffffffffffffffff3ffffffffffbffff6bdf7fffffffbfffbfbde7fffffff3fffffffffbffbffff7fef7eeffffbffffefbfffbfffb7fffffffffffeff3ffffeffdfddf7fefffefffffe7bfffdfff7fefff7bfdfff6fd7bfffffffdbef7fffbbf7fff7fff7ffffdfecffffffffddffdf3feffff75fffedfffbfffdffffffffefffffeffffffffff7ffffefffbff77fdfffdfffffedfbeffff7fffbdff7fefffffff7fffbfefdbfbfdfe7fcffff5ffffaf3dfffffffffd9fbfffbfffdfb57ffffff7dfffddef7fffffbfffffb7ffffedbcffe77f7ffdffbffddff5ffff7becfbff9ffffefbff7ffbbffdfbffffffef7fffffffbfefffb3edfffffdffffffffffdfffffdf7fefdfffd9ffffffedff7dbfdffdffff7ffffdefb7feffbfbbeffffcffffffff7fccffdeffffbffbbefaff3ffffd77fffbffffbfae9df7ffbfbdffff7ff7fdffdfdf7fddfbfb7ffff7fffffdf77cff7fffffbfff7fff7fffdbfdfbf7fffbfffffdffefffffffff7fffbffd7ffff5ffffdfffff9ffb77fff77fdffffffbff7ffffefffafffff77fddffff7df3fffbffffffbf7ffffddffff7fbfbbf9ef77efd7effffdff7fef7fdfff5df7fe7fdfffeeffefffffefffd7fd7bffedbffffffff3fffbeddeffee7ffffdffd77fff7fdff8ffff7efffbffdffffefffffffdff7cffb7f19ffffeffbff7bdfffffffffffffeffdb3bffdff7ff7ff7f9f7fedffffdfff7efdfffdff7ffbffffeffff5ffb7f6dfeffedf9fbff3fefffffeffdf77dff9effbfffffbffbefdfffbffafefbefb7ffeffdef7fffff37ff5ff6ffb7fdfbfebdf7fffdfffeeff77ffffd7beffbfff3fffdffffffdfb7f9fff1fffffe3f7ffffffedf7fbeffe7ffefff3fddfffffeff6ffbffbff3fffffffef5dfffeff36ffdbfd5fffffffbbf7fffbdbffd7fefffffef77fffffffdffaffdffefffffffeffffddef7ff7ffafffffffffb7fd7fefeffffefff7bcfffffffff9ffdfdf6efbf7cffdffffffb7efbbe7febfefdffffffbffffffefffffffefffffdffdff9ff7fffdfffff7dfdffff7f7dfffffbfffffffff7dfb4efffffffdf7fffffffcff6fffffefffffebffbe6fbffffb7f7fffbfe7ffffebbff7ffdbbefffbff7fff7fdffffffdfffffff7efffbf7cdffeff7ff1ffbfeffffffeffff7df7ffefffffffff7fdeaffffddffefff7fdfb7ffecfbb77bbffffffeeff77f7bdfffff7fffbff7fffffbffffbffff7ffeffe3feebdefdff7ffffffffdffffbfffffffbefffbffffffffffff37ddffe5ffffefffbffdfef77fff3fefbffff7fefffdf6efffffeeffffedfbffdfbff5ffffefffe7f6df77ffffcdffdffcfffff7d7fffddffd7ffffffefffffbffbffddfbffdbf6ffd7fd77fb7fefbffdfffbffffbfbdcffffafffdfffef7fffb7fdfffeffeffffffffffdb7ee7fff7efbbdfff77fffbfffefffffffb7effffff77bfffffefcffefebfffffffffbb6fdfefffffefffffbffdbeffffffbdfffd6ff77ffffffffffff7ffef5fffff6dffb5ffffb7eefff7ffcfff7ffffffbffeefebafffbfffffe7ffbfbeffcffffffd7f9ffffff5ef57fbfedddfbeffffedffff67cffbfdbffffcffff7ffffecfbffeefffffdffb8fd7fffbfbffeffbbfe7fffffcfff7ffffeddd7fefffffffffd7fffffffffffffbf7bf5ffeeffbfcfaffffffde7bff3ffdffffef7df7fedfbfffeef477ffffdffafffdf7f7f7ff3efb7fddfffdffffffffdbfefff7dffff77ffff
private def highMask : ℕ := 0x0

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 6 (1023410176+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 71 (1023410176+i)

section Proof

private theorem missing_card_of_slice (P : ℕ → Prop) (v start width : ℕ)
    (sound : ∀ i < width, v.testBit i = true ↔ P (start+i))
    (safe : (width+31)/32 < 4294967295) :
    ((range width).filter (fun i => ¬ P (start+i))).card = FourthWinFast.pop width v := by
  rw [SevenCount.Tally.pop_eq_sum _ _ safe, Finset.card_filter]
  unfold missingSum
  apply sum_congr rfl
  intro i hi
  have eq := sound i (mem_range.mp hi)
  by_cases hit : v.testBit i = true
  · have present := eq.mp hit
    simp [hit,present]
  · have missing := mt eq.mpr hit
    have flag := Bool.eq_false_iff.mpr hit
    simp [flag,missing]

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total

private theorem public_rep (q : ℕ) (bound : q < 1417710524) :
    (FourthRep.Reach 6 q ∨ FourthRep.Reach 71 q) ↔ FourthRep.BRep (240*q+87) := by
  have within : 240*q+87 ≤ FourthRep.B := by
    change 240*q+87 ≤ 340250525752
    omega
  constructor
  · rintro (lo|hi)
    · exact (FourthRep.rep_iff within).mpr ⟨81,by decide,6,by decide,q,by omega,by omega,lo⟩
    · exact (FourthRep.rep_iff within).mpr ⟨16,by decide,71,by decide,q,by omega,by omega,hi⟩
  · intro represented
    obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff within).mp represented
    simp only [FourthRep.offsets, mem_insert, mem_singleton] at he
    have choices : (k=6 ∧ t=q) ∨ (k=71 ∧ t=q) := by
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl found
    · exact Or.inr found




set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 55091 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1023410176+i)+87) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1023410176+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
  exact (missing_card_of_slice (fun q => Rep (240*q+87)) _ 1023410176 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
