import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

private def localWeights : List ℕ := [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]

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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]
private def lowMask : ℕ := 0x945206081008104048020000820100310000004000020000202840042080010018040c0062010400001100030890800008002010000008a0000002000204000000000420000209102100150260008088020805104008844011200a00000420000002000000280910411000024202a80100000444000000002001012000100000200508048401840010000020a00000040c041016081081102580800010071401001c4000000100800000000000400210214242214410840808100600100100208848410004000002000006410010710000800c80082100006002408001a0022100200080000002064000018000628000000aa081002018004400002010000000020001010050400800001000045102400000840021c1100000040000200000000004220000240002024880004800210010000801400004900040018100201a044420040000048800001020088210000902028420204000089084800200000000000040020300040008404010004800002100100004009100424000014404881000c02800100200c0202104009080000402401110400200004b0028402001405880400400080010200004000842000010000800000808084000000001800004008100206200410a0004042000000090000c0102500010000200800000002004a0800808060022189008024200008900824400043028011044412000000900402200180000030020010040030005001080200800008010008000100800088002010480048000000000a04000411050002042044401017100010000020020040600502080480801010080008800041000000300440210000000000010000404400c008080408008c4040080000040c3200882280010200000400000000000000004000301c1000000010111200000008000000080204104000000040006001001000710500000490600820029810040002004108840820000104020000018080001408805002102000810a00900cc32b04c00a008400001140a0100000920a06009800000008000820218500020005000000400000a200000018140012800083120180000180008800000001080c020003001180884000020044400003400340808000022010409100808000c0200050420110008882240810010000008060220010005000011a0a8090420102010a040a00001082000203c0c010088800000000010000110000000000200415400000080080900000000008102000010000800621108800c6009002008020421500980000000700002104200022040041c082603448180800c102010000000030492300802000100100500040109000004c000063041000c0000011030000022002402000600e203002800801102a0084004200220010201204082200009108002208823400410000120000800401080080404221040018200045281031104004600200008200000260040040004020805008020c4012080004020402611202802020108340110002008084014144000001880080000000804800006210018010220000000800000248010758c0004002014800014c01420000000001200080004000020000000800801a0a0080020420330082114034000802008008000001040001411800040080220800000201838421000000004000004200100800000004000002202009004863e000015000804014a0160410200000000014000800a0c900c084402a10100041040300000200000024003802100c0120020048000210000120019000001020640020000800088004001420c10800081206580048220230870c1800000200028500040060100000000002090060400040000808012440420004000208421040001081a120100044402001001000100180001008480400000002000000002005008400000000008a70000002001008000502241120003440100100100404304002120800c02800084404040521060404040000200001000c040488004e995a00830044002c00000000000584000000040000030128204000000000500100000820080018c1202000020000000010410140024024153008000802008099000000840004080020000000000c000802000005000090008200080060010014184080102001002000822001a01000140447900004000221081800a000002001900806001600040c480000808000c3208400c08040000006400004980898090300a080200110000a6800000200a005000140001920122084200040020224011400020000003c00210d40001101006000cc400a28000a800a804401200011401401082000000200408228a3000000080500001208043841107000000120004402100030980a10001984010002000002402812c00200400005000004082000001008000008a0000920000a0822c02400808001240018800010820042200400104488301810a4001200416000010001600000000220000240080000002290006080040a008001000600020639080800400008088300200400881080882000081106208200000000840022000208008501001200d1000400000010410000000000008200020400100021000000480c200081008000440c002000000800020400000800008822044800020830000c40902204009020400000000010180044100001202600481000000180000618104400206881000011024000210070c00a8048000e008042810008081000000001000804001002210008020000002000800880000a208000902020004080206000000410130030000000051002100004809050041000041024002002100884800100800000120011100004000010011884000481c210014000200021022040404248094088002404014048200411020184400040008080820020004008904000000000401c0014000005208400000000200000040000108c004108018108000000010c0008412270000041080200010488000400020000801088240020108428024840028048085480000d1001840100040211000442010000008004004028002010201800048000009008000010001020080000040000208004840025001200000c0000010200000082080110090100000010880040098008000004806001000000100042200402040020021402800880204810084401200001008002006000005000c38100840820080110010020090800082004102d00882004903000004001008001406000001c41808010000000040902010a002000002040450446080011200010200002014020b0201800800000200000321180320204010008c2608104004208001020163000080040002208012000420090b120403048080408080000004081166001000c00000820084200000080000808080000200133008804400040003400400220404020168020001000802400000b00882080004080000800020411001804000010004002000202080390041040002000a0028010852000000082148808002101200804440600244080008000020006848405200000c108200e0000412000002000011a00002000900000000400304080440001260040048001002200020020162000224190000001000804300003008014940025000010204000804180000000000100080c000400009300040042028010000920000201428420000000800280000060a00010240400008442200200000000280400034000003800120080020080101210104080002040008010008000000400004010c00080200000000800a80000032080040000000000120c82240002000544820808009084400300051104081e00000100011214000088000000480230400420000240044140020000000048900000a18004000400000419028000000008008824082000070024089220100000000040242000001041000100402400048002031000004000800800000100040100000080010000c000000010a0080109000200400120032002a0000000600c000042c320611000001c0140010088262801004a0400400000010a00549022010008c20800020400080004100030208400000015000922800000240100600002490080445400003204c200002212000040204001000980300100010008000000083400902010000800000c0000000004044010001110020000c2a0040085604034080000a41802400000000ba244130140040008022010000801c008a10602010000080180404200000001408021800000800124000100020202000000080080018103080080000061800005400200040408443000000000004054420040000402140800128a02222a10001200000028080450000001c0024000c00002454088170000000094404418008401800001001800000558818020441200089001181052000000820000050044100108010010000444200000000900080300020120000800000110000000d000201000200600808a820003018040100080001003041000007000001020900a00001120828488092001008010950008020e00000000000082100400810000020411108000100000e000200008001000200410043004008018240000801002000002040042000000000000042004004022c0060041185104000003c002da001a000000000018800004aa000000180000000008000450009d000200840160810c48002010002040001020811008901094200491120c000000900004220040040080006010428881a000b220102010464000000801004080800000802000000080005208000001048c010260000000001000004104002400014c1a830022108002002040548220810540000144080b0400001001004040340808010088008b00004004001200403c2040102108104800002200003208182c00000000244440820010a00500200201000840401000030000083081908a00000a0060020290004004000000024900400610040d0110412000004200801808200440002200010000010001a20000082402140202400108000022840001100200100208808002c800400300440002000240510e08000000202082002800008020c004000121c1010208004008000400400002000101280184000000000002040823000004000800c00200020009000064012200002000000308104008000000020049040101001004014400000000880040080002180200015004000b0008304170004109001009000500090002300800040200088600008130059102c040620001001041c8009004021818826841001022222100000880000000040000000014010000041150405aa000002041900800000040500ca000059012000910000443000009001808000001084107000008062cc080020028040044000004108420004040000204180020100000202000620200c020900004000008000601900028020200200002006002030480400801020000000080004000020000200012044d04088092000a0040082000104000400008000000100000000000614c20049800401802088000802100850040082004030000403840002400800008060080028018040000408c02204000000001401000440024080800083008001004043a0000004000020a0014880204310000010202101280004002e002001000a008000380009020440085000000041000010450510002801c004040001000089008002500800480000040000002029010108c2882601340000001010100500300000804000200e010400100f10804401064422000491108881400082200101000002004060018800040802059008000000401420848000180100000800010880020002000800500080408020041890068002000200820141048018081810000080088008002001048004000002800204604070810001824103001040992c0040000004000020000080201200000084000400044800040000010080408004000308004800040102010644840102000000c00ca08042011002001220000000001105100104000230202004c000002000040080403a020001004000100004550000060000480200800000024812031000801440c0000000200000150019100000240210001002000202000284000211080400800180000008008020120411100000022408500000220000300000000008008802000002000088000800100580050300000001100001008000200100100400a02080020042000000120a400018042ca00003090000c060121802000004002000c001200400004000474000040800000120210100000041003040000000000000100829020808000080000800220820c0004100008180462280511040a42000428000050020012004000848a80100140093020000820010200804800a00000010000a2040330000085000000101a10080220001002000012008204400600100000001000002480a000080080004140802010000010004004401e82000a908600020000800406100010240088040002000823800003c5049400000422080044000001010090900401210080084080344000420004080d112001801020b0400053000428002004810320000104880400103014488001034028088005081001600100021002812050000002000c00000020800000000902020020120028806000020008002008004240a2001000204802409002004145040126818018084020090000c06800000500002000000200081245000000800804610280108000a400900088000004310000a00000010000000800000300000c0041022050400080a10800800200001000250408001800008c8a80408002001840208005004000580400010008040400102050882c102100000048030001000000022000204224100080203800040011c10000201000c811000400001802000100004804010020404102010400040a00420400100848a002001912008003080804000220012001000000004000800480021012300081020002008001200510300002040000088010000409422800001804612160908a05020a00062000804000010340900401204000020000020000040100000000006000203c00081c0000000200000004000800008800100040084000000011800842404810402000c0260240200000410a000002000008010000800c80124204200481c014020004082000410048000700102000910041488050020008050102104068202083028900090200031008000820005320000006a01014900c40800200104080002000000002024080100000a004801740124600000000100081000005016a50100463c000400820140008080002008300000001620031452100000008a40808400000102100088004100404900002012080040600400000012080800004004001100c00600038000400001000480000008003000020000600c800021002008100010c00001800044101102004210000c030488820c04080401154080004100108000200800200a00400300009880c0000200000008d0040040080200044011009000c84a01885100d00400200900080244024318128202010200900420040260000c002000000000420800970880e0f000400452008c000400030c119400c01100a00450082600010088800c000100808000050042000200400000000110000080180400008010214000ea0004848290b00200010842400052082000404220890a000881400117440a40c601001021420200440288910800000d0402a00000700020040009001009080010100a10400080442020080018009000202120040604002000404c8088000100009211220601020a042021440814c00040000c0a1080040000020068840012000001000002808120004004000008546212a0c000888820492000088000020044000000002008808e0490100008138640010110000000820805080002900200102200010260a020c0000108082000a004880300011c008000c01000660084000200198080220002000000800200000080018000000034100168000000000004c0091000480048010046800200000200000d000000000000488020012000080000000020400404082040000490a00189100000044805004000304000088a0004004000008204000881000000000428230082000000020008040d00130020410b00201000001004080100c040404002100100000c20040001400140058024041408413021000444002c000005001000420200783002100200890454b080009040404012000100200008402401000001420000000480204000001800a00c800240008800000000100404200202100084004002009800a00060001901a40010108008200008000018c23502c00100000202c804060200480c201300008200061220001010004820002008000840201101120708a100010052c10020481008006a05000a0cc00001000a40800200010000c00800009001144310220a018808080c800020104000000000000c00020091b00080080018000900004310080000000050030020444002800020008e204002009000210c000000a0882000000100008601103004800e00000001d004400000400220010021c20004010a40020080020000104000800c900001100020c004000204d140200201480800410000040008010400022000801000c50010880400270040020480008000018000000e132012100400020002008090444400408411408833043801100000000905c010300400208c8064010090001000802200ac4240000018200001808081011004001810000808248000000080022100008008000120401104800040490040810040180050012000080002000004480001000180080000210000c04800082080300000020100808020000004a00058000202280200050000881080000240000000800009000180200480200900002010220800400000400000201800802000180000000200000000010445192000066400084820028040020821200000022000000802064000020018400030410018000002002080080340008004005000180001001a00004040040500024000202090200010003080404982000000108900028100450000209000609001c00081001180000800000120040020000000000000000080100020400200040012484012000004488a2068008040024810102100106000200418000060021000162000004111808000a8340000000000100813004020460002200c0800082000800004a404101030a05401080000c800a40400080180220300000000000000001801100192000000d5005180004000000001010080000480500390608000108212020002808340000840488020010040000204011400a0000203000aa8000020281800000002c081000000200700008120000000080208002900000044c014020010001008401a0204000800200481020000800801000480400000005880044802008009062881301000000c8c001010010023003224002000410508a004800400001c0400201a2010090010c4100011a000012020009c04010402118000904040020000102008048884000c0080082028011004000005500d002200014004010108101120802224080809080200010000000410000000204000220503000008040002004880000401280105082004042000080001020a008100240093c0182000280000000008022000000004000200220481000038025060010220010022000800c0000100002000002200800000020019500400020800011800084036010240c6080048000001000022a03801600600008825108a4010800080028202100000090048080000200c00000401001c058810000004820100003000840081000400850000004008020e00000000404000030090809a02008000c0000900040000085080000103010008040020000002040008328094400226002810048120241080000100001244010040800810084109020200e800145000002800320040104204010044020092008015802002300010020081020010000112200004a08800420002104000090000811022084000813044000000000000002cc0000004005401005010800504201042240000a0800040a04400000400920001c101052020020042000000000401000040002802c00440100800c600140180a1400080200086401000100860000310000000404104613801802800003010304008240200220809040000008080000092a0008020200000c0000881200910000400200811000080040008400000880020200800089000002808000000240000084440018200813008010010008001000c003000000408400201002100100581a0008402c00000040000008008803b400010240c000c0040010904681020001100001045040014010042108880c0300b80600200008004c01040018004001e20400b00800004920010000060010601001080422090980700028018040260040080480000002050080000c001800801010400601da0200040004036001008a08a20dd07004c0421a00040888400804008100220959541080040200a0041004002080001084a00020280884104008000002004088001000100e0088020010000088280489080014240000400040042001011400020800048700002082a510200402080000000a0000002088500008000800010000024022040008c0444020018408000300002000920000600020108610010000012002000190424000420401080005080040318300023000400c40c4000010000008020004041004000c1080c2004002004601242042600080054009008c40a218110021002c00102208000005110058204010000088808020082801446080880220020304004800418020101110000006200412200201240013000008004520208001804801240000882200600190000040000900088000400104800012600420510404003400818200a10005800280108088224014088085040100284100400000c0000044000208808100882881920000484200340000002010804800106002029300a300000c38440400000102014002000502c090010404000042000852004810000032000022040880000000488408900000800000000180010068000000002800000001100000200c802000100024850001022008800000430810001429004180900800291030108052000401000000800400221000820060022000010000020400040c04400000202300010000800801002000010500210088000840040000229128008020024000000e40080040000202008001000000020008400000426000b20c80080088204150c0080100080002800010010888000002000281204830000d00c00880212100149c0048c00002120000e00002802000024000500000204000203500404000201180088002004000800040504002004800000100010000000012400004400a00081000000000d00098080000010800a01800200008348298000002400005020014001a40380000040a80c001d0148008908080800405200888081210084c282010108601200000104100252009000000900d0060200000010410001002040080412200100b0000081890c01130202600128a0000214201000a04a0000930581120420020200802088300142c0000000899028400004030824201260318001000024102000852c1080208800084052163008000c1000008000080001007490010000003000000010004030040422480820483048084800088804e02e6111000020004400040c800050800011900904100110010400020800284040002200140814044400212110000215002020000806000000800000104200010a400020c20060080050007030008004800000000080020000008088008200000000008082000808000200000000080824803100002200010000900002100253001000200000010004840010214208902400060010002208004020010801400000045006040540130030448c0100000010421c706288200000011050008120002002b26081000030000192248100000210005120001000200504c080200004409d2010021020122502a000000000200009a010140820008108020010088401c000b0030000040000008704010810080880000201101010301004112000044100100000300100060000084008041000110204100ea4402001040a4024040802400504080100480400000000000088010008189a844000001065010822110044000002000280400002010440000201208001100e20420000a200040040066000400261811400842c0200040850400020445018000820008200042400400200099004200002300401020001000001102080224060288450102220000808200018010a600230081108000164104010400420400608805000085004800004401160102002804200002000001021840040100200000000001214a0001000008000020a00050040000408a044000002008005400421143800002220100068200000800083008201201000a000802000300000c00004100108408300000000000104402120300a40490001100844004002008000800018008000400042404100006420402011a0000410a0000040000400190000040040000002000004010008004c02280048a441000c0039024018440800000024000004002100890062000028004004014081001610800840b8808214800101004004440800c20411401042900001044000404000000890200000040200208a00c0803810180000100020a0000004002600800a0100c02004101042c01220030a80c902401e028040000000440100020a100000908420047800002040220004008048002100c0c002500004080522819002012801401a0200001882400200041084081806400002a0082046000018045288800044200020a280090200c000220500010ac00422200020000100080000104037000008c81c0210a30b1020008404410c38080400150200050204112908008008006880120489448008094082220c010800821048209112000004202601024800c2240000c0802005210010100024012003b000010025000a40200400800008040000080008088000006711820804000100086082080002000009004000002200022a192800011000000200000044818204000448820800100060002c08305880410010210010045000022006001420000808040100000006210000020028002a000000010509040004080800000a000048801500000a820200800800204240020800001012000040000001601204c120000200008c000800008a100400822888100800264200000810240010010408c4000018000910040000020008402000002010d81600008008040a01c1800380c02a002008b000404414400000a8004400400104000041001804010408a0060a0220001000306440000150008008900202210101404a8000201000c0180200480284904010011800002002200090440600858042064a2000000000c000010001080004c822a88807080620080140004864204100000800021008110164040082010400020880008040060102201002104400210004268068004004008006c011100000000e1066108040200060881000822045b101020060281104110080431020000010500010000200a20089805000000601020118000001000003c4008084088008001024080018080a046602200040c4c00b00003019304004c000000004033400044100000008008a10440022018000808100209001054da044101008060404000061a06000200010a000000000800c04050383200080000018008800c000141011000800c00500204021002220020080000501104000004001280010040242201100080004040058000002000100028d20050000000442001000a00041004000260b000400080000800000200810a2448124021284080e000c20501500080040087180408100004010801050e00008000345080080020000004500000080000800000002000220001200008004010044249404000000300180009200c50c20800412101100882200a0821034008910c110080800280000040881d0022008000044006600043001112401000501003b201220a0024014a00d1480005005210608030000201900804046401300d000240400000c02020a000820000226001900480200404000815204002081a1000c0a001400680002011000818808201004010204002002400022c08061004380722008000180840840026008040100000c59224000040142004020008220223000092000840020508a001200004088400014980008000600208020800200010800d00060018841208604000041080000002310200810801040060808201300820340c8090024800044a02a1c000444a01840004c00000800c2088000010420108861c0102202000c0044600200532008524014001000103a410002080000c00000c0808048110010000c0000000020092000020104020400400400102600020000090011000040004000004098320101400002020200200000024809400c840322000008400002000a008000000000c80803404028000600000a00088a450084020a08041000000201a008001000000002c05002204900001230400000800a0000000110e08000000021000000c0039000c94008000046020000008400808108040100003000828010002a00404000000c84410220504800510005001000000006213800300000004010000004496104003080182a01002280a08020000001060406040011000811000438400806080300000000c600012041804200000085000004c00010040080080000010010780018080801070008100105004010000800900800486000010003002009a0c0082c0004209050008824002062000102400110400648000820410000023008000000024000aa0008000002080090200400001808c2004a000908001000129200081002004904001c0005024100408400510483800980427001000090200010801040c4001000000c442a00700020000020c00118004000122420040080100500208510200100800042062002200084201c00800107a010000020308008200010210011000002000008880200800500d00000080001000120804208220400c40100000000080640110000002101064004200802200802001100800112080104400100021080081a40000000720248d2004a04002000380000020005020080000000500044042044820220110401000080560040020011500280002010a0080306000000010000104420e8004000088008001410600001080200000210041040010000010100411001010004100000040294000200828000020008020000000010008030210040200102010008140400420004080082014000c90224062010802c022022021204001000b00600c0000d862000412040020609205100007000010a0000810010014104001000024c000220210110050972000002408862080000428400c0000008000000004000041000200a000510400c24040a000000002000100000200102060081000000000400004d03000000600002261000848100402014030020800000000000811202180c0422200003200208a282200808c48000240822040222109111040885140100800362408301494802040250020000800000300200800400a114c1040042804088004e80004000000002428000308401450001242004000a020200000000010101c000800c01201410000282280500014020021040008040001208100908a0027002100004000030040000a29101050a9884a900008000040a400121300000000200401400001100280020400034008000000105101000002058082080908003820000080080012410004210a404200060b004000422040800e0030011810c00c800001800004c00000004400044000800008040204000008c0000102008001210121020800000040200a801081404000188810000440801410048081002805818040200a00080008084c000280100020809027000205208080100020400800801000004110800004018401004002a2120800000e058a201800280121250000800020a120000008404214000a008060108010100000900000004c00030000042101040002000300400010208020080200011000080010400c410180004820001000004000200000e2048080020010400002220000ac0700200200800801000000d841000000001400522a013000201104801820080040000160080002020810011000001100080808100aa48120200000c80010080888018000810000c10000090400100004100021210800000000001012000680020ac00400600000100840900400000020013050040806001c000000002c2101080021c828000c0204040000c1000018014082000824c0028000498021005000c11040000002480300a9000000001010200100001004000021080808048000014200920802010940800000c84040022005223208040800e00c00020c00041102040000880a200400810410040b082080200002000441080080c0000802004202004812400e010411100000001082260014000000101480000004180001c00000001009288000800100a000000000100000000042040000044109d10208022880040000034014028400410800c114000009801120000180480080a00008404200001422000054d04000000c4408040200008800644004000902100400018068080840002004800000a0110480040048000000000121010120204000401000890004408020418084000020000000290008088000080042006000000c0004304010648110030000440900010500410002000350000100004408018200c000010081000800c00804080080082002000088004808600408008000100000868000250100000304294101800020800200002c004842000f4018003114019240002448a010410008000421a0008442000012000002d0064108000000801808582600100000890000220002080040100100108002000003401804228000000030401040008000880004610800a0400001008010000400030051404082040c00418180904004000a00002000080a0085080800001180000000102000500500222024200014014800800804800600400300200220801008001408008200200000200000000420210000004001202900008800601200a880004018001818c008500400a10000040000000038000800000042b42802008010408030830040084004000200018200010000920400240000030418022010000000200100004008408011060080000800410002208402000000100920000100000a0000982204184080500000008081000002040012000410840840048002000600081002040001000020c000022020001380208482c004000080200801044124a022004004102a82001020026014820004083000910020870020002008022013010c08800800000080418600200000000420000c000021240200300418000482000b00c81000000080904000020020002020010040000840740000194000008800102000110043a008000000402c40001420101400908c5480412008200020200810400804045000080000800014020010800020200080002200000024480840008100004000a201001208802400020112000142400000022050102040400498000024008008c41005411800002202012000a1046402004100021820040100c000402902004008200d028400a8802100488048500080200400e82040000000004000000200101000088028000c0020a20004104100014080010a00401090042040008202012204000022800110000004208490020000030008900202401200100010208000082100400000402801800e02910100004224021008000010000001000007a004001004000e00401000080004000000080004000001008880004000000000a1020000001004a0200180002014000001104801020800000010080110000411845100412060480000000080000a4001100405026430400000880000000100208030020002961c0180200000040040046100018008044c414000800801900801948280620400000812001000210007400200b4004145600010400044800420004000000080044550000810820a0000400202892008002040100004800004408ac0000020202110002068911411000c0100100930000000080001108010410220020080040840080160008001d00400080c8240080201808020102000080001080400500002000502002013010000200c000000410000802040200010114000200800d400600240062804040004000842200e01251a00408400200000009220000040000000201610000000242020290800140000201a800006000009000004c01005000000400000008440820002200000400a90000a028a006001809200050044801080202000200000010c200a2c0110600200069120400000001402000020040400042001000220410080080440000011900601612800e4045102a0c20080000100000080004002208080204002400802200102200012048002044080809900612008040022100200001005124008001001002802001b00010000034000010001000000200012000100010022001002108038800600002082c02082100000008448228010000004006000000a008024008a082102110000000210403000000000090200020444000000000808404088b408410000100401920a01025200000000044800001c040800022000180003251001800000008100018001441100008000040000008000001600190000040810323000080609200b1003008000012780808004200040800200000104230020840020081180930630000008800404222000000000008008020000002000400880240012200040240000409804000000000310010000003802002004180000004400000020004000700002480000044100499100000000660200c00210008390400022012c0000100001800208064c01001880000082000441100810600280000046801020000800009800000200050000124000808020010100400080002080400000240040080200002000000115800b004000000422000a00c00394088818000084081003040204a000204100008800000800041824000300420000010024081041800000081200030001070820042080802008004020000000200810000048302008801002088840c03200008000c0044100230089414808a0010460017000011000880841500900940808000400850800000101014002000000100181404300010000010911102002141102080024000200000808080004020008001008404614000081040800100001204440050801040802000d01480000450020000226000110004000490200800400020044104000000002000440000000130200000400000000110048042800080c0220100080261002000101000004000142000800c400011a2804041208649844008000829020000b800100240012000a040280a00518070102048080000020251000000a400810d800000400100050806001120c0010008000028084200040000800610000000100400200112008000800060080820000004200048003c04010000000008402000000100270000080000100002004c000020803900006020240002011100264000018004001800005000801080820800005004018018a210014000008003404100044304100001080000090020103008022804800140000084880c800200880100024080008020814028024040004000000010a03091040100300013000408001c01444880010288000900201044010400020080000049006110200201a510c00801112000200004010008004400084040081008800c10000500040202040042010030e08020000104120142480000010100010000090002802944080700800000004040008040000700001c0030380156010241010001400044012000000210421000840000a8000c008000120010060800240090200002008810019102c10806000000008200640200101861060020001480a00081420000100008104008040020020000000001044180040800800021100000002209409001002402840004100006100140040000002000002403000008400c220180b000082206200a1c8000404010000500000004000c00020020000806402005910000430040000080042409204000000001404802000100700008040830001000003200000000000100002100040201000441844010010000004400100104108221020118c00c8901400a0808000008008001040033021000080020084008000200400000002020005000801a28000274a1000440400a008008402d03404002020100200280000400821002000000010000440900000120000004200040098000800000000404100208000841000288080881204040012200024d00200040080082000032010014002e00010000c82410900118002008090000000000800000080100001004082000204020200000040c01820a0000000021514500100c28200000c162008200090041402040002460002598600608800080500800100601000410084409010080100004000800a4081000000413000000c00001800002004000044800050030000004000102200000089000000002000004011020000402882004000008a006401004400200000100400004012000100120e02810100200000008020004c00408020800000000008000040a80080002080404000302040401181040100084000000000068042008000200080010100800880000040000040400008004000800e2004194098000018000007201803011202000020010080030204401000000484002400240002000400000080a0200540100140080290000000080040110048102000c400000800000040000088000080100000000420000402001000000110208d01210003008802088000000900200a04211004000324800040000000d03448804a2002252140040000600010004220000020400010801012010204020021000809100640180400034100020040204a0010aa08200880080820040002180084040080840400004206040200201081c20000000008806100184000842c001800410201000004010000300b00800880000000001c0900220001420080020100002604001402800064900402300108021000001008004a80004000104c100000000a50000000120080400810020810400001021080000b0022040009200104002008b00c000105480460000140500000040041120100024840182209100400048800800040040103012000000020000100040000088000500060010000010604080200aa02c000000090101808008200000990040084000804648000009000008000c0104848410000000008000e0020080080000000041048c040000002000210800000004300000301000000004084042405000000100008200500040000002000080011000804000280a1000200004904004c80808300240040045080080000050020000006077000001000057042000408002068020001011001280030300000050020888000000004800018021840000120000c4001000049103400000000000690222208000001420004210800600001100006600000220000020102040a000002000003041c0008000088802040020009030800004c081002c0004110220001350020009000004420619060c00441081000048200200000081440080104000c000002a0100000000400000000004040020840054010000000480004400000000000401200000000490200020001003003102400802209010000804004204880200e10120001206080000b00204100b00110a0080004080008038040000000040010204108400408200024040a08080030010080008074220000100020410304ca04002a20040020500180000008088220050000090800002a51040210030001100000060007080f040088000008000000684000c0000000831000000904019e60100a000080040082200080000102188400108030008420810260100300401008000000c20001000808980011016400060401ad0000008006800c00000942001800998080020340000288820000010088405020020060810282304000200406000000800802240010000200020a100800400000000100848880000004002002008050804400400204c1402040100101a8000016800000080000c0800001414008202006200000040400402008040180400800820800291004100281103004108005020120200000100001000d11040080100700000208000080c400070008040802020100004010003831880840006906001010004000400006001800008100d2200040002040000420004000400080248200000000201414a40220640400d808044000048004800020020000080044802008282100011a010020000901000c0008908040000041004101200100810080200008048a042004300110020000c0800282600308014018010004a10040000201800004a04049120042000009100921002200902010000080000500008000008002000000004c02000844c40040000103681200001000404a4042000018080260012400000102080400108140019000832080011104940c00001009020200420001820018008034100001828000800400400370004044088000004428000000000000801000100004004c00000000190183020040b82400208481140085121090029000000000841202000000000124e88000450020011001000010010200d00400c400811020a020804600000400008000091000010000021408102040000000340000200000000002204a080000004609012c0002040100000000000902881040024500000200040080000040801000200211900110820040082000a000581800c0006000000a620043000181400800000a08050800200002000300c2800141188880090020100010000091206006804610200010200040060080090800001813c4022000040220834000820480100000000800000c28020828000034240092000a3540010b4200020802000100208900600020020002001021001834500200008100080120948100030000120010004a19000000000880e6128020008200c0020000200004020009200801002001140980880004005000000000040000003002009202810440020000880080014442000002001080100080200030006080000001a14090004000240c00c0010004011404406440001c80012000200001040c000108000400020a20042000004020c001000080001000800820220000000000040008100088406480000080400000109410048004302108000001c02000200604880010020000100024107cc100008000001060000206280b1002000040002098000030004c042040004800000400410009302230048008000089041120000d09020c04409860c010004102080082089040008200204002851042002002602000080a0000008408062010000884020200020000008000000041200004c800401000006000029800800220090a0218400008000080144001000090068805000000106c0000000400021220000200400400008400000400510820100000000434000001200010180004000040010000c8842042210800910000304230000010001000000904200c008441004002300a508602821000000401803880014080206100400000020810009000004c80101000400000000005000108011000800b004602000020c0004218121800c024002018008002400600a00a060020000000088444a820a0250010004002120480a20009004101204000d0844804401400000a404c22008a025004110c0002490008091004804424822004100000300008a2000002008104600400000060008000000006080008c000020c004000000021009020000000400180100430021100502420008204004420c840001004840c00010384082124000022011820003000080012020004000a0868020801000912801800420842440202110000c180860100408000040888808008000000404c00021084001258004231012040000080080188001002040002042040800000000000208801094400141024010152504404c0104840010030060000000000000102804200400129a805401100e0006012409000001830200300000981010000000000143800002108108202002400000140220200080800190803080a220d0201080192000104000000000248100400008c40910044af04002280100009280008001000020000080a50d04409104100900a300a00009000100802001000300100400923404084000a010c40000500004c180009210104088200000840000101108000806002800000000082000000600000020002001000a80202000a00080c0000000004804b403010801208290141840c00e000400280984020020040000430080002100803002090881cd4004002020200004092419020800408001800300024200041090446c00108000415002003124808250410080000018000001000006104040000410002101004084100200008000003a200009c00020b0200010000800104802040000a0002540040008803005202000d00c0030200208224000081006000000200040007020040300002008000100420001725402080662824410048002022082801020001500800940090020082800050000112004002500100a0002400e0020100920006021130400000050000004004001404000e00400000050002000000100604c0121000300010a081120180200520428013000803000400200300040100010a040029000184000000429c028000000800000201040008440602000000000000040c2c804000200020c02a4008008008001000000020001000e000002100100c0201430001000b0c80060008002018104036800802040020108100000100c00084488060020100000200000400003440020220110618002001000001050480000008004500020040000020002012058800000a0014004420400000c2980001080000000028020800002000001a0000040028005042200400004002024100200040235010000002010052401002800300c4190001098040804400600209008480540840004002201800c00004050800008100108084a102481180220000088200100108001020c0104000000000000000000d8000000402110060001001000408000080200601000000188048020016400c000020820001000040000007020130040060130802070030200000600811940800a0004010880400001000200208480020018010020020020001041022000000c00cc0000040008002010211001844010040148100010000100010804008100000289808080101c24000020000000400440430800a05440000308000008200060c200c020000000000020001020088084040080000000400100200c0000002005002000800000400e0040160100e208000240020200000e40082000000048100530900402820102000802304000240100000010800146080122010000800e01c0000008040004110100404004440000080a000201010000820000040082400506810001000020002140008900000240a1888008a166080000c01004040c012000b10201a00840480008d1000900001000400110400008040000240000010000008c02a00000080008000000060500200408040001891300000800600000c0010206010448c00100200200001004100000105020c488400a03000000080600a0800000020011008080208a6010800004414018a00062904000900401204000000000024081001808a4c8004010800a4ca004000008080c0008008428048002000000001842080a10000000200400000051004005020a00a1401000000020200200820842400200800720058200010080080020100002020a00022820c00540100000009000020011000004000801008210000000070c60100842080104000020800aa4000200182000004484020410860004000009280480400030008000000002000a00008410400800881202008110808000000000080a400000401100000100281400c1240000044000100a020908200800b02001b04000200400010c0080022c04200080b010800000080400100082080900001004002000010400091002200000100250821011802000020001000810000351002080440026841002241880182000000120448600412000da2004084001a002000108600250008020880418440155022408008100140c00927402109030814003122415001202020000c08500202000080000200280102200000001000040000100000000040001040100024040020c1100648120000002058020400140000004483004080020e0004804404c808001000000002000000108020022300800040000010000101400000800800a220480400040050200014010440004010800000102800088300400402200900018020404102008006880600001008cb20200400400106000008000306000820002200000300020480002000022800003183100011022000000004881000400000041011050004440000021000b408210036008000420000a0000000500202a10000000124020300000428100100408002040400020800440000080440052002008481000080100c0031200000100004011000249b0204000426091011022490010440040041020000048004a0181500000400240204000040000900800400000108900280400000010240026023218880042100249801088418040100440aa40408182408062007000008000601600a00000100000000010005116084400001206100000a01020210a01002044022000800400411800900060020040006098d000800204088200800000098400140402000c00780020088089000010001020046041302080a00280000020000621008041000140c022141000100a22200b0020000430800004600c00002008008080000000010008009048008050200000900a900820280a4010141038080c00010a210020044110401082000000000028c008c10220240000428000110414c02000001000a000000481040210000090021004002004003008010010810010800d030040220204000000000428014002221821000403004000e2001004180000409400000000800144020210120001a004180000000440003010040009000080a0080022000011810000001020e0000000822040080082800250400109200020400908244002099180400c000001008c000aa9819000020400280000800008020810981000090004000024000001000020040002382003000110000c0400208c04190008060500000021000100803000c0000608000c418000000201000c014110e0984200200014002040004010003026004000008820924082000010004018200040080c20401001100010400300080008001014004400800040504480102460360100004040018000080800001000401200608100200040244208045002000104000100482260000120056040800008800843100b0000000010080180048008410204000000032080180844004a0220400000200202018000248000888002200000400604a8004000010280c08031880800100272320010080a0009f001410860c04200000144480010022040901202010080000400001000200418124080048890020004000050008000000008060208000028029010050002204001004812004000424088400012002089000400008110009a080018001808a0000000021804000000049020080001ca01480310600130d1006002000600800580020020040000000010a0000c02008020500400822400010900244008101104000241026121050048200080108c0000280010002000012188000400020000c00410000000000004008040008101b100200008004860442400904a444000000600c001000410100d006002248820410470040000001400084008210021003600008008700608810801108000200010220013002910020011140180182002020010004c800021442021840900000944c102300e80b501336422108201000ac2340008002240820104000803040024000080605008401800014822002024800308000820c8004020084401a24800208223014018a0804000480100048200302400100080080100010400240000000a11002081020140814030000800088a080821801002044105000000040082804000000680005a001002448000011002847102000000110800060040008010082183020004020220008080c000801000010240504002108000000022000000000001202400040401060000000102039006400820040ac000000001021081006002040400c000112008010088708000034080000000008015a080120330800004001101001002400040140400045000008111040120000024284000484000006048610000020c0c1024400102a0600000017090040000102a00a0a0000000000008000041024108080101220e00100200c22006000020080c846880a10000020d4200441010800100000200100b000020000014098040088012907084030004290008002000410c00000280010110401c0008000004802250610120018001800000460840180601d808060c008013004300000020d9005800800d0108428a0030114288004000208040880580120020400401029010040104f0900020c09010106c0000200012040008041008041002408000402004024ac00881001805000000004080e00000000901000040040108000860d401000540404004304004010000c30100882800012500000000020080a0010010400221408120002014010120304010012004800000808280e30000020029004100802008800200404111240000020100c202804205100800004004000010804004000300800a0402917000004430280600610480000020000480620000001880400001603882800000401082008000080000041200c0100000000000228011005000000001400c14400100400021012004082200006008080080c0a00384001000002280400180000780220000018040804204248c04000001c08008084840100001020630049040826000104100240420260820a40804282141004126a10800100000c0190003200000a1320101200904600010004980080200188a0008002010005084600000002102000010862100000601610000000262081341020000100a4000c041010000006a80002201500080000a04324008160002c00802244400000040840080060105080000190b00005800210061020ec04000400000002008004820000064920205004002802400410410880400100842006880002410820004008100204030700010160204020810084020950440411408500400001008002001212204800184200300000040200000220053044091004a02002000000100000004000000440000000108a0000001000018024000002001400000449000801000201000080000410210040020c8104080448201020800004000000000808800000000000042009822400b02030c82044300002c21200420110010420001001000800000600c88223020081800000021018210a002010c810410110004023000080000100000004000000028808000204000004000109800494500c000218100e80030040000041024000000000006101020c51210081200193000000000340005004000000300200602218a02000400022200800005004000002992202000002610029a0800080c90100108043010240c10008044048082001420808720184064040200000008001c008024000804008a039809408067080100340020c4021090100008c00401002001000014100400204c41004001d04311200114440410e908028908200030824085000112000000005003101801c11080000000090000105803005000001004104000010000000480024a0c200001600201050114400e000200000a10000a80000022050088408012804000a5b0200800400c00d460c00801125084110100800c40080c06300102000204400022e442120e708006800200906400140086104120210a01008810008950001802200108480000042002008000888020a01000880080004020004248002000000410000000000001808800400060001800000020008811009000000044000000000009800042000000000000460400021800411482040000042200008050c000000000002000400004000280088088020000020140000000004a0208200440008000830010241c001004801002c0108000004004000100008408008400040030000016000140a08008011241000050080004000a024400001100c002006000820200241124002004000020001400008008800041000400200000001000004390090044230100d40040080008186008104020008005800a400002000008a100280010020000188000c002c210290004d01001000000120a45900000110c64011008004004000440008090c818001000a2000012000804800980000022000000010020401000080801001800002601120290020000100002022000004a0200000000090000808000009000d001101008060000202200000000030220000004000400080000000241a0058000008020002020080120200200480068080001004000004400000801002410000400000000100108410018004006426082409012400400018086054004121000400000000248100048042000020080010022804000240010000010100180a14303040524220c0000d4040040019d202420104048800100000241100000016042040080000000408220001a0100590088040420002403a048001000802000000b000020020120409000800060000012010040230000400004002040100a0420031800080000400041000408a0084008000034210a01100400040060008064840000088082200040010900c080c09040800910000120181110008000400842001000004100100480120000034048860020314010400000c200001018409802102202200118040800202081004902000000000b1042002082000009040149000000240222090480028001080002200001600810000001000400c6000000b2200020488001000000021a0003320e000240018080408004001000001800000201080000823020080080124080200400840053202a0000070400080804443042900120000200020001400041060400088c010005010840000010200940400118000800048003a0021200082845000038020040810000040000302000025180020100040008000802048180020000404c2040000000088a0001020840100000020123000030800002700a0084012044002003a1000904000004004000008828800b414011405800080000180160881020010010c0606083000000044001420a0000800000500580284000020010010400000019020400004380048081002000008184130000004010800010b4002044020003801028800000002800a008411200c004000201104001500040081408016000081c0010289240800000000800c000501041008408020c002002010404800800000892124000000000008020001000001104041100048880c200010000a024040000000d8002210600002100002440800c68010000030001442001000008020400220010c00090161001008108409000005800249040008060010220c00400000025000000020805a0100a00000128010008c41001081164040000014008040040022008000248210201400480000204020000044850101000020600010100080040004082008800040080010002004230064024400000000000400008430040c0004210108004804004049014000200008000cc0040a02080088042100208060010100003000084000000008000440001409106060102520620480080002080014000443010200020081200008088206040810094020000000000106c000000000406c104181100000081881302084034000424008001000088001001411011800480c4008304018520201040c010847d01012040400010a00010000000902081a20000892e200004200200088100020401010081505000032010a0480098000852084000004154104400001060820430010484d00406000101a01008801080064180012003000020010000000800004840400400080081041886090200208026000040000200009c00100041001c000420031000180000007024010000020400000200086048000081000410400481000402200208000108000100c02820130130080008254cd00800000001c0140c80001004000000100044006000a295004440003c02a504401000010484000108082000a2000100100108a28c2001880000c00608c0000000014000300000403010c0081004000400200c409200000208135c004182010004020400010000400080100050000062280009002802b4000010030003201200400000010a040202648001a0a0020d0820000004000006403002800020400000404000200080082824002001006402100100000001000100408210000020019408a80221100000100000000000010000100200010200802000004880210380301000000808020068004180100880100408000988000040011120000001c82208c10900280200080010001090000008900042380880008040059c00000001a20202000280400400420008004000019000a4101003004180200601008c0824102200d000043020408000040046081970000002800a140080009018001a04401208000000080020020000084000122200900014002441100082300060000080044042000100048a002000906040008000000582010a0000408000800003240000010a0208a0400000030a10004000201008008000004400a0000014004008081000000000000104050000400000c40300100320000a01010004d81041005180115060101000000080001c88100910000820400802860800009804824040051200840040000010400008020000004c001c010010408a0000381600000040020c040120480040820048080200010040000140000002800c0001001006040208480030001140061110208004034401258c0020002002048000400411004800080220000400011000980020080023419000500000000040510081083208900001002800040404100000229bd045000204000004c00c10800000220102120008004801402501804404300000500000050020808060000008400020002080b2001420060001000000068b1400240000103002100800800400844501000048000809204050040400a018004421000000c40201208808000040060090004000300000020000041800040d0000d53001012881000040000048008080008003000003080804400210000840484040514181020020009009000000010284000e20000081251040020000300802000810222010000182180004c2000140306010000020000008020000000104004110300010844001280100008100005400080020000000000004040040010024000601810800002060140000100040040000018000000010400000400001000100004010040020051200000504900000000220100000088010100200a12000100203041080300000240005000042020123008006210c020409013a0086020080018220210113012100800040000408010050222401a6003400e808008680601500400420200108040018000000100000008101810401002080000000104004034002832800000004084088200088008c20920000444606800001001100400000480020080040000020000c01400040c8200000043c010408000001000008000010200888080102042010240000001801280682000080440800005960020250040010004204200922008480040020000440004018800001880821049002004200021000060064103102088400702100800004000204400000200410088008040004002502000020014000000000803804000080001200000120000044080000200810480000021000200410000600019105040200802000300400020021001000000b0040008020021031122080000000950000640000408005004210104280000080042800018100210801808980c0000014812016800040040002200100808880010040180089002013014000a018008091040446000000141000200011088020000000001a050001000100480900040000d4800214208001810400026801100400000000c10000284002080ce04400100211400a02022000014480024000000800078220000a060203061001404400038800000884011000180082002402418000000004000010a00214100400048800800181208000103301000300240200800000a001000806080000204082000801200000058a0000000000006008000400000c00022141010000004011a800c002200000000c40000000080000601000000a04000011000000152000000000800100440210101120048340008000208100c8a00c008200108460c0900000220410014401008802000012000900008052014080009004080140802050022002080001048a206008c0c0800012000480000401084000009200400b00010020120000a42000020000000801000803122104000020000000000059025801000801040800000060011000000003400016010000002200002044004026800408800011100200082200020100000dc002000000000a810810100001440000800400000060000028440014103008000080220c014a4040204111240200e01010200c0200490800000405013200200000c00200030040011040300040040004a0044000010014098a40100200800024020240000000522050820000000084130200008080a004000400804042000400000041000800220000004090404040a05000000010000000000146012010210000900800c000408b86000010000010e0080608200004024b0012000008420050000040403004b010000000000684000201020020005001000008000290c808114000082c5100180408048100420801000010100100480010050020040006002010004000800e200000004802000000400020220000002022020200088000c805000008320804001a200801001a80400000201101001030540100060445000200602180800600020070004009100018400c2000609120080238009001840044180814800200c900388c00d000001110c000000c0088080004010400008840020102000500380000020060821800304400b000004008110800100000c00000080040000000000011080801210000400980000c10400060000008000404000a0099000044004001040c300100008249000008004000602000f00001242110006010400028200802a10000040000c000101098000c1000803c080140048424010500020000800000500000120008880000000019106205a000c020001aa01100080823041900400114000102260800420041400000008010000008000000000208008c04040090020400084000008200020411040000200200040000080004800a200100020800041840802420200530800010040100004000191000004480082000000040000334000000a0405200000c4308002084880001020040100000080180010080120011030800081800110400200f000400020a0009000018000000200020400088a01001000048060480c420000640002002000040000008200000080800800084020c000000001220000000083823122805080900626400480880000080088000000840000000c003430000220002020022204010021030010000180000100300800041800000200008802488000c020100401808100241a00044000000020001000000000000ac9a00000400000480121000100001208000000000008000000100250000020100080002000000081000c010000008c00004802040480000114008050804815000000c000040000000040c0400000008000004200804040800449000000200000008428020000042108202400009410000841060490000020010241011a040835002001004006000000484000000020881064000002000410000000a0200028000438800802244040000d800200100002001290028000004104004000100220c1000004148008012e000000200000001000006011000009008281004402010008000000004400001040000100008204400800008800c0000040120080040288064003200102010004a0000085010470803000800403808080000400004800420c0200212020050400883084020080000208000040810040002000002080022002000091000008012001000001c50000000802000009100000200801400000000408284100a01408060c00003000000400040400400000000400000100204810401100012900100040524130010000080020080408144400100000802000221100040400020400300005808101004200410280040148210230000008080000e0800010004000200821000000000806404000a6d91004000409300004840008910090a0004200e000201800682400200516040210004010080022001004000004028a081010420002400800441018209100000000809aa010340220090410800002400080181001620000400004088022009024000088100220d130000000c84402080100002100040000009040010000a00c08c010008040010020002a2000212400000c20804082200102080400540000011026007640400020000380000a0402200011000000800800380102080000100820440000400804180200c080610510000002001800000000288800008002003000000000000400200600040100000940404000060c404000000a000a08305830080004221405200000010108004002005002200002a0040440402800220220011202800003004000020000000022040440001800a00100a030100648020a410014011401000420800104a020400004200a0090080040204040000c00042000300900080e000210102002030001000800000200400c800108008000030080001060000008002200080e0005080209100440800961002000806000100c400008000010002000a02080000008000000008c0000220014208010000022003040022400404100000048040000020004000010004022600c200004c20001100804c00810060000014802000000202100410d02800090084021808000030018803c08002002010000012a0001002000400002620000000030000024010110220000040820401410002600080060000000020050000001004708200c0480000000090034402040001000880000021008950040220001104002000000400080000c100c801602800002041400000002800080024010800200009202000080080041000014821082000000048105402040c002409094048000000500020100004000019060000000000020040000e012820010000000840004040000038040912000802380101100200010032040020020008010000820022046900010220110058420802801000100000020000040cc0200020051020880009408024208200080220800060000880440808001040004000800a08a208202000000441020060100888204012f8008000040000090010041402010010200102000c00010008080a40102000010001440402103001902084000000081840000808104001204400a8101000002004004214020c00221440900000000008420020020030009002021200100a20240200010090200010000004440044000010008600200000050c4082400010c8440000000000d0260020200080100000000001020802c0010008030001008800000010200012000404020090022004410050408002002044300800000000030044280000002008100000006200d084210248014c2088000008004000400101020000380010030828040802200408042000081900800060600100008012000480c090520428082240042482000d001402800200800040411000840000004504008000820401940880000040200010800008021020042008400d002820204212220107000440004000450014200000000000040000000100200000029044800000000000720000040200800000016008000001100001004402204800108002140000009880000000000040000031400100002440100082080002002002040000048408001408282000000003000110008182040002101820000200228020010000203040200000001208100050040080120002004400140000060000400402020340040004008020c00000009080082000000400001028000004086082b9080c000401991480020000000080000000000801000000000801200400409111010001248004808600200002320c00d0020004002806420002108108b2001084010088800001200020840c801110882084c8008001000808000081088100801020008000802220018205000000241000000002002084000c240000000800030c0008180a00640801004500044102a0008cc000004008008810000000010480000100240a0052000000080450440848050001120000000200210800100818040002008120a41840228000200000040600000000090000083000000220010008000002a34084250140030100000000400000400120481000419000008000000040400000010008082060000080002000100000040000431002a005001a20089000800400101c10110000100000280009001000029100040080140000e100208028042000004800084092000000284002000800800124005002190200c00000481040100001100010c24401040008008008802400040100000901002010000000098010060000089001000000100001040080010080484008080010402c600000000001182008100000c44000030004000048006008012402800008100810240088100000000120000901004000c00182100000800020010000008000400044040400100000000002004000864012000001010142008e004108200010000800000000001c004200002210004000000cc2840000140010100000300020000a00448030018204198e220910008a01140b040001042010048104100020200010400032021400100040200000001a600090002020040000008008098020080003003040000100004000013000041050000009000108000402a080200400004000000001200100004080000902010000a054800008000800020c492008804401080020a8000102001084080204000700016220010030006054002000892402200229b4000a00001000001a0040004000801040040001080040082000201080120100000084006a00100824c0090200002008000401082000010411004000040401800080000200008000001c100000400802000000320d0400800000005007101002c08a8040301840200000204010c00000080304000000004020031042880004001008c02408a800208110082400408003080000150400050003000241100000000000103054042020000800064201c008044000002300404c10408220384010200000010810003000000004030000142000104024814080100620010021800a88002001010000040030004002022882180a0000400204080000420001120002800082840081100220005002841442001281284400600000000ab08c0030c18000012a00500a0440024010000c08c0000021800244052017004081800110024a40a08a3200203104200041801a008c20531420024022040210081000400200011200080040001004140000904200040080030400020000c00a510000100120088000800204270888184009000000010800028200421811200014108004648820418060c5000308000000262000400000a2660232000094800000401004823008003004004462110010028022022011000190208008a0489002002200800022002400801d8400002801000802800408100180000032018080001000110204000505000460a80000101098880483120008000000320c0004008024000008002020010001030400000000084080220014822400402c0c00110c0882000100a0008880002010000803008000010802440220100086042a2400200488860100122880a20001000000004000280800400440012882a4800801081100090002090080018880005200204890400264800a20801e0418400500200141000c80040cb0180480028018000042480030101190018200841170041800401100408e01803040080400000200802400220400080020102a0021508010010022080014404220108a014081020803cc21240040423841000628a4001c460c0000260084600401050080088000011130400d204000240840020003300040006000024800004000100101000104004c0400802040002810008088800300000419000220590009080000089022008202400080440860000101400020880200010024001088804040000200814009800820020008002c188202000040420c01100002684000219001200128042040a04c030441c408000b0c0100401005208340080002c1220184000409602210200100040000000810000020020002084010000100000e244800040002420801020080400202014808400000412001004001000118000101020004082000322002080442011d110084004081200000020210000010040000400002498004601010000142249a0801410c05021080001048202b04100008024002800a00900200000000881342480140440000800008408000130284002410002400030408020401400000000087a08410080040222080482000040010e018000110000000006001000400600010051220000106001200800004c0004090280001020001800800820100004000e0050011088200810800000020006200040004408011420000260002001982004090000010001002015102000304800220410a2000a26089820810000011a00000484300048281000400a0318200050800084440002014418000c244001004000440000000604000200004340c400001220001210080004008000c0800260100094220002000000800010200108020900800020048020000100e00220010108000c220000a000020040000000000020000100001000040030003000000140600001c442a040000800500401071001080400002024018028001000008004200000000000c40120000444002094000000a04000505c0090400022209020440100b092000002000801280000060000081200028002002a0082270000004010040810620000000002204020200030000011084048000002008020900100804000024080000080221010000200008001020208005000010011041004080408604000410300000c00200100100004000012000004200608200248080001080b040000000200000008404201002010204002203182040000000004048000000000200000401a00028860060020181010060010c10000801001000080000220200100102004082002000000211011a04c800e2980048811008c0148000428000202080021020a800040000248002200004080003622c000d000084091209820000a229001124082008004604450640030800145231508200844400020000000480604010208000000a00002108001000a10a80820070100054805032a4040c9404018108000840000001800140122404010001000081004010a0640022000104000804018a288006020000b05c0200100000030a0042000000400410020000000200400080200041c092080440200812160800108022200040080060080840822400400000000041080000003800002011000400212002000020440220200028010002002000242040d00200c00d0481204000204800240001000002608910214068011002000020840200601000010002800048000000012000000000000001000000240140000000004000002020000028481100490001000a522800000090110004200010010000006100120b041900084004080800020080003001000122008804c00400420224184001008010000278000c800401a70020002000800a0800800a08314014c00001840400108008100284010020003020802040005002020008100098000800120014a5200a000059b044026002000002210008180c002000300200000440050004000004102128004110c620213800822454008102a200c0800810400000080099000104400054400502010900019041040400811840ca401100000000244121200040804800200010040802080058400000210a00801811800146002000600000020448030a080000001041500002101000394001000c800204141108080000120000040042896022400040108901400840040020d01010008106000200c4082288010201001000000000b0000100c80030001008001205200200300a408481002802840c0004800013882622022b820200000141018080001000520a0824a00e0023a0020090041410084000040a160000ac06c85091820540009000a800808244000110104220000800008400020211020028100a0006c0a4020102209038020103408a0446000080000045441000840900002000032041004060002003204000000000480000069100200080010c2001082080400002010089010020008004006004001800080412108820180042200001180004600002812000803008100408212041800200402240205000230c0010090000000b220580000000402021a00000408100200910400020001020a8e20050061080004000000005100400400b208110000000101800004118800000004002488080c002000891000810601001800e444c500400000000c036008800000a0610000080828101083102001010700000000110020104002304100810101828040602990220000048200408100008101100004000000018020280280080202040a000000008000409200003000102100008210402a000080c800408008ac08002401040800302400200010408608820a00044080002000a00108400080100c088041200120000104010418008200000000a0000400804000000000084110000800218020000000008100021020e1001020180059004c82204002004900010a880000a40200e200802000320c18800000086008418008100803005000240000019808000121080206a12000081046b02a0040001088058000100131400c000001000c008800001004022000001c08e0404000012011248802041015000002100100000200c0000000080101020080400910004020048800400811208010081004004808088060090000800400d000080b400206000003004800000030000800000108148206a00001000824000000902080510202002408010000000099400408300100000a4100010040c20b040081009400540020010114430260011000c00000101000502400040400c4000510002000030000410900404000100010409a90003001000000200220040001160001000004204010008491203800012281000304024010022000000001202084000000300cc0002070282008c8080048020984020a200c940814402000900001008100012201304000005048a448000021181a0880002112200000a1108100082004020040a58081100400101008210000040000000110006400040142003004846908100c25000500d21100040005082818042221000c800000080000102c804420180000400280c406000310600000701011041000208000c0062088185008808000002001042842000000108010080020000002048a04010004000160000000080060000000810020008810020000001020100084200010030080000000000000c000000010804000400021226400000000000000044000001000000e0001080840022400100000020400000000c0001020008040009200210000884000804200410060001490002480a400010000001001800500800088302424840c10014102800082200000004000410020980110001600d040084108200000188400c03000030380088020000101c2808000040cc02405240420092410250000082401004008000080005480000000004000412080400130001a00000010100200080808002200204105026021800805400700000400704c4043888004081460000a000808001805080060280294284300800001000800080000808000200140880045000090000008c40420000004d00140240000284020000402480402412304940600402208802440088121010008a0004000000016280008000001002001800401000c2422000108800600000000a8000000700000010000000048002008200000010a00020802204200014049a008282001000444000200800180100004000000004800012c802c000828034a00800000882042000080000012010019120000600801002002000802410012002000c010602004100042040c02000000008000210a20001000488051000004c0020e0410000230486800a1a00c4403182804020030430021244000040040002009011400000280000089081000000011002003022048004014014001004800004052440052000000000102420000400021000220010000000022112408000004030000420000000200000400000801061c200044002040091208008400b00d401000080400280440c840c0048808022400204000202280980000000020001000000102000200000084041128880001010084100040102a84851000300001086c000203600c0000004002c00100000040000420c0000000224c808a400240000100000002000006842480100a2041025202000000304c13000002240200b00120000006000c40000b48088380402000111020c001c202420010104482008080020424024022008000281000c09104010200401000801000024888000010a000002400002502980080480000400200090009c2100810148a0024102009006301000800000000010300008440204000008820008300400000610a222000004000040082004130000090001302800042002000001200980000400020101404004020000408c042010404d08040800070082040b040140020810000018000201006290c08080000100101002440000000100000000000408000002014020010440800000000041010021a00050200041222400400022018120200000c4000000208040020429005026012200004108300010000c0002100004108a000100000100c820602002004402640104000040029006008800000440001000800088000000804000001c090140080200511202011100800208200400101008800048000010d000000000011000080c004100040000000810840b000b1042000081800008000000000900200088000000081000818006400000001841020020200904100000000024032010018008000490081ca840001c00081400000000020300400000020044000400020000008000000208a040000a00c0004882006020020180402c00000008c082101008000884040021280100000003000200059010000812400020050080088044c1040280a98220100031042041101000124000803c0080000006a0601180040a0422006020408008100000a8042000000000200693200402400000000001008024418410a09000000289000008040000200000000022822a0e00080020480000a0460000010440300102010008244824010040a048300000200084b148031001904401020880000225206110648808000000040822000113104500440000080860240084000000400002000007800000000001800201010410a0400000000800040000001001808200600000000410048c0000002028001801000200200090080048000820508008201002600400002800020101044002001808a200010061100000c04002381201100200062160800040000000000402000001020080400281020088001a220000004050034001840000584180081c104420c60010a0101808008008410722a03040422400b10200088000000003000002000049100600260000000040400010400000c00c822402004054200081084600041010a4000008000000090104000089010058040402808400408401108180210620000800450010001000108004000211810080220180012044000009000001000a02a0800020c0c20080324428400c0194000080100511cc00000000200c008400000600b10400000940030480048010040080004000000000c000002010500c03004100001088004002000c001000204001000080080000344a00260224081800008400043000c080018d01441000002081280140c042008008180300200842048020c81000441a000100001004480600000200250700018800012044012048004405000080010000040050002000000510200241000026540800004000080102080008080400001000a00104402c000200010400000200100000400004011042402084410200180208020000120083002108906c0080080000088000108002002000000440400084100480500020000010046200240000010101000000002020088018000000029004004200208310500000448000000404152908801000402100000010042081002000008020008002000007000008a400300008040288020100204044002000061800460003000152080122202930c4882080204040210000400008400020004000000000000000840900c6b000100000000010430304182b00600028800020a000011401410024000000000201008080404000a04008000ac0008090440000015103108100c00040000000000030100018028000008004a000000001000820011502080020428040880008800450918468022040101200900080020884000010020000000800000020014801300005d9000000e02200100011b4020003008030481000100580030b00000000032080000018000010050a0004280000201820018000203005008000100000400004902000008104401000800000000110104008004004000482004003000240008200002002000020011800004000c040000038c00100000a0508018012801000100000240188118084420600050a104041010040200005002080300002000060000200280b00008010000000c401022008000800044c00201801000184000020004000410010a4080008000000020044021205424002200181a00184042842112c48008004000000802800023004082080100008000002012a011060080010111208000440000020000000200010008214020081800000008202020000210010040018000000000004200000810850002060000020100204010084044424002400208480220a02002008000023008008210000400040002000200004000a48020000021c0440200008240400060800288082200000200800048002000000050502205003000000000c00c00000830108001020402000000200010400420002001020000082000200000820006104012000800081010008c08205100000004004000000020400210340004000000013048000000202000100108000c040200428041040008088000010001000000810650044804600000028480208010c000822040001401080804002680a0022000410000084000003044000280100020014240000001003000104c014425880024002201800002222306310104200000000311400001000518c8000004280044004e008008100004a082010001023000200a4038020400041040000580004b0000400002080000000801022200280015400058102060100400800804c0000020018000002000f000000000200000404000000100080000094200000000482000c058020002481006002006400000400004000100088002014802400400c100000880a14000080100102248100461040400004001a040302028400004824501008400084082000014010002002000000000082008000020201800480141000116081200000020111001000040000045e24808431411141c040224000200000a004021408400000200001800021014100240130010010080002201200008c0061000014004400001001580001000500120405260112010010240000400010c5800020003001882080680000800440012018048814200001600000880800370ac020020000824006100002500c806010211880190100004110004040408800008c014800000000007c0182040001086000088000080000120024040200102088414050200030c0020000000102049000800500100000801100200081400120a80418002048a12a018064011004002084104480080c890402a0000009006100004000000c02000501984000008084804441710408044800201011040000200208500080021000510000786800020c0300000004848800806000101000410201000010809026106002127220202210800405080102182801000003000a4060040322014244801146000204a006000401000403000001005060104204120484024810880804804080004048c000002000404d8000020000000410000200500140000100400400840600000000c006461008140a044062000005002022000800880000010050011040000041802006020080200a0080020018088000a002000080020800060001060c0328008200a13a0108920089006000101008a00a102400044880200000040844822080080041000402000400c00201681102a12400011038080400802000004000420a09100480604100280010002800021000c40980200008a0201024030002000000011080880080000118000000000000400412000000ad4c00208200000020041020000000204820c000000a00521480204001460000200024001208203000200200001000584c820a0008080200026018000a02400404201158080010400000220000000084a04000481008404aa01d00002080404260000008000032902805002208086001082600224811201040840008008000014901040880000100190000200830000080040102281100001400c10020010284000001008020000208d400800000020010088000000012200020820091006884400000420000000002042088060002008004002411000200018c00e0022040002001800284000600020110425082000023800134060c1020018028104401800200200200400000028060020002100001107180000880000002480040080020018222014040121104913000900385522240040010004000004100024c8902002200200022514448800008b000001001000012900048080000000080040009104004480460204c6080120890480000040002100000000000071080480200144000801000b0101000021020000407100000001002000000a00100028008000001102000128280000440802404042099008000000e110100008001052200000002102404040001104019044002000130200200940610000090040000400008042802000080100000200100a10000120080040150100410000008400211240000100010000040200000009802484008001200a0000006026000a00c032000002405000801000047000000600052000016000020c02450040a80890200820200010244c00002008200813241002280000c400000088600610000010001082492804030a080401000400c820800124400840080080180008004810014004004010204000002001400080200101000004020920020000c224040840001000006a00a0001000000000204b000000900800030101000202040000000010400001020010001000000801801008600102880240001100404200010200440440080028900800011000b330c200048000000082000004103401480804000001290008020180038808820202023000102401a808800208010001030041060080800490024018008c00a04832000000488090000080009001021030000a00c002801080000202111000000040000000008004002019c0888d800084090400240400100001040000402800a0c420001000400a00100010440086020000000800ca10000000001004400229004070491000180200812008c0000208300000010886010a018041142002a00001000480a001080014802000200c4004051800600b02083101006100088010280000036040004a001800024001008850400280081720002004800024200000010c8020005000000800042002000000000008080004142001120048004050006000c20045040a0022000802041000042002800401820c2001140801004000c002411200810101400000050070200004241a08081082205002010812004010048080028186000000009804083001000800800408810082000001023111a04000401c0000000204010004800504000200020400514420030c082100018200c0100400101900a000c00800900400040202011020040004481200044001011a800002002000580080220000100400280006004800409a000008102c114412b03028428580200400000800360050008026000801c01800000020000020000340118004004008909080000043100400400c6012000008804300801082151044000008000804002040000203000080200000101014092001840400010000002002060000004260000810001020000008891801003000008820088270c1200440000000024c0000100001000004202800020450240380091048040000000000042200220090400c000490100000020280200080a04000a0280100408204190020040044010000000200a024500800c002000c28001902220020001a0000803808c06011204a104006894210800080046010011080004015620004002043401100a907a200021860004000300204d402022008000c00080001002200000020805000f14003800901300280000000064010044080204803400621060000046120100310040800001862800882000200a8040028000801000c08408800050020000080040200000050c2020000008059000008000022004002206500180aa0081070411003080024400806080000630280090002000448000040001001080c000810000004800400200202de042000001010844080000080900608448040400084412101500040080800c280000400f21a266a000018100401031000021400040a00210081440026814641005004710000c800a000200018002100000240080890481000200260040800881a008ae100000108d100000201400060442346080200760000800000204c002000082c060882000000000408408020400040200000010020088004000200c002001000000000000100400002090080040002080080400e00000002800000100044108498490000013800004a920080c000022106004205001082220000880c5000409000409200000280000310020002080000823056100900d0046001045000200000228820001400000100405000000030a5044281804a0020021881000004010200040420043000003108006100001004c0008320148012000000800800000000400000b3200800899000400010478101000040080280004038a4202000082018b0100005308c00200000800c2104014008050c01014003045000000090408045022003202000d000110400a400002000000040502009c00000060103300000620010040010087000108100490200030080000044480000a01200a004000808204422840000608108002230000840400052aae0048000080182004a210480140602e00400000000041000800000801020000005a04044222000c44000010180200000202190a008004008800401002401000100100400200021000100220847008082400162020882a010002002020000260008000000402001041130408044c000400a066502080c000001004028000aa03208210801400000102740090108010048801403800000b0064240040000834082805001810050010012020008100004408802400402002000108a00308c0028080000510420000a0888104048005008000000002008a040030000900220020440010a8400c02800710000080000001000008063004010000044222e4a2c4418600000c4404024001040100000858412180240c0000c014c048000000001c01044402000080000402400000000082010002004800001080400000080000010000200020020890080180024080212021070813000020008c8000090400000009801000814001208003422200000200000c10004000044081010000000000800001080100402100000000410420c00441180424280c4000082008004000040200340800001000000002018220811280a00200041020a000404480410000000120408020002182020048280421808000002400405200240000007800848980404000541120200050000004000802008825c0210000914048100001020295020000048180c810000000d11201000001884042244120068a000400804008000005081000140000200000008000000820880000000000400c00c0208000101090000000000004b1000020001005000e00201600800c04320002040040028000104000068853800082000082220005400000402090002000000c0004804820120002840800200008000090000040000004020000041224020002212000000080082440002408200009810600000b00b000081460104004001004138450e00006808080800080101000004201000015244208a00000041802321009100100200800010000000500080002282208001440060100802081650610000402a004004010401000002017202300040010200000001088028811004800000b002040420c002008100000000400a884104200000450ac00400010000850060201000300801010100000480090100400080000200040008014004008204844000000800000001020010088020000800000082004000000100000300008010000000010400801400880100030281200001803040000600000000000080b0000a000018004000024000809a00054041a2000800200210003900400c01000000ca0201200000400010a000033800021426204085000180001010200440040008440010000003008c0600000200208000002089004800d0040110018800000014048004410081002480100000010c5102000a8000080003100000001000002a0000020080001020000800008002884084011020200050004004403005006010000840a000c106010000028000980a0040020000810080020001300600a0008000002000408481008080081000002288050404010012000000820000100089108e0012082600000000012e00002040101040800012888000c02004240106040c000101100c028421200000c103023011001000000002000014012144400000880010090000200201110100000440000012002300024000440084001002082020004110001000c83010601000401008088004800004000400088604800013500000222308110008100000040100002000008261a00021440080000cc2201000048d04a000200000204401200010000200000002400288c1080100880010004002104102000114040820643842c001000003200100400000058910008000000110010100005020640c200002000000800004090008000002209408080006110a001280004000010100a0040000100014000490a01108080c00020114400022001026080000008100a00088214041012800009000001028080200001000042080004090000000040082000940008100000c8a48002001000460010001020000410000002400268010000000c840000008000002200401240400000049001180200000080801402803028100880000200100000207000000804a8410210000280030000200000042108200019202002100000048450420100c09102002000200c100201408400040000120100400400002002a008004206001010100040e00200204a20020201880004001000440401807b00000001004004110c0000088004084100048001018020000110011200c002214002008415c14000002006483034110030840200000000002200230600a00000000000022200002000018041002010000062040010a2200c44002000b10488080002c20100062002002488e00000400c480808801a00000000140008000000000001304000020408002c8344000212014010a4002010108015040011110021800046008200400008000400088000421000000991c2400080000000240003040100086001140000000220410004001100803204000000000500800000000000082800000000008042008122090c0050013081000000800400000400072020104080030490000400002002011201884000008018014044200802802800000200a0802041106000080080450001018016000261200809828000005812000100000302808a20a0000008a42c918800021080e40008c0018401400003411802002002810020800080880060004008000009c00000202240200000044b400080100100510402800018001480004980400800050000400880000c6002823040180a109101888100448494110000000000200304002439000000a00250910005188001800892000000104041280800688028d8082000038243908c004050c40020200000001004450080020201000482000080084012000000028c400408030000000048208000001004000000200400069142000020000002040008801200004600e004014001d00040082800018628008000012e048000401012401005241000420010110240880008022000800014000400300010101081110804200221300500803860400000080100280018000004000642008800e0000460309000404101896806004601000a808008201000a040000401a31a00040020004140210108200908000000c04d002040800801000000404382000840000000011000008200a0000000010650100411a90043000000000002031000c120000001000081080401004400008440400100000002001000500040000203042408040d00000384a408400110004a0840000050000100100000000188200010412000065a000010000031020082008004600040a008200010840800182000280110000c400360000400002802400080000a010091000400200040003400900000100001000401020803047300040090004040200280080000444000000210c4100900080000080080800000000240400094200040410031050000008000c0b05004090002040012020000200293041204040400800802400200042800108000c10450080040000000100000002208001400c00001000000000a0020000042800020001110a0102000000404424430a000204000400840080004010108004088284830027000080102100000200442000004000020008081000002540000800000020400118a400400010082001208000000400888c01404020201a20200100498004000008401020000204084084200640802140020009105080000661222920400040500802088040061404081000081102080021a0122001004000004000000c0000000288001020804200b000800024001104810200022008008a00001001000000000008020000120100002080200000052014000205000000040010000000408000889008400040c08c180c004060001a9a8008160a2002004110000010054002000000000000104200080400882061820000000200000010400084042400320080641100000020000c00000200014003800210200220101000018250c1002008020014000009000000800000002020020400000c0004001401008080800111000004800100000000000c004010c6204040004804a80300100100e18040030000000880002000100900020008010004000001002000900420210808420440000880400030722a00448000041200a004000112200800400000028c80002a2400000c081200083080408000000000080003226e61000001025002102a1080002046008840200000000180082040110000008008020408000012140800000c0064002012288000d1022082020088000088e004000000208101006002200080090000201010014220104113800010001420004020004020009042000822041004800000000800811608800080c16005000019012844e0000180140a0400a4200901004d01000806400102208000011208008200009000000008a08000100800100000144243080004060000c01801004100200100400000000000000000000000800144000200050024888000060600022000148400002410800008000401120910020001100000408c02a0208000800000200040811000030802102408200010012800006208000085050000001080004000141208048204091009000804080200002404000c401084c00002000004002000022000001c00080249d40180002000108080040001000002204702601100488100c40140000000000000000446c010201002000002201304000c1010806000000280003000020040008000008250200c0000020220013000000000022000040401002208108c0000184200002402001b0080000000220411100c034200c41040022c0808460a0000002289000c008d010801c00800480140000184010101410000002000101002e010008002112300240004400040100284101008110010001220020001200004084018104180000050100808400800014011880200000071180002008022000200801041214400800802006c48000002832011001300600408840000160130018824008520489c02423100009124402120800200870004012100868000800440a008800000012088000210000c5100420002008800000020060022000000042200000000a101008000040801308002108750008000011020001011200228000200000802020020100100000100000004000000041040200000020400048022022030402200c80002400400242284880009000028000480400003000880010400008060000040a0000000c0084008090800001c00241821084290030000080108c2080120c0021410009002004000000c00002382440a80000004411030000404080806004000000208010008000410100200200000000800200000240100004000008000404d06008080010280001028800402002206001004000200001020000000000000040040000200000001024000ac808a000000004040003100980410008020001000400040001000000400018410002801000100000000200000100cc0008302003000a000010001200430080000880094010101008000000816110800010004810a00080c5002002006900e000400204a014a01080020020041146208086200010c810d0040002001140004010100800a400002200040024000000002004010000200104002002020000c0045000a084800402100400141800202001140880000200018800008830e838a4002100118b60018060198104006404014001001000502000020000282018000023060000010884080800041000010223000080082040280000e0200288c1010d00001280200004000400000080020103818004200014010200a0040200004004000800841041810040409240082041444216400204000009400050c52040020084100100122080141020000082000800000210108089008122031000000120c010000400400040000001002002088010030420c00000900a01000000008400220100000090080080000000c00000000000400080008005240000800000007020000100128100000010004040120020001c400028208040001101440004000101b100000204480128020100006004114800400807111400002000308008008040000440001002c003900000000020040218a4c06120400000842800000140a00240104400001000021001840802200501304020040020080a0600a0800010040000800018c04024000001000000298100010000102100004008008000400000400002a002109004040088018000201010001a00800000400801814640a240000600090000000005084020281000014800000080804180011013000410000083808113000020040002240046080000000700004044800001208900400448200450081001008084000c0020000002088202000000400021080100900480000000014080080100000080400001c01000000092004010082001000100000a00001110802008200250108004010000800848000000100080120000180000148040020400400002000000100210008110000001044060220184002004700014600020004010050610004221c18088002060100014080810100008444012001810008000001000000200000010038020800801c010c8000202000018040000b280c0020900200008800100008d210400040001101018000000020004160002041824808802400c60440084100003880200001000480000480088100004080000000000004000006000000a0894420800000200084114000242008000002008200a01020002010010010080200040044000040000208000048110000804840000000000000000100804480000142000002000001200020000040040080000210801000009c0441200000008120202023000834000002200022240100048000000034011008c10001800148504400420014816011821408200a000042080008c040014101289020401a4090000040138000008e020201120030000a00000888440010200000040002008210408070000200803004410104d804000041000019448060000002200220810242880a4000000090000000002110100040284010010010048000004420104210400c14000440002108000280a10214000403600000802050340098530018000802128200820510000a00000120000004008041008010800042c802400002000002000884d1a0081480700c124881200c01228040000802008210008111480806000100108882028020018040000000b00600402200200040808010004080840804000000000800000000050800400031108064000500808000e08001028004400000a000810020010000081400054044010085000001000800000000040000810000005001028402020400202a98080200308004400814004002851010010400c08225030908000108012410020804c1210500100008000110001000a019020008080000200000041a2001c0020800400002080002c00002010800402011490240400400820168100204002008000000001401a000000a00088200102160008108404042010021000104a400080028310b810210408405010200110082420200100020008280048040a0421110091089804014082a04000e00a010404801020000000184000200900208010820061000000202008a800100310a001000208603007020c98080020000040020c040421008048010088404c8680070001080040000004058800400000842061000308128408020450240009020a80b0081008021002118004002000440800010408010050008001100000000020287000100008001030100048024002008000000400000080010030000101088200069000006402003304804c010402001000800a0008030040128c404200101050002848080410100040004890022862040110400a00061a4109a8408c1144010000110020800022002002100001500120180040052011102000000e000002080400001040010802300108110010072000410c00002080800401200001000110000000081104000804401100c11600100202881000000081802802002020004104200c801248800000022000804014022008002000000001100500400c48168010a0904000000408a0024021002884000000041800cc00100102800000000128008000010004401800104010002200000004050280800008410200261000002001046080c013401000090000050000817000102408000004001b00200808301100400208424030003000800102080000d0420044010004040420400100404000000000004d48400402045002e4480830800e0c21000010080b0024092008204290000402900442001020004000038210000002001102100128000000040c3000110000010cc0020000102004200012400000040010200382000400200000400e0000000120c106400021000900200600002000000002000000200020202340c824041001a004044234044002c0008200010108020100400001c0004228001c00802000800104000200101018000040100009200a026400884840000441200000880440214188820000011002840002010090200012000000444120008202008804400200500200280108020010010400430001010400100060100802002010004a90009002401000e041000200001440000201400810080008045000008012001008200020c88000080404112000900406803000004404000000800092500200030096800b00010085807400000020182180000010088410080001001000282400a20404021443318060202083250001000080200040000410000188007400000000800001410000100004002040008054060008201000c044408808101005c030012080c0000008000024020012094205002002330848001460040294010104c000040004080120020400c808210000002000200400102850a00001080089208080451921020a010011006041100002a008004402a033002480090400400c40c002401000081278d0010010000600046000c18000244000000830001000100004410008830000000044000090200000008803000200000910090000000000003020000085401200010800028800001a0004404040c04e00000450c000d01204000000422041004001920000008408c0140110480204018100809008040000980042100980800100162000090000000002000800c404000940861080022000100010012811060034101002220008c0010060068000d00028001800080420000000004010020818000400001008b00450220000090010044004098004208a0084000018000022000a008000000040c04808102000000408020000020080004000000040400002001000802280408140018204409c00c4004420020208008070060200a40000400000100c0040104080000c08000000800000a000000100080408010001010840022000204800000611000480082200084000010010000000884001004000800200000c00a420441000003030002000c0000080a80401000000008000000002804002228400000001000022101004045002409000210c21c00100032210118410400006400200000481008010800088300821004080044080000020481012048200501200000a208005000400061300821001008844e10000a0000009104008a00a00041c85206180000100608c040210630080070020001004000000c10200200800000504050200010000402044000000005400002400200008081000814080214100410400000c8208080018410004001008c0042090020003008c02400200080c1040002000084114200000000000100284090000004002005020100410100282000200010000c8400480000440022c9001439000000e004802c00002402040b00120001010004014800000008800400000400800000001000100044a00800428000c860081090080000280210020020030050920008342000008180c090002400400a0200021008000000002084000242010280000021040200008000064230018020481000808000080010500000080000d8002001e2060000800804600200310104000200002020011000002000003400003005002080040410080000200000001018200061200100800000200010090410802021180022000104880408000000010000000000000000220a11120040408408210008268002000052600005000000002000820000000086000100001020020801a0140009000120001000084001401100080204002000002002010011000c000022001002400204000180120200130000806080032000082000022a000000000000d82010482608124180000800008000000002020000200000244030030122100004098008000e10029b0008c1044000030200000008400016080001001000000200008080820c4412104010a00000808880400000009010040000840009000084400244080000020000142401840080024040c145010008010404ec040200000100012102000002000024010080482020820048000000080001a000014032001006001208900000000410080040024201000000000112280800888000100980c000080008000000000212001844004480008011524010000190040000502408018004002210000000011400001000000000109003100000201200080c5280044010880800100a0040004d084004808000021000000440000400140040a00120080440a510010080800004000080108452000000000c80004000001090000000109004000800009000004000001400814200100608000040e810008440002020140000a80244001000008a0000600020850a0280011d20020e0000008000200000401000014004808110020200283000092100001284800000030040880104840281004048067000000001082c88002100084243024000c8980400e08040880804000808000048000080000c00801180020000548000020080412140002001c002a833006000040012110204001010008092080004004120000020aa000404100080020040180008006040000000a09810a0008004800081080000000000004200008820202844000280110000620201a404000402003088100100000000010000001900000001000410208180a0020000018004800000240800000140100010068c3222001000a080010480000800801042160108080022022000400c04801440080040110010028030802001000000004108220480642010040404040102088c80020000008800080520100008010020848040404004008701000080a0006504440000021080804000080820280420041042011000050503d016a04800000000841001080700004024084028000080800c8300008000200030802001000000001429000a000102600a2020400ac10148002121011004002008200211112009020900002004425404000002106200008020010010102082270803010102040002220322ce0000401401811029003004b04080010000006cc00480800140180000024004c1400100000084460002005002840002091810080a004202800808000082100a0204200000002080000008000908008020200090040449024008080a0000000129008000002000802040012401000801000420000001004802008000000002400000100080185100000000004202008101c0010800025540805202304202000080000040024004148004011008040201801004000300808001010000110041000000404200004000000801008400000000000000020042c80000400140800600000100818004100000008001000008d0251024801002009a068c0000080002c0800042c01001100800608c0004102208819002000400101000004044100200002003000000900400000000410202000040006204002010020800011000020080000100140014000000000000206200200000000001134000010015000003820800040000000080408200020460000000805000000280200024800400008d800000050222040004002800808064038000001a018200000144000840040204c200cc000002000000800001800000008040428250120430042000008004004200084a0020000000416400000800040000100304000000000112000042500008000800024400004020080002800411003000820208a06024003200a1004083000280000c00220004040088004128009104502a1008002004320000010001060000040180d0018a00a08000002400000080080004910000002040000880000410440100100000008006020000000222000940004210110800040400001000080200aa00000040008014040040c0020200000000006900052000044400400100400400082000020088201200401000c808000020841800200000000020000800440004100108008400a22400c400c002200004801002001006102812409000010000001000081000002e00200008002001184010800058020010000000000000060040200030800020040000080002c300215010000000400044004300080120410400a00214102401100100302000b00020020201000005000080004400003c000800a0468220000044050000180066040002030200002040002000a50700013600020c05022241810180004418001801200009883914006602609600801020840010044002010014803001000140502143180000300200064000200801100e0020010010004001082108000100095e000a0004000250004000046002004000005620100009071861080012004200012004080c010811090680044080110102080000080010410000088200080020a0286800045480002a418220030241014288002000124000110030120180026104148004408641280822180020900204089024558000001000010200024400600000020090420000010180000000001812000320240014a0801002200100c0200102008800100000044001c0804000910800000080480400000142000010100001029000200002021000000c000a000000000d0040004808002010008004008002006104280000040000490044090240c010010000101206c0820c001608808004620309000008c2206800448880000000000044002050414222500c00001480480040020200010000002080846000101010020484120280028003014240000000400800c0004008400010010230000481440000310c4002000004010000401000a0000101080308860200000d8218410021001200840010100004388028000801000000031011008122e241002408012001100000040080024004040029002101a80006220000180e0040102004404a048220400210e00000890341101000030050034808000008004805300a010000800c01000000402c500040080000000308010000080000020008002090000980c0042102028800200010e008c000020010211800c044010440000000040300100ac0400100000080004121019200a0210020080400c10000007000003101001800200920400800020090040102004102680000400002841080080a2480e020401000883400000000180400130000000010000006201004420110880003040002000002000060041200003001108a00b0820003282000106001000408c41000040010208010011110024c00ac00001003004130c081001a410205804084200400a481000322020000200800410080900441000010000045002301108010200a001400000441020080002008004100010020002c0004000058441001000001080010080000422000210898000009024c1000040404000a00600000082c0081000400100210010008000010208006000620000092000020010000000800010080400009a04000a00104030018040000016402a40000002010800420022801300008480c2048002400c1c1404300000420a100e0044016002118000204c020001000000008203140c8000401001140004092008c8040001080802444802608100000442841200040000011028203806000004200000800008114000288080024000200408040008000408000020008000000010800222a00210080000e402000000408010001000040004000100000040400001810000080004400200000600008049004000000000500000040010250120082000000101000029050004000414000200018240c0a0009220004004410004000200209004000000010200200008000408000004010441084c902010002000c000100220e000404200002000001100000000008224010000800204000200000000100000080010006008020000005000000100202000040000080200012882000000400000880810000002003580801000234080800000220000040010000018140060200090000000400000000a00000030090a02000a004800080008004100008080000000400080200000000240040000001000800240600000000002110000008020220001000c0088288001080002002000081008088200a12400250000104008000200100801001002000900000280000180040040001000048000c200004000a01010086800004000820204018442008090080009880100301000280800005401004004484180110c2a2048004680200000320013200000010000e480080222802400000080808000200019100142000026104000006030840868000200042b601002004100200a1000210000300200001100020080002800100000000800019c000020002802020054002480010110062030800080000021000000000402604022000800000110090064800004208004012004008800000000020244008002000410802471202980180100000020000000003000000000401021400800000020c100010020190010092201810400001200000001404400000004024060020008090410110000240000d402028020000000240218000900009110a11000808000001000400000040000048000000100000404000001080808000a20002e0001082008044900002020000010000000010340020c0000410418800019c000000201102001000900210c00804050200010040810000900000001002002a2000000900024000041400a0100005000024024010001400200040000c4220600a400010000000800002000050080400400000011280880040002080001028001888c0040021000082040181000020608420000000000040420102002600000005802c0020000012000a10004000000040000a00000000010088040044004004002000000c8000004008a40800000002000800080004012000800000510008400c402020814000401200000200000200090088810110010008040080404900040700000810042400042002040402281000400100100200080000000024400800801001001002100401020800060002140011004000320589202480040180200081020822809006004002001100200000a11840809260108000200004b1061100208080230c8000020006000000021a02011081240301120008a080202468010090082049070812040400018011048400001083108c80808026000040044022910004a002200010010042208000880044a042001900140418418290000022000000a0c0004000109008404e0402000011416200100890001281200000000200201118000020020200000080000800c1008004080230020a08802841040008c003000084000014200001000006008205a4c0804009082000000021000e000882010080904840008220100411042196000000101208000c00c400200000000000080001004c00000000080020004114020190880800c0002001800080060200040000000048010000000002040010400400004480008224000082208804a0004a00022000000000104000020c004000021008802880203400004612002002130100006002200000800010300800080302081481000400002100004102000201810a0002054801008800601814080a3008012008010c812000481800c00942010008188c448000021800420001002008006006001200020020891a0008000012008200209000049240000020001100040044100402850016a060014904c004041600418000803200080050008014101014461002118000004600020c8008604000008902120a128801007420001000204804040002040102011000008100862600800200000a4100200440c0080024008140064024000a10122040010049880008a0240600050008000100028040000204048120010000000000096000500600021a100800180000c200861000000100002080010408418002802000000100a002084040800024810200100080012000001048002000201020183010300000220020000000000883084101c8085080000108113080610400000040240300a28218660411852000200000000a000400000000e0500022000000500000420641980088080211080000220410036000024000000000820330064002000000000009000800c000008a00020480000100000ac002023008084011080280000000000040002298000009218c203401220840180009700282a4062180401202008000040000819048042002890000032200008000804404831400080110048022000104014002080002211001030826a92080018a00c00020a0000001290048010800063000000080002084020c00004a100008c08081160000488010006082821920005800041200000210008051040001214004002104c024408000802080902048000240000080000280022843128082200200002400040061048002102010008141000400040b20010900010100060a0000000400080022c0409061700200100830000240881204248008100000c020000010800180010109888400000000020004204018001000000010200820808001000010020a26002201409c46102104008040c0000002802000a000001048000451026000020040106012000000443804040000200000600000a400200000040582044890008000000000449820042000a8003008832408040c0380004004040300008005020008a00c0000210021a0441104000050101020060204e0000000140040060000011000a080104001080800110881120a2000080800184000082008000400900c020001022228030020000085086044808008200e00000802844000042608000019060c0101003004580400000182880245400010000441800000000080104080000808000201080002400100020010418000044018020000800000a401100032010002000e000003000842c001100003cc241000102240100026000000c0240280010d020000004441910040101001026081100000b220000440201201044c2840003041400a00001080000342048040820080c1210280100080020000000120002010020200c0000188214228004000003c02d40008000000200080040801100450052220611080400182000060000322008000912110841060001100130011400040020484054400002000a0091000000400006808200012800a00100000082000190010000000000400108090c40501900100360302404002400002641880a80002080304a043400000200800c6011000900800280a00001c000e000a400800000438040049800082200220e0000024900048002000118040410282126080000004104000004000200000200000440300812000400000110000000c00000c00101080120088090010c2200000000100000030c880146550800408008800202090000010421000000240040090480200052800008000480780620405000028000000002008808000020000a4100088200024c0d40180b00218a0000300010404a00900200040002440000202400400020404008004100245400610004080026000041a02284100020000040822b2000020e130a1404a00300018105040000028c043000000002010120982810411820000000010884098013034009180021000000104182020c01000000020551805007000180288800c1000002ba0200010801040a400800108004180440600200009011220a2082c1002202032020000040020000500080300012024480a0404180200004000400000840000080800002800400000000c0000100000608040000000860a400000a0148180000800000018040883400000210000090128500804000200800c2040140001a04004a0080200020800800101810000101001c010001014000400c854000012800d000180040800020833040208000032041100008004480008020800000001000200200010018202940024050040000400108000304189024090020002202084000002001828c0020044002c290020000080c00000084030230000000304800100126088002401000019002025080002288001004020401800088000000000000301280220108040104064022288c00800a0140100005100002023804000193000804830008204014043000422002405024a0100000080000e0000d200000383a80322010000110005c2106040000408440182020a0028021000043000400004001410844800800001801000201901001410000022001004008000010825840051000000580400a0800804080208200c8014044004000084100a2001002088008000102040a2040200008220048146000008002400008010200001024081040400204100001000080004000100008020200080204940000004000000c045008100400980000000486220080400208000031004501b809803804021482200500000401041040446084204088048100410c4400412020a2688000200006028030041002062000008000000014802841880048000000010001011000800200001084000242120431c50405120002000210401008020402840044180449a2800c21880000200a29120018cc440b0000c10000816400200001484001802456600830044808446016401001820000008000000640041009000044001000207000480101900000080081004000058020021860000000020200630208040110000212004008108100000058811084104200821405020000880000802800008c8020048422083020410821820e0008000028400a800010030250111001100040100008e000708210900420112800120d000000000220802208000002900d000000002001102000002110201000000050006107004008208210c00c000052001c002400800082000800000000a38060104014022000006250000880800013440280a0031040c01421101284180008002008028800c040c40000000208000101a00428c020a484000810000c0710100800010003820000100043b0800000081004102000000000c0100000044201038a0000009060280400000203000881000000400202310059400a2008081206440200080404000000000802c00402a01040181480280100400528000001002200011410048800082440000108000014020000405222000008080000881320440400120000080282000004002810200000484088000000000099020020000042001000080508c0100070204304000002100068002480120000808c12000008840880008140580010081100140008010004000210811040681000400200008200c200211008008040c170000000009004100200128024000200c00404404200048002800000000001004081040081000800320010004092408000000000410800000000200000000048040001800885280410108800300500a80840342044000000000c02300c000210a00282100900000221020800044002018002404030c012094009c0481300114000000020808e048040010000c4004000010420002121204013880000200000240a002001a01a004408000200800806008000000400c02814006000806640020a8004000018401022c0220280008010004019800005060802100200400100000020000004003000000000400000000000200006008480024000000200a00000300100040020040000020200001082041000031901a0001008225020004402202300100008208000000002040126000008004980420090080000110201401000004000005040481000320100000080000001245000000400004c0120090000100230002800824148200200000445531000000084206100000010001c0100042002000220c98000001650800b201100202000000102e0002c004200000005000000800000a400000200000000000400100000200a00860000000600200080120820a000100208000008026001200001202a488004000800810800130094100100c204050000000080000211000000306008000004404c020000800484201201200000000110000400000002080001000000010ac00040000c0148480600000b208080001000280840000000000610208080088004020010030200004d03000051000100000190200202024012040000006003000100000000081020000020030140008e0200000012000250210008068800001050044884021020000016000046008000808000120000000000320490010000102091211001000010301000000000000006000000001c0081000244020415a020204004080000011080084204008240083c000002c009c0000002008000020004024c00840800000498820002440000040082062002041004200100041c000d186202010403222093000000084585100001040403026001808008018111081880000200010000000028103000002004800245000161044008008000842080001028400a0002081092202000092200c8080010000020820000024002106090000000400105800000002020012000c00001002400000400100000820028000104002220822e001200808000000000000621024100008021122810140004202000002000400000118000214000101200510241020400000102200190010214001800c000009400000044002004310200d10440300041000440001213008081200000040100044004104880000001000040842000209100600040000020008008810111020a0000200992208020002010001000080604108c41002060010040094120204004000c101800050000c00000802040c800484201480421200000010044220004404a04001804440582062100c4002002085020102b804002000a00000501440100089022001002450040000200310202205010010008008010101801804002000000420421040010800b8000800a0000084000140444008802180108020a30008020040005000013040006411201820120020024010008020008800000004081042004540685010004020002080808004000800201040c20000140100000103230010840102002a010000404085010000b1001022400000009000c010000200460ca40c0500042000003842000020000130004080003009d00009110028490040203401004880102a000000820280000208101228220018040120040080008000600400a040204811219000000000004518800000002102c412000002000800000602000020080004850042008200108108009042e0040400800242a00c08000400000004200820480010000003008000019000c20000000104802108700010000001000190100040000004000440080400014010000a100220104000010801001020041801080100c080000000010400020001084002008082000200c00001a0004400800404020000001d0100400000006230000102001041083840c010200200690a001001808084440010c042000280130100001020002010204400000502000b01821000040200200000204008c80040009240020201010050024048108030004002220800041480401108208048c4811700100120040210040400850002095055200000400400b402010e0001024804001000042010000400485000c0102803000c406422002000900403000010080401a01208040000004080801003042e03148580000520009820000124003204180600800000202442000004208084032400000805380510a0052014011008200000290202000200042246a0800d60480811180100000190a102024010010071088204000124909402500100ac08000012000100100008804100000120801802000c0200000090000000a3200004481004001000000009008204004c004020008020601100501804c100000000000000400000889000002140003209002042408242009088204000020040000800081200000c08000000240000200814220020200008010100008000082080020010008020020000000000040a41904400002141006018002000004c0882080010010280010221002888082c80080a082700009900c100008800a20000400020044a104100080308000000000c30410040024080300101100040000000064000200800180c10843801004806014444004400000023000084020100000810480000222000008000424a040802800310020480080402120200011000040880000060900000024004c0040090089010008010001a00402100102000000208c10020403000101204129400a0424004004000080300005100140080000a00010000000080130088004d100110003024a00600220c00800005008002006000010021401400080000000020020000104000842100205401004017401880cc0082100008000014c100003c040000000418080224005004208006608c8080080001000200010c008034010000810460884004810004350000904001004801004003500a02000882044020088000200008041108004a0240020000000000002200860008008000a988180600a248001820002004080000180009806000030001003820084000008c010204088004c0040120080004009c0200002000060100100a00004020100020228241400190004002004010408200441002480b0600010890e0402680210050000002029200801100000800020c000610040104980020100124800068040002400000000008804018000400014110240000102e4640a0000c00900010000480800080040504102001278806020008004a000400004000010b1100001100608420023222401000080000000c000004000610003020019200110244800a20031088d810100000401020116400080100004c0002204188000008690010408e24041400c000040112000a04405000a0000404b30002000448804000000000f30602020080065a0430019440030040022020080000260b0400020000019820c08c06082804000020881400810000400240004220020000201401000480200910120000000c1020002840410000ea00608000260100c41100082004042400411404040440100244040050000000006051002100a04040582000004d4e14000000809812c01004000a00028100014002041001006000040d804200120244a1003002040005029200420820683600800210100204000000000004800200804000004010000001200880004004208410000c85040120000000a00216008080004002018110000004101000a81088000000000244810400002042704808200004200080030000020912108018001310440001021a0408a0a040804000000800500400000800000884026080040600401051000000000204108000020000a30020800004102200490e00200808000000020800080100000640008400485c88100032004c12240800802802040200900000030060000000040000000000090100800404000100902008070831000000000000200500c00402870800040044002000000220c00000180000802000000128001405000005a20881200800000000000000520c0000000a02ca10c10000020082000204110000031001000005100380604000e004002c0c480040001421890608010000812040c00404804280b001084000800000040250801801002000002009100c0028040001810400408000814012008010100621020022000480020003820b00000840000c00082303048040000c0848a0204030008010401102054008000c0022a0000a0100000a20d18000002000880004080400100000001a2001080900440100010082402020088048080800900a202240000003040b0014010011010140800001003a00000210000510060402c1020000802001b008101802401420b41200800040080a040000001005180400290200010240cb000000a0441060010080080205c00010810000004008400c000a22080020000040000200088002082040020000060013908188104018808c01004811801018000002000b00090020000a00040004050004009000a00600100040602280810040064004002013000012101c10440090200920188281002a18000c0248121010008220032403080084400209100000664000000081052000288103c00200290820040340000020080029810000004000491e002000800100020020083000104200030204820000840842900001500000a6000800004206000200210060482440010010000020801a420000100050005404100008100000004078000080004088506003808c0024040004012104100c018024400011001100000210a1030040900001000880c00000400010000180100008c00024003000092000049f041004421001218a023c103000200080c00600920000080880220014040912000c0100e5822081001c02000240a0180008004304a58c20c020612c00901002403000480414000068c00220000085181000080000a0000100108008000102400421005000084004000410000080801008000081300ee2200422044040308402000018404c020000000c61802005404400208120024600000840404000204389c80040410402000000001206a0001000000890080a101000d20700400000262081202000001004001809c2000204012218023022230040008080242340012441120020000004d00088800c400000442401c00080000000a00008020800000a00003084001b020100001d00020000430822020800200012000200821a028001840000440808204100448850008800000006000000889000c0820080004080a06000a018830301000014a4020010400004815102180000120020a108e3009048000008004000014400020a0040000000400890000002802208201090c400002090420010000020000294041320100400a008000c00149000100280020d10210080410041908008018404200e8000010118404090001000022001600128200000011301005101d0000c00c0014002210104c10202003028180000e500140010100210000000022000001408a246002050100800000030800880022188000004804620a40000f0258224004000020005018004200808400040180420244014010240420c000000010021800048284000100030802208203000084047100788a024004040018004804821005280090000024050000041100c0010ac000020004200002000000102044008500000000001002a108020040000000124084880350004412c2200204008104724200e0000205011001220cc00410400040082c40000a400c40001200800a800020200820444200000004000000420092008000806200108010800018a110510440031000002000106001200004400005280008a00000208010006003000000006402210010000080010000402002204817201800001a20880024088300030000000042204048000500240002061080210000080084004010001104841808004102018050010030040107082000a0000030242052000002000001481000800d0020808080404100202000a041000144420410080c000022050000a0024010050a0100008200018800000022802402086080000b000100501000c00842020001010008002208004000204004283000980020040c2208000008400204000200180110400301102001004d418004410040c010000200800b0400021009800801012481000009400001102202000022080098c681100001119010200008801520422010014090004822080100042108080a0044020048018400232001206106a0a001004300c00042200460884002000022181800000800500028080001000108010020001b000110c2400000c0204000800208208a0092a10088026010408000540416048102044a0002418000946000004000590001420002024044022002280c880088000002902009580104188a004148110010050011080081006042004010000411048080c200023040000800180680101008201400020000000011220800604402046820000102008001801000c03002000100402200072000068201208001904801001e000008203001000180220841108880204018040805000800010320001120020020040004200208028002d000204000824000401040142680400000000020014009000204200300204000130200094910184030008080404000080908000210810808021027a050000803004184508001000012a011002104810602c00000000191d240000680360a000c010000300220f208201000800882044024080208209003040400225000200b05810600e200218a04004060091020080004090044020001c00200060048020000004800020011a000002042200a420404006202120488a030002008804002580004102080001000829088000203024000300000000c880800b2107094000004008110202c00c051000c12000103100404000220420040040104009014000280001008810000200010002002050011101000200240000c10040060000a810001820000002041122200a009004020000211000906800200040420000020019000004400200002010040c18200040124204080020000411002da240020000030040402000002080284100800018000000000401202000016441040401003100000820080c8205843081020c10800000802ca11cc100020200000800400c091808840c0000028000c029030880008120000001280022c20800002812480054040a0000882008d0000038011102840006401004020000040101012247000010012a049200004001001a0280200010080410000c000058801461c500c9024080310c027150b050408046c000019012903380483280300a0800000004800b800080000004104019a000400001c0140010060101700400a040004410800000080803185000900020050000000800000540804c400001c000000004c104080804040c0000000480400000111012004010000280000000420800080000088018000040000000c403400900089800000000208400800140020008000408011001000b0128200010008824001000c4010040420038806008020011280004a00801002012001002040000008056668c0602080044018000022003113400802011120000200200000100408004020008c0a4224c1580100408a090000904010204000000020002020012000002400a0008210088002011001886042100120120000024030008041120001a00082000208001480402100100094200000000c0a8010861802200000000100a00800080122090000208200408080100040481000888440100488012650528408020403004400200c00680080040004020800200048000051040040000000210010c00c0a080040c0b0000006011114080442a00a00080206300400008400830000c000440040031000040000418104340048065008080004000201000c0000100080801020452140800424200008500c8080080008004000030102c000008401610182044201000100000000211200c000860000201006028000248220200090000210044210528101001020402280004002100248000010000008900208000400c000000000400000100084000280002208200682000018800500240100100000040402040406400183101200000000b00000168220000400008020002080862460080000002ca00481000020a2000004910220440003a10440000004012208220208008068900008000048880000032002810000200000000400000801400480000100008100440014000040c801a44042004000000400080000080160008144000011c00000121020080000100404001880010041120018004000100c100508000300a108a0082000202030018080000400008000c021804008504480004c00200042080002004100000000400804c82014000400580022018005002b2000a0042042290124700206100010a00c000c400010020100000400520a05000080021080010001218108e0a300000c02000000080148004004002a000000001850480414c02004194200024042010842000000106008208c5021000100018220816022004002092a0104000001040000104400229220d00002420400280200008000810440882000000208120340a200803060c40009002444002001080008800400000083184450004280008000031000840104000380100a00010070041080000102004040800412c2020008040800000d010081001018820000200011000002004010100400000011100000800403440000400380400330008040001002000004220200001c400610500000120000121004014104010003a000001028009006000e08191244428441a2010080400a002411008000002c80100c9400e2ac45082061008200100c0074040102008008c09004000e001680000000402000000010080e000000328324420200010890802012009b100000090640e00100002020140098040821220c208920060890000017e06100200480400020181000208500000004800010001284002100000424000800054001400181800201aa884380080000108040000000089180880000800400000008043401040400140ac2500110001031008060000000804802400082a8400010220020023000000000042c90002002500402a0801c0200010482244000010000030044060000608000000080040061089500000040002121800400042a9018001000200203040004200000009200802800008102280200005100480000812004cc608010000008000000088500041101c1300050215008000c68040010008308286000210400d0080878200100a00880080284a020401100082000480008000584000200180008900601000000c5060000c0880400100008004c44000c018000028060021004a1000500404110000008010000001ca09200009001001020200008001580000840000030403000200000080048840c0084120000a00000a488011400c00495002000200000020818080420040001000000400800201408000081080000002000000000000200210200800100124008002040002100008400211071000000002982000120200000000408c4420648010c090200020000090006100008004a40892042400400544040004008a00a1900100000000280000400026008a002000002000600040006011300800040001000110000641810003840800800388080108801088000828300001000488c050011c0800c8042028200280044801090160080000a000000a1205000101048000010001080064402000104004200d00088a8000101162088020000004189248410000a00440920a400040580042000000010040410002000040080041200300000000b0201000c80002040000020040080001188040002001020c000102002000982210010108c0008010001804200c10020000100022084300014006c08210000004000000910a0880801207004800200000200002242101500000c1a00000000000200040c0081000002400d002008000408f0080000008000401000c1a240002020441000010208469022002087900108000440300068024000a0800601c00002100002288081000004000000010004000000100400000a000000800100800008088001112000006440c024000005800000c800006004001820001960000c300b2019008105000508020020210880008004130104000208000802040800a0ad28000040400124004280040014100000c030030009a00800080284081300414040050000402240002000484001000140402089000408500042c24000000800000221000000008082800020084000009000400e40001000000040100800002044030018020402020008100000b5203063c850004400041a010249000003000000000005080104008180400400001002080040002000008410020440000000049008014018800000000001a2400080000010000803200200880100040082c982cc2000016804000000040408810000082001000000011000108051000001908001222011000a0004094000891000000402841180280008100200241061004002040306015000004821000200080a00004050000000604004140100c00146200008020001011000180004880600520401000000000088000600000010444001824000100440310000001000404180000106e800000400412800000200000002110200000040e3006280002000000010000000202180000016000600c50080850111088010008033000004402401120000010080000000400020802000104100400408820882100188200080000022840800480240008320005640010030080004002001004000000009900088082124000880010892000002008280140000a204200009004098440042002014006000108801800210e20080088082010000808000102501028004100020800040008000004000110008000040100420100002b10212009100040e04c2280000030800800800002040000099004881042008004000040182200808009020440004000000080908001602050108012004008001800600001000880040004020110400060030008008000010311100042a01022100048b400000811108024118051001407000008104080200000209040006004000000420000210104049088092900808330000009005004002408002000000001000082040008201201800880200100000000202000284000000002018a00002000008104d0100800400060a03804000028442040090082424c020028000020002080000400028000014000000000000300880000008800812040003862180040500214018000040020044608000000000c41c1020000400000010020100000001101210001100044202018806400000200004c030200030000820028004480002010404000408ca0046000a08000200000440021040110086104000041901090001400010284004400002010801023000180200800a00040000041008080208102200420000c200400040041040080000010000000401002050004c0030000800040006010002010200400200001040200000000000c00b600018002027091040100086110b0080048602490020524002001a000804203000102012a0000008000040000100040000480020834040100100200008200c1004000304008a20438000402c0004008420020002003490100e00008820000000080102c0200881000080001008640080204030000014081807000c10208c00000000040202040010010120c006030810200822240b00280300040000000018800004220800400010100a9000000000010004481120000004c000801100004502608050000420c41001493818100a0a000a40891000220c000024140000c1120001955482a80080400048601810801000004000c002000000001412000005061012040800000858240000000842888206900110001000911080182006102494040200000400c04080054c080004000080914200050600002000002308820040010082064010a04830008500c030005018035007201104004004248280810030a1010c4001000120004100004000000120000802080004690428002480200021001304080c00b1001092012400280000004406200200420500008811008000804041c02082c804080004c000100012420880000020000000080110080208060a011110000801c0188140800410320002015421200110810002000a01001800000930308004000800500040000200200400c0a000162001158104800008100e03200280000480000000000400809000088801040000000180000020000880048010000190080c000000800402000000188200110000000000000004002004100c00080082000c154421801004803000004408012068001008002400100491100400068000028010002000801800d8400100105c04200023000880080089001000324a0020000102025c02008a009000c80900011080008000054044c001200020488006c0000004022001920150080068000000241626068000080040288010408800151000001804100000808000c904c010026590000010000c000c2000110000002000001002000004040000100b880c8000411000008000001008001400830004060000020800001810010081080002000422004602240060000000020110ca0200a200b090114000434003200500c802110400100808080440440c0000448004c00404800008002080024300800428840080000042100200a0000000c0900040a008102000401440182000800000018004400021004001000000490102080001080040084000004318cc0400200a220800021008000000260088c184a90000022c3802200800448b0000100000104001800001e204a100248000003040000904000000000800240404c00003254409000005e0011000058020c2200610000308004000004c406000008010021002000500200008840900400400022100481050004000808000000100000000040008000000c0004000200460000002404090000092008105080100220020000c400600800010020311004080000000802280400000440001000002206800802000000010801002484342000041042000040920004000100000e82800040000011a020020900b03580004004040800102090840d031980012000020c00f228044060083a001081404401400a0008641000044040006b00200010c80420020042002000000810110500200041020c02600204118000402140010c0a8002003012a0080060020088480100622200800409005300000008220240018000034022088000004340400014080a2990000c0f820013040086820900348110104442008904214000400188090802020100810000307002000400004108021800284100352090850000000a09040900001000a0022005022008209404400801060002000020004c808201180020460021041000208c84400600100c1000000000210820c1048404a0402000008b0008054464086a0204208510020c080401320004200101801200120900010002000904040250808284402042581804000008100208d000010604080400410200240200300220011080803a0210000050041002080900007040220010015d4092208015001450c010000c0080048000000100402a0100100200020011410820801c800100a2000050000800800000080010010010004082a44001002000808250010140488041000408180040840201080d02200301202009040020010000006080008000440b2020000084510084b20904c2008100018400000000200000480240001003000424020082a0002c00c410140a00021000101048004000000800801001083000002034010158240420804045000004c2800889000800108001001840403c0010000020400001029802913480105000000000033288c020080004008108000202a21400004040001080000010011401a0000610000020040104860004102180580a488006412011000000c004200240020c300080402004060901208c080000209220410238000004004000100428808c00a018943082000010500a240008400c0100001106870000104200060a010404a0000048004200a100000008008c404100840452648802258390002000000122210202108088008800301009801940a0529a8004000600008c00000040a41881000084004000200400021a00201150040002010018050008400200008200c4020000020000000880008411000000042a401800004000020080008821c40031000280884000008b4021029000100400010642901800180064000410000000000c060418800001003000000010000310a0c04000018000a000010018401c0014800008080401c02006a800010036000008802200010040400080002050801008006008021010000000300000044020080098025010080101000411001201112041100028004000000080000cc0120041200120300950a100000200060008000094016001040002422026800000000024000a00000002000010806080808900500a0012110200002a0040800148022020000000d0000001040448042005500084004300018100600480044010040200008000a01002400260000a0008014481001088805020000110a000c6080000902000018108011c4825180014228112050000004002220100000220010120001000221144200000000808100040044008030000008121802085000100200508e001201600d040410600200008001a01000440400020000004800822040048120d0001400602090000441000400040401060000048310314080046802c80400400010381580808020080020092000084000000908001400084849204500000010140042000600a209002080208e0010042002010040a80000408000140080003008021000000060002c01441200090880000111000000040002000104000030800010080400242000280028082c2100b84000014080001404000300005000000400400a00000000000010000058080000c80002380004100004000800004440102010004181220000100842460080108100240407003010221110001204804004000c100048821900000900002020021c0a0004002000000820041000800000000020c980400401000000049083108000000a05400400200084900080010080060408080054280002020040440950004001044101000000000800400100004104188030120808128020e19024100405101a100820100400c0250049020080801020000280000000000700014008440060003a0e51c40a20020002d14002012000000e008025110000800801080c502140000000c01059005100c0500408201020a0808200000004080001a000008006c820000000004102000004080625008444048004203084404047800804d100024411011198d0000000c41208000008200004880000040110104000004200008810403800802640800020180009002000201000221d00002101902350000801080a800140000088000010100410000000040a0400400c618002000020000040008000000100800134a00042106480009110004a03824040100080000430034000080020012008020906600021000090040000084010000a00401300040040181044c1820840180301001201611c000902500000c40400000000009000200410000200015023008000002026a00800400044820890a00008c06820810040002000018000000442004008800022008108108420801030008000011113800a000000040081c0084546080081000231000a80220003320910a002093601900060000802100004240412001001020003000024040000210000a100020900040800201000244001000102000a000082002419a00040002801000f0004840e0022c0004030e000000400403000800a0108016088800240400091006209280048004010844000004c02000800040800408044200200189222010a54012204c1002110008040000008040000000401c00050410020000060002220c09004100001701100466180003410841005420002800000000084018820b800321580c020641000828c0044001011004000634401404a10004200400006040005003118811120021208006064100011000160910000504002000601224400a2409002048080001200010001083200810400008006100001000003020000040028025000c200220a080500500820480000240006000008000a406020800209050200110a01000050800010004021002001400a8000040020403086000118000000100101408c00000300010000001041100049006404900000000340200000008904100000840004083000000386800030000818001000018000200400410a200000c0000010400029021c800004000042013241000201102002a0001002080101254a20001000080202a010040210105204180004000421000408a06008024410480422020080083811004290204800001181004084400120110080020220400004010442a000008000601024000801880080510040042002081000c00c800002085480000249008000004004001105002312091004103822003040000481300088000008800ca300400a202306229061008500000004402104c02050a0002400200410004812000100a010011080b0a00004040802280a0888000024000900040120090000000214010000804c0054008020000001802000408000116008841200006018a00542448001042820001900048500202420000042010041018400200804201040000080881484000104000001800209022102084c001308b00c09000872100000024000000181100404000400004010144094000002000001041204041a910200040410200c2001800000000408c9040308008108020010400000801000000380b02024000050020404800610120080501c0085000080204002c0002000220000000000000009c420084802000100982000800402991000001028008004004014005142a0a0000180200400000060080140040830040103100012110002432c000800c008100200220ac100044000640002503001000800800b0040214004014008080c00002400002480400020000a6804885009000d14200a2000000242601601800040049304089301000240800160400004082000d80218012000400028006008207008800000d04e000000201204405000802000112005840080004c2122b208200200401020000020104144008a8100040080a2041230e02008298842640820010e3090a00000210c020400101000700088000112504101400000000412201307000c0800030008801000c00080020000001240000448204830100000002040080200004000010c0010427a00000600400200040400002008000080204c140000000000880682084100c1208000001000000301400200a4048000001008100001001800840082042000000000000c1000100009002011840084020588000122340000a000002400040002040041802080000110003002004804800400a848c020022004082420400040210040220002118008220410441003114102401120000000001012010008010000a0928500800048088000000200040004000840d010000118201140800001040000200010000100024200080021602a802013040804208a0c400100201170850002800082102148140800001a2081040002002a02004000ca00700000800020060901d004800020000000203010001000040c10040102004190000180068000000061011046001008004040000030008088820080500800802001820000100440400890000000000802100100801c00110a004208000c82080c000000080040000112820002100410220800030006000080000000004020820000001018000000840042004040d02214500000030023010000024080000880800000180820008142002200080000058000010101a000200006440500000001080000085a000420060002208500260e00015800084a08100840060000000002800000400020400100000001208400080080004800220009000110040280000002010220040004808044200a0800480840000288a0e10081005102400006080038800000011000000c04020000100412004882022003080b10000000128005800040004020149010080004041000208900403008010000202000000404084000900880c000c00000010000400002180000001010200008020020000904200013000000060004000c020008002010012001000043040000440080e0400008002000204008002c00000008000801102050000802000000001181408050400040230000041000183002000020000402100000800004298000010404000a098000010082408100040200160408100000004acd00045000000806000002410008001000082209000080111010040088440063004000400810400480002008011900400002000200801800700001002700000348c10504041280880080082600112440580000100000000408001000000d00123000008880010010890020400006000000402202000020402042f810104000000002018014088080088040900608e11302000048040940088000000010000402a00004c002840020000980040210020c204400000088082000001291010c010000000019c40004040002904000020004330c40214800000086080202488300c000202000010800400800000410042200400002086420000000600601108040081040012004200a0000108880000002402001000020000081380010000010887e000a4005820804120020000400081401960888000840008500001003302080800400500000410c560548010040200016000011020810d11031000122001000580044701000000000000040603c80080000000180002051210110a00842441812040182500270240400064001008000088200108004910200080048480004902120d088400200000004a02000080020c40000002000098824244008004040014011010480002012008018040a02800402000a048481200082101300020a04c20021c0014408400011802000a000004040800040800030482000c00042010080
private def highMask : ℕ := 0x0

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (943718400+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (943718400+i)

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
    (FourthRep.Reach 5 q ∨ FourthRep.Reach 70 q) ↔ FourthRep.BRep (240*q+86) := by
  have within : 240*q+86 ≤ FourthRep.B := by
    change 240*q+86 ≤ 340250525752
    omega
  constructor
  · rintro (lo|hi)
    · exact (FourthRep.rep_iff within).mpr ⟨81,by decide,5,by decide,q,by omega,by omega,lo⟩
    · exact (FourthRep.rep_iff within).mpr ⟨16,by decide,70,by decide,q,by omega,by omega,hi⟩
  · intro represented
    obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff within).mp represented
    simp only [FourthRep.offsets, mem_insert, mem_singleton] at he
    have choices : (k=5 ∧ t=q) ∨ (k=70 ∧ t=q) := by
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl found
    · exact Or.inr found




set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 457413 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(943718400+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (943718400+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 943718400 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
