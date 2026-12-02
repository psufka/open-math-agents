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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661]
private def lowMask : ℕ := 0x4008c8600400003000002102308004c800410400300c0000100000000024800040900108a50040000000002020003200024400000588100401210148008802021200081800408000000002700140000889410620001188802000002400000000042041041490222811080400611002000800280120004001004a220820260004440008000000401200000000001020108008240a0400008200244000000810011883000000040a0060080160000204400120802c060002400800921000040100008008010000020881012008000408020180145180a0401408100620c022021400800002d0010018003010900004100220020008080102828000040001100a01000021003080004020230129087000008004011270a12240020440041840080000008103200401000802c80104002052100002000220400805408024000020040800040001800002502001020401401000304080000008011c920000042111c80005880000882408010c00208403287052024410844408400910109810010000000500421130090041008400001002200000020000100080300c80004040282081001082950200a003020140500c00204842000000002014010000200222080181402002000200868100b0404280018040404c01029480201130002880000502040000240000108108000a0040401900c00020020082000040081010200000012010040026440214000600800000081000882040182408100440054103100008100008004050400800108800400060180008082100401000000b104080000800201910450004000000018d0000010201800280108008024000804002890805d40408000010400000020002101240080000048740001004030480000200000001022015400041200000200001040000200000044000010001008446050d002002810cc20000000080a8005084001262002008000824001004101a0a00100008005801020108080800008100400080000021000104000220214000080040c01898000060002000040002000400008402200100809040040120100010900c800800000040800001900000000000294800460102006100800a0040002001008202018048044c2100800040008010d08800400006100020000462230008020000102001002800028a0028500014018000000001883080000008a00020218000002000865801684904a001040200020180040000804b001941200204304834094016130409200902000401200c0a020010000040014a420000400500000080048000400002b000000888500400820042441980080130006200200880000201400a0000090403000000024000004292218050182018004200002c842001004000020808c008440800c200110010004040400e0008000000e08000000900880442020000002822124102000804420000c03022000004080440420040004020000090080c000200000000c0400100410400404800800a81804001000000c881001101001000e100120000021060004886080028c00150148104000a40300080080100014010901004010000800c810004108a0580080101000008200808000200c4140030018000000000000800000208000000410040820008214000154808008803000120004460000020000034040000000000000110400108001080080004201000820013c21c40180580004000023090094800020000080204710000000060091000809010100204002004023005c001440002044300008200043068123884042001208203910000080004105048200100048008000000040000248400400000000000002844000030009045595412a003282a0084300129000608122001086004e00309810c00d21804041091406a0234c810880e214001000001020000e085002020320204aa2000001803824809220080040101040000c48984080300004800030a400000000020023001002300011290841000008200510004030000110a009040011008180280000206080080000000000000200002000200244c0408020822004200400000140000400001400425000008a000b200208000040044000000080000800000000880031040486c000008440400300000000100800001020420014044610402000220260441300000000003208008440820000004020000030000000000109092008000000430000000402042084008020000400084006214020022102019020a00080400001000000081c0006000000414800080440000001c012000009b40000004810081a4008800000120010000180021303108011a2000080080002280400800800800300880002000240000010820041160010040201018d002090008402225000084850000e000410d11000808a4013860090000c00002040200842440000010004608001000000c83006100e00700048010201808802000000240c11000600040002422208000483044000800000000914040a00410080a510000250020022000000420125001000800200000608880400000410000852922001018c8042408024044100021001098842000020000000a00042080040400000890005802000800002500800000004000017004000001100c0d0000c00840020000000200c020109008c2a2000800004820a0010000000c0080004000000020018102804004001100084d0200883401800000220401120010008150204408240000001a01000301040220800008200c020422060101000444000002008200b00211081a2090020001801c0222c0202080800000000450000a1024300120001010000000900000201040810000842000814040830201000908004020008002000026022100000004c0202011008a0002100000000280210488240054141085084000600010800c00480200110010001080821a008000220200c02045110100040a08000020000040004010004405880404460800000200010010000810640120002404009110800080284220000100004102088000601080201200802018200400a000088420ca04402400010e18820004112006100000620800000008040000c240202040120000000020320c008000804006002000101400a00000082240884101004000000c11000102244101000200080800100240040300080004000a02018800060a02002020020006200498803841000001100410a06010100008004010604181008800501000000020010640084404201001002800000c00180400001040000081006400088050a000023080406404a0000950488220011100001080400204440a92c00010082010000200c01114010000100a80112100140c000080000101930080002010280200003008040080040041000810000006418000044010006000000904140000080000409000108a0808c0200000420000200000806040040200000000820011000000006a01308001000000000804000000200002000008001818218180048048800830000020103004022000028000920410000000001882000188005000000001000308020080008004003000080800082020a010080906440020a9010240802404812070000021000008000010008100004020209000004400489010060024800103089000120100800002c8020110080080080881040000081000220410040000000a04000100101b40000c40b0410010000038a408401411022081000002440100900410088824200120000000008c0340000100020008c2144000804100400d1005012004000080200448000100002c4aa00002105080040008800240000180060000050924004001008120c01221001861081045001214060451d001400008001000042008101201000040020001020009004003a0040010080002180000010a0001a2000800402210801006100100e200084202000000600020120001091040405a000048060a0208100802000120800190004201000080004400000810a000020400040460044000018054000011010001005c000008004800840000004400440550200000800130188810a010006019000402000804100000000000810004020002023005804800050080044040100000080404020008400040084040200216024001010000040000000400408800440c00002000102020400a200100180810200000089a40052211008800880240000800480000024008800400412010800048004012220c10240001004000088000000015400800000020040804080000008400003800000416200428800000c6409008800200040020090000840000000040810040c0100859010800a0000304402324818004024104215000801201040800000044000188000000d00018040400021810004480306100040002044002502104a00000008424812088002001000002200402020002202109000000220008412188004090000800010001540800002000000010000000c00800001043000208820000024810000048000800000001000c000488000440000e0080008001800004880040a00120208000520000000400021100c11200902400800148062008064880003908014821000082402004800c0008006442008000a0020002a20300021000504810000501080000048050810042000005000040a44400000b00000090103010094002222020001000540000080010200100191060088002092000c122000080014040400000010140408001008008030103012082080081c00008400440020000842000004000000c020030008800000520120042100e00000002400002021110200000408000800000040000000020008230400208104002120100080000230013002020000000000018200048000820024022099050044006008004804080041580a0000000000002000410200a08c080a0080202801240801000908442000001180000081104010010802003088048810010234c44800054031001022044004001200600408001280014218020000004044b04001004008810001020402040b002c4002000024001800000001000104100006009404480100000001181000403020200001040004002008441000800440000010640000200600001100041002040508000000001000848000008020002020a00400000c80002800000080200c480400a0085800004000230921c000540001045800000000290028400422000820000101202864402000000160000000050800210018084401002041920000a0000800400400400106440200000501040000000020124009060000002540008804228000000000010880801100204109040000010460000124080020000000008000400200200010000200020948000040802000000011200009008806001080041808004020000100000100090000100020008120000300000080822001080000810000000088000040002c0100000a0c2002000c4000430088100000204040a0000404000080008104000000000000480000400652000022800200000881580020800208000411004a4000080400482280000080444000290600001101008028100800404451010040004a10100014002420101c000800044000100104104020000000462010048004480002000000050500001001028204a1000000000060108000021040202c090010388441004085102890600010504080044101000002cee2000008004010018000005408009000a00011001000000000000014410000000c08010401000108092048b0003001800108180102040038080000000048000300000048100000000008000000a004860410a0100204314a8301000001000002001020000c100200000880002280000102110028c0000a000009440202510c701080900a00080540002000102000000e0800a10000680020000304000001088200c0430409026020112008208480800400020040000000020280008020009050400883003200080230010000000c0600208500280022806082008022234e0000000604040810006004050000000800a2200008040040010400008420400000000000040000100240042400000409100090010620a0000200000004c8000000140080022000200020d008410c00044020021080018808000e4a0100d00224102201000080800084038000000011902010080200000020008a00000004000040002620800a20070001000204226018a003600004110018800000000000196420114000001042013408200008100900100080400002000800802630400a00a00000000000900400108180000084008004000000600301850400541040004800020601004c00020080000000100200001090041166000044010a00080010000084010120820500804400083004800000018080100500030000241000008800401090004a000001420482000980000ca0000080000024001100008000e004008008800082090034685400002100010100005020400000080002080000040c18828000021900009000020c0001000008000000010800006d040600204102480080000800882021400040004410009000a004400006005020023001080c22000080000040020010000000040009208904001480004800680020200b0240000000001160200a4800040800004420001100001032480300004042418000000700113860400400000402220088000000110608000500220020858114084000904900040200000000400040018008011002000200000800100001008200220020084080904000080200200a8001c08060c0004088140430004010040a1440224224004000121102080a000220002040401814483040020010110020140208020400444002004081000020400c10c100000000020210940000104022000002402001048800c088002000082990420012001050104a0104610600200000882680110400008000021013009400100820a20e022020080251a2c049920000004100008010044a8040290400000a00805020106080002001800800000000082100000050000001802a104491020802001488220080024045000812004005000100400c100000204c00804000180a00a0404040003800000000c004080220080004110000002200000000030210000400910500104000000020020c502010100000011000102000200002108409000102006000160004000032c0080180000210000000000000001000002108020400001000400080200004080000000210889000000200040002012220840000d0000800000020000200000000402000c32010141004082204000000000020008001100204000000800840126064000103004030001221000000000084000000000010001000009000200202000120001200402040080000222504014000002101000148410518000c9800002041210844812048120100080000500098008900020801022000020010000004000011808088016002a088404010060c0005080484030a2080080400304018018c04010001440006000000e0808000800200108404110041804040020000210040040831014c001810722181020200040189202800004500000800c0202200004010260080020000180430c100800062030400300000000201130c1801000010a10000e20002f94021000100300040e20400a4100890280004002090000000000b80000c8008020068800029000485002802100080a0644020000000085300502004490600200100000008220040000804802c011224810001a2000818400040000001000010802200041000002018000000000408080003002021b08040040410010c8002200500808100200018003804085000280008010a100a10000d02461000a000023c22080001502000040060000000020100000204410c01004000000220010000204801800000002082100400000200421882000802000010008110a088c000098404502411080081021008810000000000000024040800000080a1081004950050010028100100802a010001800006229010100010024c80022005020003008004000008225801140200004100210000000205400008040100020000412200600020042001012000000004e00000c082013800000020300a00000801000400000000014189008000002c4006418102000922192820008440002100001000000001108c010001080009800204101200880481160808338406008000000c000424a010000004211000200004102011101c220000018001801400000203884020028400800001000081500000400100810000146004e0022002100020890704220004010040000000000a00510400200010020041000082120082480402000e1004020000800c01002400000cdc280308004000042c1001000000400020180c00004000110000000400000d48100200020130140830000091008802000010000204628201000100201001010000431000842040000000400000480422001012480a00004601000002020002020000444010010000001804480800400220102240000000861400904000b010808008ca000100040008204050102800440080000989004100000002040120004001280d400820040202040000100060c022200000001000280140000000048021100000000022004000c10100100000442820802000c00c014000e00000010040008040404484020438010008a124880084082008242042000e010011400c024010001b010000020820008482800018001008008040800808420040008000100110440000800040108108010004005c01900000004508a088000e805404500100c002004030402400000000000000210140011100002040800800101284180d0584004002000002400840081208420010008000040000a00800102402200218c204001a000000004800201420040000001000000004000120400022884a0001000043001404000400c000000a090004008028000c0042030008040014400183002004000000009128408050102041048002020000800001100880c81400020010000000021000440010000000524820660500800802008003008000420000a840800800000080002842000000402440000004410002008448610140c000400041000181000180004010020101004080840100184d80440c0110810208400202a0382040004000800a94022810100180600080200300049050000020400304408114804c00000040001088010010885056a000000a080004200012108400006a000011000600a00810802c8880214400006000a000008c0050040000410082010020001004000800280a0104d00004810810014050200088884420006010000280800043008005688100300490048050020181000100008044608860000080480200200012000000101000020014200000002000000230024000008002100000200002400b000000080000200002605010021800000100040801400000200002c020c40440040010001100020006018004402004804264200405c11001000408a04300002080804c80004400080505200000800330304000008004810a000184244080e014018000b0101020002045000000098004410000010040802000220400001044002001008400200800b90400040000208021a20020000000004000400104400000023100028040002000688000080400a0108002000202001422405010041190000240000004412068000108880668000808c244880020101100100208010000000248010064a4608000080550000800000000088200008040506d61100000000004815400002806002200000200040001082038044990c00064000480081904ac04008002048000000120011000000083000000100000088e80802c04082011080046810818201004482001100080000000008000464108400000a0850010803041103200004040000e40200400040081240000000000040009000b02a1010840014204003409840000002201880000042090108000628211000a86c41000040000001a0031886000520100140000900001012140108081004450e8080102008c000002010021008000004002000000004800000808016002200008000040002008802000801004300000c10000600080004002021000600400208a20000002021000080020811508021004600228220020042008a200182360012888000000010011001000da000680a08000010821801022343e003800400000004100630080000000004208206010000c00001500006000000000100210000c10000848042a0010500100201004108220400202081080080000900008058000002040004010012400b00000020208021000000000008c05c00020000000c4041021480088000000000010000000050012800004000000010c420030208800000003000da020890a0001200998000001100c40025023200004800c000000000000000802000088200500000200004025018000800a18a0210000020200012041020022800180000000200002000100040000020002000100008080490830010000002404000001000622000c404000002020000202200228100001440047005600e028800000008410420004008000440380410808084011000842024000000d04400130001a4000c0000402004040004000c28470c2a400401480001008008a108280120930000021201001280a038402002000000000408000480042031000430242040022001140004284304120c0014011100000020000a110802420000601140092444000008201000220001000004200102408d1000010001418200000a281000c44100000142490300080020c800400220018822081000000088c00a420101409006401002000400400300000043048210000000424900600000810040020088000000002000411002000000810404100002000020215a14008004000000003000040001800800000084006008442000021c4280a000600210078421020000001804004000320400402810090082090800822810200048010100080000008020050008001005000a001000000002001400600020038c0018001109040e06002020000040001214000180032000000801000e80000000000c80060103800203280c00800080420600100800200a0000080045400220400034200540088400402300010c11002440100300140418404104008000020000080002888a02030430100020828002100800111400c8242200c1800020880600900200812450800280140118004000cac4012008101204e0300082008080121000000044111602210680000486800120005080080004424240ac00402e404801010a00c028002860000300220410200010104802508028000010800a0c282000c400884400103080100040620274080040040000800004104d000004801804e0900180009800800880800002400000600280408100420080048000001804700100508a008803200900301092088210018000000020001400000438808840c0e20020200a0220d2802408600402a004008000206610010880280408004000601c110040800540022c050024094020c08115000810042081014004401060008022000004a00880002012800010009828008010880403022800084400c2000008201002000320144104110081000d2056006000018000a124840000000060040202202280500228060000210000c000050405c80800000200089a2004188000010880024500040810800082a9080003804021260082000000004800088020000018845012010006a0020204a0004002280030448000069861041084000380008004000c82800060080050201502002000000050135000040400010c000005200000100008208012004004020400122124044000000004008020a0c00220040210630080040040020101008000020008000844000000180001400820801020080000e00280080040024800c8222000201005204000040900008004052501308805c01004404504410200400808802004000000000080003480010001000008101a02c284c14014004020000a04800010000c08942000062181180112204008a0010002201408000010020a000424001101020004012800200800000822803080000000420004020800800200084118000000018840040000089006008240108200c0000808010081a210100a0810000082000100000000000000040000680500990010c21000800001004033000020a10040000080000000080e00100810018848041000080001004004050a040000200102042400000000020009400182040800480820040248021004808000080040010410002000008001004000108c100001000002000119000845004101108400211000061431905a82021921080ca200102008000040010445000920c021100148c000910002009820040000c0802000000001305830400000000080084204800010214a2288904004105010001000030000802480464c412008a084901824011200802401803080004004071800080000089000000800001240940000080000120800008012009028c001000040020800200200008b00244000000096005008000021810a1040012408200208101404100400000000000000c22000010c0000a00490001101042000008408200410010c20400d0200000426290080003800d08249900e015000421a100400001102c01000000300028000a008200410004000000001000102c02000e000400c40050140080000000009098000c300400000000000101800000202009484801220100280100000420084020000050080024084000201040000024012400808000680004c000010000000a0080024412008800080002048002000040000000020050021002000100000d00010000020000010000020031010800800000000000000419265000082000100000020202000808c128401000009900160282230000000000050010800024811100000a1084022004208400100200000000470000180000000012400882008402440012a100000000a2c4c2001280080082004a20010101200080ca2000000205010008000020046081104002002102004a014e00600880048421000870000084010011060c00001008000100010130008042000104610102a0030001000000008010200000400188040040100004322010050020044802000000002100880060000020041004900100040041c080000040000044000108104008624a000b0000001200c058840003100011240800102800000000b04010110c41211800408004100400000000008008000810000008105010001800010904d8014400004010300001200000460000a00060994100c0a0200080020405020504001031011000081200000008010ccc802014001001c008104060000014002020020c00000000010008041024001080824506000000280200030180061800408010006820a40004828040201204111010000020c0054400224020004811420000208400000201400104000400000010200008008100a00000020040180208104000002020002008012a08000800020380180128201110010a4041a00004004408224002000800404004aa400000140100401006000200a2094c41280419ea10112000000108a21401021110b040813402000c1020020800064230004000020887001a001020100807201010000200098000046204006044001010400e000490022080c001000c000280a0280482000200021201000222100001a000000304401002401001c001a06008000920000f4291410c0081000010024800246000008100040000040000080300042208808278031005c0521208200052000007000000004002800040000810040a000a000400402841000000220000400040040022042204020000230110001010080104404204000004081000802000000340000002388080904082442a8288201801020000400013102000a1180300000058400024040106040402100100009020020804040524200421081000c1000000024008000002004c0404608000080860840060000104889000a00010210020144042080010411001001105404400000000080401000024004000a800020000c00010014003009410002800200620001020028000a00a26222320300c80020001000080840815000608200540021080240050004800640000000880008002001008000012000048148008800400000008c2041100000000020100c00004000001000910a42400100040040005093100908804201210082500a0503106860040801004a04800202040118000000404101004204a081100010004410a605801c21322080a04088222000004080000082008210a021882080002440800908000000044080181004028030821822001080000400c0025c020000050000808281010083010210040a1388005000200084600000000032840000430a0000400000000800081000008010008004804504010400a8048000000060201890022012004400280400260a1002c062000002000800000000000810000010000001008000840404200c090080840200400012800000040d80810008030200041400801000024102000200010020021040002082300006080c008004002801000808000008249020000003014a00090002412200800040088000000009000202004000200001200200040020000000004400000081080401000502100002202160001c000020240012840100020400000a01000101080014010000002200010100017104980080188404110024800090002000204030004200000010100204101120482020004000012000402c02101068800240200009084044220040881600000400102008024025c0048000c000209100000c02008a0000000020418019404000000108282000204802010c0162100140414420000008082000020800000900200090100084400010098010000a5200004440468048820a00211000009281c002082200800440c010288800001083416000c002020530000000030442880040010188008008401020081000180002000100002280000200004888000220000812000000908a01274000411000003100042286800400000100800000805820b08040112010004401084000010008002020008801081400000100004a0008000080006200a0000440000800109001088000000980084000111000008810100410000400c0000c0901000180201040000000880000000014004009000050064220000000000110060100000d400400084042900001004800103100100d510030000900004008100011000801000491000082041000a288000404c0020066000000019000c00042080180b020120091c80000190010801001020500000001020094000000a000800040010180000008102410230002001a01040000080a802081500500008400462100020011000108c00000800100241000080106002000000021001008000006100000000201022004080084c1200000020112000008104008400026020000082002100000410220000421082605118200082000010001090008000000022800020411200820020400200220c8004200804604000882000808088142610020090104400800005041b9010130102800000009000804010c89820000a00141204000048009200804806080000380c0000100018042402400020040140001022089100042024110021004100008280002040101820248044003084040000000000b0042204020004801c00042040440401901400001080204501008004210c00208a084400402910201080280401180010080190010000024c0034000200480000100209000080420000108001220101084060440008002804002001000800080000080000000000000004020003206800a086001660c005080a0200698048220021019220004848618a0801004402002002822402100c64c02000000880810000000480029000400600b004000000900048800820004141004008080004000c010422a10005400041705300100601600000900040000104a8008450040018008002240008600a0000000801020020808480200085020120a8022041014010208000a00200044000b00080100008060131002004404102240088c800500011200210040188412040000142080000400221a081040042200020001108408001000080081002090102040e0144102808004430002000040001000005c0008002801004400000281100480040000e84089000120308040011002040040002440a204088206300730010a0100200100800000000000280808a000000090100025800400408c04c0400018409046082041008218204410080c1002011103004800220a200400108401249280004680010101400a022080020000000400301000202080040082008082220000000c2880e00903040600211020004040082000080422000800800180000200040214042800108000a0000540000010020800002000206018060a1020008002101400050010440a8000048014c00082003400500208001420000a400000a40000005000018802000040840503080140920000000258c00440102001904002000000028800020200004040000416000108801021441100060e20a300000010000020404080000020042120000200301a280410000028010640200200000045000005002000280042010004020440022411008041000c898200004080010108120000000980ee0000a2044001104604408300c0442000000008000d000010808605a6200100002000c000200408000998000802920190030000001420004000000027220001000000281064106290020200121430000a040e400600048080090000a841008111002a0620c402c008004100204001040200040090088040a005408000000104142208004010302000c04c00808106100480700420010040103244000000004208821c011c2010000000200002201011000042000802300100108100001000400010005004002002080008080081020020104040014044400400100200000200220118000801004a19000010000010240022049022084014108a20003000001c001001001008800000004400001000c00008000208080400c02000904080000080140409048002011413000020408000088040001020800000000018400004804000080304001000021004080028021008000200002708000880042010000080000002241b020020414000000000040010000204400030000020400000000204206180411200102228010042008400046400002a010002495203000400290000c002100000000080500200020000000410130200022420100881000848000280424800082000044102428040000800830000200004200020410a090000000229400902000001001200820009001000860002026244d000010002404268800000002488108040000c8002002010004801400400190000204204000200000a00801004080404120140014048170000004000202100020050060090200000200000108900400802000104402000300000400200020020040000103280000c82020018820088402020800c100008000000800001381800008880020040040029000100a88214400810200320000100000002000004030001821004080600900588020001104011000083400008200c92200000400002088010080000880026000042c40200a00a0020004008000092a026110208108600001804400080000010000c40c20800000000c00500001c002408020880140442040000108064008009801006809300000800000260401054a110400810080a8251d20008000a48000480094008038011804100002000200480041280900000000020000844c52802001040440000400080004000020400108000080000000404201090001040000800010046500812001000800002000162100034012032903e000045002006c00624048000480000100440000044211080a00010026000a0c11500001094c121004800001000002200a20b0000804100000680020303201200482001030b80021001004900000c04108000000900200000402088001000098000800000020b008040000101b80000001021011040089101800000200000000400800840084081000d0220200900102250000008c210480c2202022004000420004040020100800008204209000001004180000e000004180000000920111000920800600000041000080811000000440801001004030c300000018100040821008020008000000504e00200200080000004024008a00000e00490000800004200800000000044a0000080800020006000800000022008000000000008880048200000244000064082000000021102208200040130080000062120310000800414c014040000000520000000009000000480011421000000008000400202140005000100108000200002101000041000814100049164000046200020212248800220a030280002041000410004088100200048000400102208000408a00004400640002000111000004000005000400000800000006020028000000800040000009008000a000000420200088c080412c00082000100000002000000000002849a040003208904900002408028000111801024008100013a14008002000040000204300611000410000001002000002008600800c2810800440044042080108000080606000802202a000000800800e8040030100480001010040180c4002182000000000051010001060c3181c00000000000003801004000011204c000010018200c009000010420020000010002004018024012043000020000140000602000800022000000002808000010110404020001a4001208440100004004004a80400040c0000003004000c0040180000004040020011000500000c0000c0803000200810c2441004091008000400000002180000b4000c108000100008d0d0011002000000400400000800400000000000000084104018601003804003004404209020288100081100800810000000002024c482104a008200002400420000408405221012010000000013068000000042804404080000280000221082001000000200800000808040020822001024000001081004480308209060004012411004004002080800c82007041040080042080000001048002010000000000300800d08248000000147050012000010c0000008000000204200003500080002008090810600020080016001000c08000800001000000082082104000200040e000800108000413080001004002000400420000000092802800021020001800c01080488040242ac0001160024100000048800000010430000000000040000102210483040081041680008180000022004000800100088400401010480000001000000a00010010404400800080002000b00080200000821002040000048000600800400000082283800050200060000805010048081c008010002142012a200002280201c008a08000000000001020000012a000040008002400440c004000080800020001808022a0009000280004110001004420000000c0004000000040004020000d000002000002000000720000208100c0809042200080040100124120008082020840020a8308000050000000000108002845430828002200041000030009044004004802000004040800a80810200000000004000004000c09204804880802081106018040000141c101020006005090808108009a288108c011802012000000018480042100081008402000284000041002c00000108009c200000208000040480206008008412400c8002001004400104421001802098001000002000004c00001010004018000001008041e6000180c800800400108520241010108080002a00500020202cc10800200000c408c0006104088402040001208120800221484220022020002140008284080040080c20003086000090450084408818241000800802480000000804600330010000002040500008002009808080022ec91140800a40010020020088870089080400200400010000060808010000000008004800400004082044b40000000020820000400120004001c22050013012806000004002048800110000041000000001544002000a2a48006406008240000290200840004040201020210000440000000084400204080000c40410040100002800402000c110040600710800c0000200040048c0428190010010404012000002001200700004800240844000026020022008822400000800201000020000200081004001100000006001020000c80881080046050020100010000002c210000560400800a000905000440200000140200004801080800008108000002000002000894442b00000040040082000060101a0040002480204000001609c0640000004000000270008401006442809200100404100429080008000805300000000c00000803640900400004000032010009015000401040400260902000081008000a00800201005000801202200a10100000200012018008000002400000000000000a124010140100400000100402000001420000000800000400004c004012644020c10080041002008245018000200040003080000000030000800a40000c812440001048108284210420100420910400004000100008880c0500008004000020002800800089108208800200100a0080006018400310c20800002200889200004000000042800000b002800000008008a000004000a00000600408048800000000000008101012c802000840004000404080040240400120040001000200010200000000020009182080100208020c39021000326040000100f14203100c1000848010a048000682a000211000421c90001a000020000000201800001820008002021006000048820128201000400200020000008000801052200400a121001004206004120408020200000400000200304090a040100128c0a008820000001000200208300000048c8802690a0480220c040060009404908000002401000001040400010500419000802100005004124404301310a000410048064080040041000010228026400000800400120810080021000400010040222480004a0401800882000010128010401022081000080124012000030084820000002848802400001c0082208400900000021200480920000004a0c300018034211002408400502440a002000000081002002090220080408220820018801001082100e00008000070003000440004009433008910001820003001800144904204400400009000c1100020042816414000204800000200000c800410100010000824120000004140010811080c066020020002000a240002a04008100d0000000004002000800004213004920080000a445000408041810004010000800004a160281010008010c00602008008b800002021000b18000208008001020023010088014201804558a8004000288804402800810000480b00222401000000022c080080080006608211d092042010000040001100080004000624128100184000002000c02008100100880020020001108002214600000882008042020803668190118801040000001000202200208120e80008900000000245003410020008002000040124000008018050200001107041180000000030200200008982010c11038018080001052001102040410000100620043001092080082000000c6020209002900204001582080040080004124050808100a20020000001500100000401280801c080068160000a40000010c09010020000540000000400022384000400022000480000800401710000684400100090188008000092240001000080000200400010000040000020410011004016101120050042211038010100000040c8006600000002000a00080880208802400200044b8040014000010400003091904012000914004480018080040002810a4000812401000a1000440210280120380008444000000a00802030c800000004604404000100240000200010102014002809000000008000000802080030400434000226880000201210080080420a009100860004000108060402469021022891008000001480260030004010008211600100008a04000010810040081400002004000000000c02080880200c4808890004240201b00720020840c4300000811804040d80794180044100010010004002082004222000200704882000a010406080280b000c8188400206010001011c40500000000d0010040000004602018900000c6801204009000200103a0208028000210c03002200801b000000001001100000800800800c000042021060000010004814020182421000800c0840011980800014009800000501000000004000004031000010414800000100080004000400801200845100000040000000800660040240002000040000124000000003600200000160000934042020800190000000001000080804000040100a04018c0000004003008200608031c1a0000810820028040000b0e1200010108108002848000081012001000020208000408809000900001a000200008c01200020440000104018000000030000420c00801008484000a4001002400000000620282000240020098a4000000040441000a42010000000000d10080010041883009300040890180000209026024000040000400401a00048600100088000400010008000102800002100000c01200880000040a40108000000c10000500020040410080000025826000080200000110004020400000085000040200031820b05000020000881000500048800022804801a008001800010209140201830020d0025010e88100400002cc108408000420040840104000008c0005000100002000020000000621000008140008004000004c118000000000180100806001015300040a00004485080000108008200804c0120100488001c000028000242a0008800000020002000002014110201048000018901401e04008100080000800001000440300180109090200a1100004004002212000020001040020e0800082000000002248108000828040001c0000080022041020800044001020000801030620000200108200082104110000002089000c0340001820050004006000208000883400000a000401894004040000002000004204002004000400010c0009008002108008404060400000840a0600c0801100000111018111000902000004108010a02300804440042000012404284140000c411030000200003882000040000280121040000004000992b020004008120011b00002028100100040000024000001201006808011120020202800004820044100008086180008008004e2200022004514000500006002100001190c4000113004009000800020040090128000070008064c11000041000483600000920c2080008041000400310400a0200004008100021800008422000100000020000220011080090004042001004040800340108008204020030c400414005110048088082201084000000008018040444040314080824a0201900204940480000680000851500202184408260a200400068040000006000000200000600a080008020800005041000000200010c0004802001201000b0c20000080008580400000000c0000002200f020030040010184000000500200810018020000000270600003008400800b4992400010010011001820500a00192082400000020241002010180084042000828110406040020088000300000000040122440002000600201000008819000120088000480400900440480030501208008008022410002008802100100416000010040001268000000203008011000400840080020000b0420400008000000060804000821022006500424022e04101c01c800a0000000014010320088000800000000400010620301801020060002001020404400000020910040000090c00030840080101c0080000020080002421082098002200500000120440001116000010008100008202040803300600c8012500800886002210000c008292920000002801000280800e2083014800000040400110008210821406000010530a00a00400700070184040284028000010061201b082000c0218488000001004448102211644400110800001310048000400400010912009000400083000b204084000980000288781010000108040104000430801100800600084310410040006035041001004002108000c00000042000000000100014008000a3006888000000088048008044483280000510008060140088020004c08c000a082040020148202022000800202091040000000000104010c00001006080004800400042800044220020000000000b000414028804400802083840808202280000044060a080401222000830008004028020401024500640a800084004001100000c00a222010000a40821008804200088000000010060a01022120050042040180628000821010400200080100091224012008042844020808001000c0200088000408c00001000184001408408200a100500450800040040a1048c20000248200000000000010200100400022424007800210680080240004480190018010006040400801005040280220000518100040930083000404000680200880200a6802000000012a0000410090104818000810042800042200248014041410220101000114028400802000c40004000008089200004040880001800001000440000580400911044800008000502210240020000210600041400008002000041040080100104604800000022040080402204001200c20031a00050438000800868820800002800000192000400204040200850088301208020000800420021800004081314100020020110000000002484004000004400020808108000100d1000004020040a382000280000c402000304360889402081910088004020004890040080020000000002010000008000304001000e00000401000013000005304898a8a000210000101000042380006010410800400000e0101218110000020022010084008200024000000041020100008010c3405000008260228200000040020008040a02000c0030008002004201101125020200810100422104000450003000001008820c80280000805840000002000000000004005a0008000000000200220210814093042a00200cc000180080009c08001610000a2020100410100e000000800c008a01030802080000401080800000008010000004400020c000082000014211004410043400120180064800a400020680002811020002018008280004200400100028020020100044008800008400040202108082200000201001080108406100000200421050000000401082000000140410000042404020204010600020000000040040008200810400000030821040011080990000000001012084120090010b0a4002000200880010010084022080204000010408020882200100008c88420022001020152000200000a0000000880008200008010100020600080441240002000248428000009100000200001014090020090005002000102280800000422cc090040250000101040900010300840920110020914084000000020000c0050000884000804040609800002c40d001040102280400080000218200080884007010c210050048a0880004000082000008018000812080008000018640002080101800030000004012088400808200400100080030010020000020b0208010000201020050004222000000809144040802008800040100000000880832000400000002100400400090108000000448003a200420482804000c406220010801103c0000240080040840004180104804410110040080001401020002802220100008892020001000a8410840001034000400800050c010020e0000004084400011001004d41000006494800b088018480220a0980011520c800004b0000550028001004102024040000602002020130008428000002124005022082008004205000c04000065004000140110830210100a01044102200018a082104080000040202030308026302000480002801020410108000065000000100020807044002000100c284b00480800c20e0008000410008020800000000830a041040022400030020010013006000000400a00200801254910002200000810036012440000003044081280100010800111084c00000012802002882082000402441010008000448812001c404000022011200002050088400200000141011804028028408a008044400010064040001000402000a08042820000444004008000804012520000c8001301008010500601051000000100041010040020010002400850000240030000042080124008008808211001200020042105000400000000408021004001802002000144000c400084608101848080200120010000028010000008000111081a2e0600001024840041080032080140000011050020084010802c00440100214880a00410408800006000000360000401049100068010110008000800080000000e00020060810080a01110004008700040201000004010000082008080400010110880041020a8c14000032090a60801802000240818000002000808044110090002024c0230020024000010003000100000120000a00050500010084002001000028410200001040126014010010006000000480000012018040188800000008000000000060080000c00a00000144000004511080a00010000000804000200000400d100a088000000a000420008060c804020c10000025000010288114200800080044000102009401004400600000000540380008400004080080400088017204000002a200480102000200401000088a042280000050000090c22080000c0028018220280020010000001104400a00500020010001880a000820004510088000004061c00000111002091040000000880006004000001010880000000000000208080140004040200001004800442000000100840000014000102000200100000409020380120006100c0000007100d002021001001100e00402015020080102192100000c2040332040040076006098204000001140000248308000000000880004000008d200009021000022a818130000401022000004840400010914000001000200002214004000c6080100000000104000105840820a00a00110014800262020001221001402480c0480000801010490800410080021820050220000005120002000000106080090400c0804802000106463a001514200904000c190401a04022000001100000849028401800012000400012408004040000028220030008050200000c61000309000108200400a0009040008110500010000200031080000200100c0a0000101000000b0020800000000460400612004d08080911020a01000010018180088004030000200021800940111000400028088400022400016208002018800040020000160110404004000840005400022002000284000000028001004086000004822401800002082000140103201024002800054000284003480902540010c18000000c80013004e000004100000a0040004204810604003010040040000600000308000050040000104006114102010600620005080801000021400000800800801000c82100004410402221120001004210211400010830000282ac1042200401020808451001205c14200400300c80400010259048080242220000862002100480a44000220018004000031000000040184100000100400000044000600102004000080203000100100e000004010030400000b1100000001400300c004052001424002208114006000114b00030800004005c060000880200240040200000030001000412001018c0004204200080200428c000010228052020001001082021101700010220000140020041014010008001200004080c024100000a088042000a00300240802000001040000000000140200488000082000000006500500000400022001000008000200280028100080002402080400004a20010880080000149140400041000062012000204080180800008000020000102300204002264430400000000080000000804212520900000004001000441900880300020040088000112010c200180020010040810000408000300800040240060a02003801844d0442044020a1c028001010840020234a01000000030040010418020844c0000200000010042234140104001214001a8104900080009400600510022000020b880100410242b0804000000200001c0004120101000108a401200008b24e90001004100c000000089084988000002040880498000002c120800004000408010002240080000409304808000011002800008404240008000400810001101201082000028214a000680400008100002840103082010608c0014001104100c0000004c88006000041041001000043004000000040000020020000000010104c082810b0000001000180002400a4022400102408006824000049102087000204202080000501000000000c82200002421100489802241900000100000082290000040000500004014201222000880440210000004a0003000104094100000090411060800001002018400288104005002aa0042a00062498100000040000201804000300240828008a320000a40080004200804008440410001010880040800410009060800026011000002000185480400410a20461006020810a800050800041004040400000182800180700020200022001402000181000200420400804628004080000c0000100000001120800008440031000200008001000288800000120000400a040000000088022013010002000040100884048a00000000440042003008004024040034000021000002b0800010a0010804000530000842000000000100a0080100008100000410241c000400510801000028003202400000088282006012008000000210000e004001100000c002002088800004050284028010024040010080004121504000c00628040020001000100c2011080080140018040e8102202100a41200280000110060110040008802404200040403040010180080300823c300054400000415000800004008b14010600400000000040047000004100710008102801500002000000480805002000c0b480485180200200210916014014000282001002850403110004900044827020800801001000a004102098800205004305190c008c08000105802030088120004204012001440400020002124010040000800c82000002004430a00013000000840280100004004000800000a002165034202800100001100108402010002188121000930600800c00001002400080002422858001045012001008020001000804a300000000220008004b90008103000102100081c400000001240880000308d248106410000011802000160031008000010080101020000a0008010010110288842800000000800000c0000010200c00a000000050440421001040140004140020428c001000008060044002010010880000080d080204020404140300080308102844c604000030021801801104008a00e22020200020202000188410810252006400020044000002a1000c32040901010400000940a20040001024100a18803120a00500c2200828088550180413004000200200c000200100480000402100080074414104488230000080c8304000006028900000084084000400000422450000082002008504010000802b010810e58000808240010018208a28000804002002100040200000081000100200084008010448c2800004448610000000040040010101b0400008824000001080002920400b000006000481208002c40120220420601100280844008102480810001204600000020024802044000200010044202810000100104480208600000052001104200000402021000050041300080004080200211040006202888000120440d00040042000002080000000441c0002040018a0000080880c08300120001800105000200020a0000020001800009095400000001641a000006a8100140000206000060000002004010100688c10004028081022008204008004504000000000402000092000020803012004086000a00288000210204002443002000001408f040000000850080c160061380002100110100480440100000100000014480a808240000000000002c000406002440041001180600c00800010080002161200381001600180810009000020100084210c13011000c8300022044020ca08110200090000004000800a080510108442082001aa00401802082200088004404208082200842010102001000194000c10402420060010201c30808000400262081100380a00900402010000404105004000100000000804102000004880008004050c01881240004481100084008a002100018001105920000881000408440008a004010000140001200400c8000822021000600101010180000018074004002404318110860c0540046200420018010400080020000040300e005021182000402001a112c820000211200184000008140010880200000000c0000600000000020000000080024800402001c0291808e100014088240110000801006802480000400220050007291620002050000020410001100400004201024008020001002010000c082c3910000232070900000045404100000024000602010084208000224400400021001810804064020112100008030008249908004080001a14080200980100840006080400002020080000002000004622c00000242000008006010408241400401811800002442011008000868010080010000400000200480200040040890000001402100408800004000000620001210020024002216000024001008010803cc00000000161402080180014000411a0000400500500000000040002a58000a060027400004002000420a20840800002010140040020010111600100300010908000401000041006300004008334a100118c00021000000040e00010000000440000192040843000060000104040820180000410005000200812424801040c00900222800000100002882008400440018602000004409000014004028004000802800c8200000040004022001044342004000400000e80040081048280020000200e412000400048830000200040180228020400480041004084000600000800900802402188048000000020008006444000009204a002082000801800c400080004c000b0890401080004020400004cc0041020980080080000000000000020000010100000040001892084120400000000830000008820020092680828200000000182000000000215001000010d080880800000020112008000098004452020030401028400000000000041004012080000201000900c02000000a0009200000800000024082840100240802110000080800820800040908000001c8008000200001a0000200010b0280042012008200000c003180000440080000080000000000200420004000008408400000000011830000040001006120802400400c600420880069000420120282401a304d0005180001490200100404010040402c80006005000051080400040c00200000100010090400100004044000202100311c400210408401040a200890010100101002200000200032010c0400420100026010820000000a012200020010000001002080000008000295118000020000240042000a000000040010c000040084120600800840250000004800026831002000002100203000000120054c0108100000000000000240002358104000220208000400c2000000888a4006022488000100290008000201000ab00000000000163030000400400102008080000030400030008401041000000060840244003d0000041c08010c00000100000080510110010004000004005002000300180004f40020002000003000010000000400c219080000400200100020580260b212000122050c20001408000085400110410880000401109508100018000034200021000400804100212c00020010008840019002000020e10810002841401400010481240002802019002400300b000002100088800840081100000080000604004214020443000080060c00b1010060813002400001404000a500903001002008180088200010a010010440020000820001000021000c0000002005004108020010840080000000000008018023000c0000000000000210404405040040005502000000041000200100008004004008500000000840800008401000051000020021000888100400300a01042012000001000200202002404802801400398000102340500450010010000058400c00000d0191000242014000e0024082900808002010820007080000000202600202002011100120000017400400c010200800824444400900000104020010000040020002008006200011001040520000990660001024108410900c820080c85464100000090080200300888000200110118480c20000c2104000840a0840000800040580041800020010000086022080201020e804120403010c8000c0220800820000a0000c00000008009000810020400002800001102010008000200780d0000010028020c008060400400240040211200010c8810223000018202d0110a08003240000804402608101501046688100200840403100000100080800401001894000080000148048014020000000004022200400000080030040000014040040080d000000001003880006600320000000000010448000012a00080c2010600010440484005000010410422200422100040800108000000200000040800100109180054601014081100000020002080420601000080000040014010002000000288802000402001940088401000500061061810000004004801008240c000000c80184000440000001c040112000000000e00000010004301002111880840c090000180460a200000000801050110800c00000010508001100200408100040480004020080084440400800041011000000340810128080060240012800018002100100408400080040100000000004100280c0200008490000260800081008000446000008820000c2018c024208004040941161001012806000000908809840000000000084004100008000c00030040020080016080008018c0041004198432020024841001000000c0050804000001004014040080c002200843402008000902304300000800220801001004012000010000281001040500000004002000000850e02001000010022090229012440b0302080008404040018200008248310040104200000040082080004c184005210188000048400880009208000010000223004062008010040000021100290005200000304000000240820200800002000028800000401812880440000004508014100030100000024a011044000600440000c020800211a1208028100040000800801210400002202000000400040404412000082040900200000400074800000050018400004840022001402008401032400808001002000081001000610c0040000095000000c34010200002800402019010040005040480008100420364480c00000100040088102000000200d00401008000102000281100000c01600c00004802001008408210400225008004008104000240c088c000000018220000100003000000000000100064000080000142000004009092000421810000e000001020000230500110001042403000002200c000002104600100002008080120002014800802018010008000202080050000000048020020000800004000028082e092000c204004100401002402131082110008000000521001000011a4c0406009008008022610845404c400820a013846002380122200010428a840002004001c00c881800041041000010000012102010804800000100008000508000200010010000022a420000001002c400010400001028c011200400004200021000040028b01231000022044004209a82000c418440020800001001100000004a0001912001010800050600e0104001001182301c00408c040640a00000040000001100000820408900605808000410420a010600000e04040940001080000804001808002900800246c80080000268a2002025000e423c402400004105002210000450002040802802000002400013200000400301000542e61200010000001000000020820800040100090000000008580220225015010400400c881000000081140000a0000010000000084481a008000500002300800c002444006000000c0022010302050201400004000610111080151200012000422400a000005005c0080020040817000013800082040100001810680400040000060200600002861000801004a800001010200100300008480880080000120004000005022000020000000000088000024000600851001000200010014030008a210480000040a000c200001040820c040c028609000080240038b009000084107901000044100100040008100018000900001000008004200100a0a40cc0020109c00908220011820108024002000422000400250821040242080000840008832200081004402608004040812600008000000008000000000000001154000180080018080024400a03000104000000814a8041004000080000200000020000004940000000042400418000022022440200c000000008040000880000030020404008018000004cc0100000080000004000001000800040004002010401101000000012660000008108009120000000001a20100100210120400811002404080008002000004490c001000000a03444200001200211010009004400000008100c00220000080000a00006000100000010020802400120100008099042c00000009080480200100200000008040000406408000480002001000000000042000014010001435002000802800092004840410200080080148080130420224000800f800044400a01120404000000114c008a2000000000808000420000180800008080050b0200001101082344900010802044000000101004300200900000400010000000200000000804000901200000000808201008080000101000008000140008000000000840000008004000000001000110000104080c8000a800000000000002002100010140b00c0000000000800000400028204800000000500000018004081084000000040000040800010120041000031000a0004400222090040010022001090020000010431004020240990024004200444019800400101400042000000000028080000001005840040804080000c00020000002004002028000081001810600402240130408e2080004209120300000221008023845000220100000010008881c0408022108408880100200200100104400008804081928080002800a21051000000008080008004000008000200500002008080808328850021f40005000020052022809081120420203080800000428000280041414010441100a000200400310104b1000190a0900400000440200000c2083504080102020021000821012002000000a0010900404000224100008842200800001020000190004024100000080000800400500084020480000010081004226000300400001000004000200820020060001008000114400200000008082300100000000000000c0d80060002000010040040000080000102008000840000000820080000008000111240808400400040000296000098010140008002000020c8010000000048000328a008000000000048000400000c0008000c010420820020001941000a00800001300408004110030400a0901420820840182288100000000000005403000000080288100844040110248012040509000800c6a0210109000c202288000001008600201000120130000c800000040101085440010010888030800002024804000400004400460800084280000800010200a3020000000080000000002802500000000010040a100000c200080045024000800200907020025460800800400090000000300000200000200000c008231480004917004100c00020c0010300000a0020020080020402c0c0404492010011082008800000108220c0042005001e0000040010098080000f00008081e6400108180020001020004405802483000000008400000034068010204008001a004001103000040000000004141208010040008320052208004010680d00000080c922409020300020008248090104010008210b050000008000824103101d00008000041010040040808008010081101808000008064000821146000022004c4c0400020431008420000811001000a04000004000000010010000800002400110400000000021510840000088f00030550401a00800002088007000008802021885000080600800c00000241000404000a40238801200820000000400000800830000008000000000000000002000410400000000200010200001408c0080000490080000420083404443248090000080400905800012000040000a00284c00040804242060000008811000000202021029888004100400042860000001800104100012001001c20000c000420840804008020010100481005883020000100000108800000042000380080420004214400100800004000000008000000000021010002808280001000409b000001120020002000110000412000008110000220000005188000a30120200001026104100000000493000101000000105100084000020900800582011104080060021000283001d06208002004e0040a4408008820d1008000004448001000a00100301200280000468000000080084100400025001000885800000108074000400060610084002c000b000001000000142180a1002401000180206800028002800800006000200300000010008440400912800804c000020489002130400a000c2800400042000004803040008004204008810e040220111301000840220200020005022010100201c0a80000010204021903000a1408001240800000024001054018004000060080000000000814008a0001088108800a000100a142200302001000000400000080088000410080488003100000080200900200000408000491041000000002b080103400000405100480000100200088120410004100000418004a142080136000804030021002006000200230001a1000101022018020401001902004020000900002a400001408900001020040102050004040800000440800000002008504040000040008000040a8042440010800080200130419248000800009012020280100410020040112021804100102008200880000001000204000004030000440000010000880020000018010040301000008040c04311010020022000080080104900800000a28083808102404060002012d0180484000248802000040080502002030000000c400001410001800700400808106000000882051cc0200810004000200262400010801500120204000020002000c80403000280b002494180080000000308022400110005000c00806e0014000012028100021a402110022a2280c00040000030188040200300000100140081c008002e0282190000220000210840001180000000209400010000024007000008409000c1120008284a0823002c04b00200048018401064082114000000000200934201000000100086000482000088102021800a0000002020001006080040000284000ec02000819c81c0210008440400000000021182104210008020025002180400405a01008020100060442a001088240002800444010100420000e0000308004001040021c00080100000c00800012c020011080800904002000000011090000440800e0001000018800881080002401830024400002000008800008104800020200884080100801600008200020040c80205880004412018000002414080000040a16041502000000806120511040180008080080040002000c000040000200004204820400800b0000400000a80a42002002810640000008100e22091004025010004018000c4104002206201000000a00c000040c020000832000040000100601000080100000850002080000000a000018008003002f80205101344000000004008010280020000000d0a609e014b4121250d60048010004030441000041a82480108080104200220a8b208003048d00c00e30400000d0040c00800001004003058c0020004003003000041584010500000208805020000024012a0082080016001080080200402010800844480000230000008041080000a000ca806300000421110801a60010220004005000000011004802001440020004042812050004000000018120400000c0002004000000e0022244284324010005801004080000100000130004a8028020008000804000009a000c018004080a85802210a00a1042000020804204102101080e042a000021019001804823001000200010000104408000021008200100002208010c0094801000844a00200808800061140000042800002081811580000200004a0040008028100018c00440040140001200202000c4020481180808c84208001002040050018400800882000000000ca00800a2140080a0980200402084200000021400002004280000400602700080000020000002020000010800241844c00000000a080110212e000000000200980c002000800101000440000080ac00000010110008027810001010804101904008088601060800040020000018022c2021100000080400002040400480001081200100528001000101004022090082000008490900044800010000200000000002000404002000b804080000200801008200205802082248030310005048800042001040400210000408020820200086008402001808040401d0028000b0000182200a00002801008000000000200110004040220018041010100004a0820602140000008080018400848000000a001a00000040001100e00c00000000500000a80201400c0440003080140008020010a084820400020100800080000402000000240091000801002010208440048100040000000108080200800020000820000000540000404040800002004108004010004000040400008380200000c9800200000010004404010018120400006002016008008c102000801440000400004000100050850480220804000020040a00000801000000100000004004501090a01c208002000021c100002000400a20080080000900e008000c8084004064000000210800000000002040100084008000402483120012100c00004408202800000000800000005140100c8000b3004880000502430800042020080010000002002003001000c4010080002041088008a10c000000801824024210000010004840000004080a13008010c00002c0984080000020312050c20401280084a00271004000000000008030004000600422400800040000080084c0c208801000c06200000080020000080000080006800001011882844008080000048880000500200800c1804000030830110cd88a28c200020200641410208040411b024814000002804300040c00002480710500200001811001841010304008404000509010184c4020005a808208002c2014004005510000c01405040002840804000200310800080000000100000200000001c02008400802080210300100100ac050c100002000003500000000000400900204820311403009800061280e80912c0202209880204008400800400000000004000805700401030008853121044080141710080803040003012008110210042a0000864000400200422409001040000008000102020001200442085002300004000080200010100000000000441000201a0000800209000c20000c00401080600a80610800000020020004009808000102001000800080040000110080064030002000010100108010400140ac08a1040004064a305208100400400801c000010009000000c1200102080222022a0249000e103204c900000000000008000806404008040040400108020046102180004040540000420000007000030100000e008204004809006000a00002020280370084c2200201003012108200c5000c00232211100114c4400020000001881000000014a00182800400840102002000c000008204404500100200a00081000084102410002420211c3106008014210066c00108012800a800802203101c20412e418081064804040014c80000000008412000010048000004900208410c8056000009200800810000800800012100110020000480c53242100080189520841040200030004420202010001800080000140c20010000048004200010008102802a000002000100410200c088200020020940000100280052004006001000080a04601009000050080020000008004000118300120042020200822182100400880814000000106006000e000404504c0020a00240002000011a200000020030801101001010080080480000c1081000000000020000040220042010206158200020000004040200040000110000800004002c02a000024000000202a026808080000c3040010028008004030c00000010800400200a8024040004000964c10800010360405000043020408100c004000a4002212140118201520000004801001010001010000209400000441000008050508208008040800002100081000401901800080808006103004000410400080200100302000000000028409000010040000000001008190420080004031210032244a0023104c4010140000002800280000010400400802080100004020501000c020801021040882004004480000044040c0000048204190050001000000045042284280000208cc12080073000444430020008096000700009800003102001800400300010150000000054000100601406001020188540000900208400621208000804040005000040010030001001120014400409800000100000040000000010028003001010440004402202008a10400000000800008000010008820202000002000000220480108402080089004003000100460000400024081000a0810800000c020000000040883008000018009000900388043001200100000602000092010002848008000009a0000204000000020204150045040000442100800a410701200000020240004040004110802801020000000900082100008000001800005000010002020000081001081080180400014030001448001c000010800842040002080804429020150802042400104000002c1800082000041b20001040080000800180120420a00002800010100110000000400400904000440900220c800004400000c4001001481100080020a3006414002004108000103800101800000104002000000024800040000408000231412004018800404008a02001121801002481204a40004403002010800861000220008c00000281020010108006020000c806008a12210b060000140050400120000a000a00302a00304000004100110a000c0200400102000050003042101088000100010004810800800222a208e0110a0060102805044800210410008000640004000b2040000021000c8400000000043002800d1460000448b00000508002800810100100212200820008400020260000184001008314000004104ca38884800020880010384122411200001600801800108288012440114040018403c00014400381130040a5014006000800009620e0200000800501188002402820024200040400400000200082c900020104004080104802c4010241000208004000800000010280300012080000010000040000002041004a0000810008026000080804a00009202a03000000030000404044004200000002690010100010002a6220a18801020001000644002200422009200800800101248008140482050000200002cd804400000200304800012010c00040220050046080200f18000808a4080300001100100248020040040284080009a441110000390020212000002200006c1889880800029008108000002022090402288000018088000c3405100000400400028831000000284005800200040000000024800120000049010150260004046108386110500401108844400180a4122218224001021008210a002b00000200411830a012404822800a0405010041820081010110014000440202020800001404180120108211005002000500240100e21080088020c001800000040910141006008000840024402400000000001210930003010001112800000010000600800800020082200100008808441a044010000081000902000000000000004028000002210a10410002810020000020082000000000001404090c8000008a1001c140000003100402000020018400010248410280000000000800000402000000800028300a000800c040080400410000012ac08801402400487000421000083000000100104200100088240000800000000008000c0c8004100000200044408680920008000190800818220000008400000110002800c880400081820100264100400038400002a8b042a400000040100205080d420401002402001980204014000114004020000200c2022684100100021458300002001080240000a00c100602100068002080200485204020022001001802801021204200461218421000011014008b040080006801004800409100100800208420004e02430000000004080000200808100010010102000084020088c03000401011410080300004050080600800c080128031059590a40406418220041001088140000080244a0c80100800045a0000448004c00010000a20c000501400041000000040080200100080930004001001022000400180800448002001100800000400310420000000400080004a000500008020020010000002804020000008900090240820041100004121001620080200101000402205000c100000940084c002000000010000002002020000480a0048940829204080a00800461020200190006106048000001828010001043504410020001041940000080410200008003000800000005400200000250810080002000007088000200000200a20000880190004208128001042000a4010230000615030000080182101008210340801030980088000002000880000a0200888000038006001004806008300061a002840220a1026404014002000c02013801102020882200081008060830295001800020000110022240a0001020140012c0008440401000801081000200020204604000a100210608200020002048002008080208c308000000801000022210000004040284000000c0001201000101402000101044000100000000400830003a401801001200280000000010038084200020000000848a00d20084000540006010c3000008080100005404230004800801012048000800206008421010000001182004800460008000102001000100a1040042082000004000140200002640032000090201130504814048e00a218000802000000880200008248830040c200200000509200080002401000a0002030020210000001000810408000080000448008000002008420c800180050040810000000420001000000040900101100c0400040700c500002001008200004000001008022024012000810202800800120000002040090044002090024400004000810480000050000040004806004408c008800901000002202000200000004008c8000004000300080141020020000000002430904000900802000001040400000d040400020880000048112002200000000400628e804c0040020100010200000000442205014000900e00000059002004042402812001100d13040c900008a00201000840030018808042084000a01004011100021808242860200080082018000818012800001006000218124008018030000800000012060c008081108080080040000180002240100000000042043088402d8420000080081002210101002600656a0888004802009814400000000134080002011800040210800880202024002001000c0802104001020300010020080010684000650c4003208000214c00000000002000002002008c000a0004848803cc12040820104040281004000430031000804040005240480020880a04013110080000010202032000000000260400004100848008220102004800004011440848001244000800000404001380000820800028806601401020001200096000122000802000701c253008000441005440000000080006200203080042002081000100402a1800402004d2040020420800004120100008301001280084008600110040c0022400100090000a110000024400040080180102000a00200000c040b126008048000216042300904203000a084000100000148000004008081000008200200400806800c0008801050811000102024088010a00d020400200808010201102883280010040288008800143201104100220800880080480802100020021842401045d4000c3000120104209144000100c100e000204000200420010040002002044100000a800000b0080208000302ac0000021000040002904c500407204001228ca2800144004001082003a8021824004808080010000220094000049c060a0200000a0400004000004880001441c1020006000008105200d0010002000108020000540400000010000c000000000041000202000000008000009052080824105100100108602018030001002080080200010008a00000440208000084000044004023204802000100060110080004048002000212098900000200140041080044008100100000c280400080a000008000008000044040002000500120010422020040001001201400000201009003104804000081020000440020000001a00201000561401000040914000008400100840000810600001211000400900000000610901413000815202080800000320424000002000800010800c0042a4000002040000000050c00040200020004246000000840400802000a4a0002002000000080414140090050800020100000000000801119000040122142030022004002022804004c011000804001a401005204502000000240080040080000800006e00400003002000a84480100400101010030022040026000000941101800401080821004080400403008805840000400404088020020008a040000100400040010420500810800021000022492000280008058001012000000408004290400201021910420001100008028c24000000804010008920009000000023010004004040a0000200400800240000c80011040800402032200004010200002080001000420200100300250810902040020020100000a00800101000200040000018003a541010004000000204000800004200280800000000001124000200410010814103c0800451000004c0080204800000000502080000000000800041e000040020110800000100d004801000384a042000100800000400004850000046002008000002400c000014c200000000040041000002000018180900800010491000224000c0102a4404408402200a01a089000003000a8008902040000040c000010100001816400000001000040a1802004003a00a442608800088500004c400111000011000e010700000102140001084000020b000000008004120000a000001014a1000400040803850000080806006000800000400c000d10c10300899810000100450224800c280000c000000c00000073144001112224000810201100088000201000018004000005000002108020220008000070112004020006000004804e112000000820000401100144000288800c4180401000000440400000020001102120400040004a10000c2004442022008804000000030100190400009021422044013200a04041001000802800184080110c89020803000000404000088080004c02080020001040008000080004c402201000004001000800000220210004081000011940092800410040820040200040004000002018000c4002000108120000010060000009002a811004041002008200000020a400400800400004100084008122a130400ca40000009018202000820906200900041480400220080100181000004051002400400402900080100010000000801010824010804204430c100008200400810241a200021000820040202040062048240028800400101000a0040002204004000000420a000408084804040100080000100204c2442100000018a000018008c0444000408004289002021400842b000006a4e00120000000803004001911108241080000421820080008800008000000140080008a80140800220100242804011000000100100401c500000002030200001000096020004004010010090004811002008220800000000040120800310000000402201000088890c0803010580400000000a00c40020000000440010000100900200010020c810450100000a21040004080040400004080800000000502000a020413000200000962300011010020001410040902000000280800000020002040013222000004180008000020880050004040008038010001000401800900010800040080028400010100004010100040181080400208000004005108922003002010020280300c0804c000080020444110000103620512000c10008021081800040214903401100140000000400402302001240848026288004c0000100062018022010a008400204011001001020200002004100200040000902400084100100020620c006000600001800201000002002200280440c240000008080420010c49a84804010049000060000038009000000001080004144800000484a00038240100800842000005020d014120009000c00020800002a4000426800000000461200000480814000808184004008001420802010020024008000300898000042403102040402006200088080018010880024040004601001808000c1020040200041202884002080a080000000000400000000080840000002414400009a004039084020042400850000000900004000000052042100080900840000018004800520100c60010020000005308080002841200000214030022080000000000c084010040004e008003510000041b042c302008000010120004000120081110000490402300001084000010001800000800040180088210008024008020000020800a4408248100000000221800004a000001000800104601000100010490000080402002080001000004000a000000c0121400008088000008040808161001220100004e400340280800820641080040605001800c00000841f000006000200102080022300004008400042c0041100410000220280208000200000408042400a408408a02083209c000c40082240150408000550058048326000000800000890300010840210160211090030823000080002024002000080900298002091020016110000500c40200000400082108012040200c7280152000201003000081c4002040400080303002080c0414001800140020040300080080041026001004008200010008021000022800200080020109290a18400020020000300020194400801623010000000900008000000040d80214000244000c18844044a0008030040821000101000040081234a01008400220000040224000210200902101000a4002008020050800400000a0030c40240080000082000031000090004001000120004000434000011600200100180100041a200c0000081100c540008042000008020004c002200041800012000100b0100880804000084001000b4021040020090616001008020880080000000040009000014001100000282200a3048062001006000002010200100082c400200002c40002040000498e001190100010030800480a10802a02200000c100f400008000300800008110080020030800000060c002044c200200200c0100001404200104490041060022088200810200804244000204820044850060100000206000002005800002200400000000302010000005000120240004010300080010400000412040000100993007014022045c000824c1210004320004830000040c00400000680080008000000038c51000028808c8204001188401000000003400226002400086020020020831040880013088100006010010880821842040000001006022020408004c1120000800040220002002000801000a00c8260240208011020048008880041031010618808000100011046002000104000210020a20006040002212000004000000400000284102004002880004029000100000011100100ca2a00000008081000000419100001000022080090104000488030000900091004c00080200040c80042040002002000018000200040a00041980c08300640040002020000050300005143600820080084020110011404800202202021000200480040240400020a408c404200000400000034400000048000010402000020043000881040100098802004910001003000001000400489644000004041004802600201042100000002040a00a000001c4d240220010001008182010000a00028030100800000004040004004000000200000000800a0040820014008000822010a40000880ce024000000001024d400140020c4020000c48000802010009000806401000010148006000208040000289200800220401024108004900010000420032084122404040c001104608000000060001020186000002204041000600000130211200800208038000d022200020801820000040009004004000401080480024000000208004804080802400002000104081000202a1000c904024400400180010080080010700002120009040c1400a100201092008500c001004008200902040c0284808002821000888000041200401008000001002008000100000000200102000508008004012011009000000054202000200124100240001004000000004400012000400000040010000204082818040000080085000382004201040801460000104042020200280000942401050000010000032012040080000a01300980a0800044808000001100804a0808210000188c2010084000c08041068800c018000420008007310408c000000000400410820800041100206000200002002000822000084000100024100000800200004000046000022001800013000100010000024000049001440880100900402c00000000010040002141004400c2220080050004404849408000200201208000000214010020040889800004002400022001000200010100442028001402004120a800810c400820114a00050000c0200000004010084081000000412e000900002000020200c0010000400d0c0024006004000040000120690c0008004004004000422420004800014200201208406900000804000000448202110200008100018061008008081040000101c0000900100000410182010210080010a200408100400040000000088000120a28a002024a20001a0840000000c0200000000b0000400000011000100120032400400082d2200828400b180000001811004101048024e01c0044c0401c0080100008040a10010640000181010080100410040c0800000e0000d4000001800029200008000000060006048c0048c00140001241138440100c42002040220602020810061800000000209004004a200098a480042824a14a0002002612000040601810001000000000008001000400009020200241200088805824a00002808101110008002228002000000406400000000e200804001031040000c080061000403000009010200400808018204010808000001000441950001025028004000084100c000100040100000800000900008008981020002020010200020c050000009020410001000408002004002008022810014000200000100620040008000100104041406010009000001402001102080120000200700100000000021600000a0002009100004000400010208801014080000104000020002960000000000200900800080008000890060002002088e00401001080040840100002000120001190041a204083001000434412a000000484020409808060040000809022000031008814008080010b00520020140061158014000000504500000300008001060180000000204101400000104002000c000146402208100902048053000202001d020080004000220088800800408000280000040000000000a25000080404000000000100880200000600200040420011904c4300040010000006203102008200001820500041241080020200008061001400c00000200c800002080001000000100040014800000101000018002401200300800000a000080440004910800000004000012004a00c08410600c00240401000108000800000001200000100000210012000000240820009088000802008000100102040002000009a80004000041800e0020010800200120010000000980000000000481020080144028030218800020a20040080d080007000180032000080c60081200500011000200a80111224802000a005002000008030990000000226052000c00000408008600220000c650000080220001104800080010905022800000000e085102000000a05000000900008008800400000400092040000000000038000000022000300000048100500c8080000010088100000e004c092418000100008000000803800000000604002800000001002c0006000420200000030000000010804020000010000500004008000026064210402001084001001300c84000400024040200040008008801480480804019001800000800044800224000200800a40800880324420040000004019408102a0800a2808200904000100000c00020004000040000000000000040182040000c808802001404040011080108040044431081014400000021021400001000000040040112008400820002800844000200909000000848804008011286000400100460450084000000004001025400200802102900000010800022000001880041000000200401800000001040110001020001001240924200000800184a920000300000210000000802034006000000c000409000804800000261100000000204100c00000801001800548010200000c002500020020c0210002000002006002200000042501040028210020000000004100601000c0004048000088000809c0000020400000043020809200001401180900010100020000008000010004840401008c0140018021002024805048000108000020325010600040024000040000000c0090048900000000020020400200000c0000064048000002200000500008420092000182008004000014b408500010000c00081200200882001210801040000000000010044202010140180040200484340000324015000c0400484000808004801181101208220200a00c00000120040088200013404001020011101102100000300400040014004101091200541000f000200210008a800420202001202880068124200408004000411a0201000000010020106000000008010c800480005000a02000000001000500000018000000000002200000000a100002010203000000060000020200000052000010000800100300400600028890408041001680100020020000000c00000240b2000802001820080302480420880010010005080000001001a924004004c8020080408610410002204002800010000002000980400094000104000000801a02208020c0108088420009804510041884000280001000630004010500002a12100100812c200800400e0000808280014c0000612454220020050002000800080802580900d10000801200800200010009001002a00000004100300200400d40000082000080000000200800008022040c0080000810000080002000010200021000020092800400008500a90100001020089000110050001a000038100002040800c8202408000201000800404000500108920010022802040081400010040818002c000519800001180280a0080a000000802080020000080004410020001020400400004008000009000000020801d0200030020400c41402088002181000040003203040008410100028000000002020001080200402000008100800008000480180009230100000000360000101008004010800c0000020000400020210000011804100000010a400002481008c934a1010388089000000409000001000011104400e18000220c81004002408800004000008080010000020000000004100a08000800ac01008000000009001000900009340060100004000009004400000000100880000200002802900010020000400001000000400d20030100080002020820000200410000b00008280800880008040039800008800000308048000080000110014202000015000002000000e00222120000001000038000040000000089050800000070020000000040044000e00040001010288080000100c8001820800200884040c6000400000800500c000801c00000408200800aa8420001280020003c002000010102011960020020802000001200202010444244000000080010c08008100000800000101001022803180111020c202018024840220ac11001800003404444a0020000006800000210100000448003c840000882000010089000004002000044000200009202800201400002180028000000000000001000010200400110104c1422002a2034040202002002800008b020000008004400004008090461800000004006236098000801002400000000000840000004101102014002600400500228010080000000000048010900200000400080000d1802000831280004000204a1000008004c01000c081000010400004000800084000400200048000040230080080206200a801000b800002480020c420000009000017000000000180c800200100000060148021000000000050102020000202961004020000000000080024432000022600180080010147060410044000204408200800200c00022000200a0002001c000c00080b0310b0041008200800000000008400001040000808406001010881c0820010008000000000040904040010001002005200140000008240250010805040401000008200800080100000060261000008202002101001001000000002000014000010005200001381d8c0000201200010600200110080040202009081008460c304000000040c804010000902020100000004000000080010062002028000000000a000808020009000f90080082000002090000001088048104410000640400040001010006408504002600c106501102000020401800120004200204808400013004088400850201401000000200040800100008000190100802408024812880040000000228000202001005440202410e000400000400000002080000044400041062c0040010200040004040000000000220004100c5088040080400348000902021014882200108110000048000000000041800420080008504000000003420410026000400400000212100060004020050202203000412040000010c01448c0480010608031a4200000018004048000403005c0020400000060242880008200001c0000000280021402448001000000902801120400302890400002001080000000040002401804000124184004415420002006802000004008004008000008021000810018000002a180016000800610100a4802044000008102c0000030002a4330021000000322600060000448018200000200c0140010808530014080000000021401a080800800c00008200040400440240002000023808820422210182120dc024020422848104002220111840010240090444080020010804021002000002a000100000884000450200010001010004000000800000000801006081080080008340600000c40802000102c00000040010800442400204500000102021000030c0000012000002080003000080485b08150000008820002008004080000020000240c008801004880040110048010248012001100080200000b24880008000020000040000000860008400a1000400000616000040102002800a0a20000000004800007b0640000001000080000018001110220d810c21100a811000800000880104010000104c0080000304100008400060040001008000000002080600800401020624010208824040040400032002400100000880406020003310200000210000008804081240000b1060100800020000118104820c00c40001010488084037003040060201000b0000204100000008002000001004000800041181000102000000201800410000000842410300100020800200001006002000140020800640010009028000002200400040002002a000004001208010000000200010400000600000000100000001800805160040008028018014800800803100000240000200000098818041010082503401000100000080028100000002440000260801186146000a00040010c30000411020012044040900c0040101040510000624080002800144a80540004800018008004140008088802000081a4800002000023400040802140800400000050004010004001002020001000209002001080200004081404002100a00200c000200000440010c00200000000000000006000020428000000045040000000010002010088000001210a01004000a04588280000050808900a00001000100144012200080160100000080481220010000410a048000040c04000c10000050001060202000040014040014028060000004000400060001a01042020010880800e000c0200580960010008000000008064000440804040003004040000100800021020006014288000c104001000000812000080140008240500000c000a0003060800000004480040c00050091440322f0800200402041080040080000280a00000050233201100080000150020040020000000014200102001024020cc0102110108001080000c2000008204808038800049001000080000000000e82a2400404001001a000105001c01400a000802004050000304020440528001000004018018000020400a008c192800250000008402a808601240802009300200d1044100c0004020080244100040020202180400203000820880002000000000040400410980000100000420809a6004034440002450811411000082104200400408020010003100602010201000d002a0041140000810088000000404501000508a08000401c0a4000019128060020802004008080009d0039000018002020312048000a01800080004001100c0001804000400400000020880000082220000008120802210a40a40400800028800028200c010902000080830002100401120000080c81020a000c020e00c8614090612a0c80400a0c4086428110000e40408000000042003020008160002006480020a0020803401000240002100008200008028400000020001008000800400200841c0001020003040500040001a308102c81101800008500130bc0000300008110804800011800000040400102000000800004c000ac1888080013402806800000081400c9000002040800621d0100404038024000000400000000100400008000131040008023012480008052000800240000000005240000402002008800000084814024822061850040040000002049c0004220044804000022281000400101100906000200ae0100100060108002000000410200000840020000704840d001200a0a0a0a4000000002000b48004214001002004048884004400201981044020008010001000800020640080200100081000122020c53040800000000009002000000c000c04800000210008008200492009002071000200000011100801000082340011008020104812000108010900100000010000000041002064a080010000000808402000402220001400080100082808020000101201800601020040a2c001088a0002082285a10c100001c8004108000001421808000000080005118491240118062045240103000002808210201d0c44200400c0000894008040200001000002011003842008004404002a0c1000040000020220108800210000010001000040100200010201100040000101900005908001008400220173000080028000000000200010100000a0002082060000024880000803410980000000004380020840240008441000050000080940001200588262000001100108d1800920302018078122a00400008483c000800011100000080908480804081004140320090404a810601025000800002802542080110300818000021020001006802608200000900200020012084000a1201004440a4008600081120000800b010244003a400020c050900080004800248400c800003080240010001000008200020240100101001280820100000694049080881020000010003008000001a0048410024c0441002c860330d826040200200928080c4004012009296001492201142041300090210008a20000040000800c1000841002010400044800044400414414806443000493010000050002442c00200100040108003100400048001001000080804a00001000420000100041400000000001801c40000400104640200200008801003002041084020c0200000008006300020000c2a24128831020002022002804802400088000800a100310000000c000204002080200000080100008540032008402100020240c9000002080c04000011400040803000010288004820030280060502200025006c00400000184800204018000002000802408b00400040100000040400000010000000b800081000080000804000000200000100091020022094800001402100100040200224000480040c00010000100000380000404020000104400010a190080010a00030010840884000080900020221101000001046030014014004080440010080000209002c1404261030824020228090000040800300210108800000300c000c0400010110000011000103040101040100488c00a280200900040088600000000042000004000003021800000a604001021080200400404024080000001c0880100101000000002004500200020802082020008000204044480640044020010040804200c08201c000600000480400c8000208d01220000c000000c440021000c000060004000018000c2a00801440010050001006124000002c00120090220088040001020004249089000100084140880222020810006002208200090440001300080000118030080004002082000a1a00000802004084044800020002c00000c0048100011819001000406908014100580150000031006002300004200001001c001400401000c40400300300c300000040024910110020118024088000000000000ac406800000044002c000c200080000800040800240003000100000000a080004500421020248000480000000c400408a20001000006106100b04400000804000000000002100204006a454000808a8040006310206000008009000c002100112008002202024860800440000080100409102010100000403080080012408122412002008104049000000480041000052000842000080018121000024800280800000400006000328008204401040c01020300280930800004010078040040004001030214028000220404100012408c880000368809000048403104021a284120009100c00200501405980040000088398440400841c00000000a20100400040040022000000810a08a0100002acc92a000024222010041800980448000104010200001024900002000000020e002400011004100204203200c0020001108882000000200c100000248040000001080180042100040204a088004002008060103801401000310010040000001822000002000110c0220100000000040016c40c012801020124044880002a200006000400110800020241084014100000008800000c000404000061900001210400404100000800002020018008040800891800000000130300008822814012010442003000202400631040a002a0080242010000a008010218402c340020040000000800801100010601060002040081104005028081a000010010200000832288002080304010318000004801000828008602080c000f042010200021401001020402128000018001000021000000000845b001200001202000340800046010004151284900100202240e224a0000682454100020041824020018a0c504002000000020002c2920260c000004010048022008401080120100280002000021430a0000404248a101003000000120004028400000000461142001120886404200010000041804004082005292400004100c004090a108180413901800c200004080a42840000060300018000006025411200000400001200800343000080180060231014000a80080000014cc08000210400c00040010080002042000110000000020400c2004060000d414204020a00205800000020000004801008064020038242000801000040001018100046100020020000000001060006001002100000008006800004001008800420000000010180c000f0001040018401007081083000120001200880004080040090004200601a02000000000720a040264010200190090288000102081080000000008000246041081000040400000c0c00200015000180001a000108000080010120080002000000080000011001d1010c040004188000420000002008084292000000420000200009044084002004020800201d02080000060100810028022820010100040000400000440040020824080060081000001402023011900000220200018438024003280020000810020010800412420190008000112008c0200400040208000000023011804100c00130114882400020481100000422010088424065201000080208020008009240010001101000000000000800240016000003004140609000000000bc104008020006003000104482312180a163c00701181000020000015088020002000500100803a001004200c0268000041010000080400004c992052010000001000c00840c002042040080022000118840020283021004002100008800802008080001018001000411020401002200a0201030000480088005000200500000880015011080804000104602800400001008720100000110400010000c02240088100000018c30201000010008c0ca04c00004002010800100101401024020000011010080004002202c0180000020010604000000841000400000100000000cc848003000000c0020905200100040200400a100101c034110100c8042000000001020008020000041801028000040201030000891a0c00024c00000220007082004044220020801080000421140004001060400028800100000000804200100221000c0000800040100880081000802064008804008020800001001004400101020040c040083100840120810210000204044400012100000000804408308200a20020080410008001809c8000023140040000000411800410000310a0050010808004004200040200c000040001e4000004800220a144100008001020140000401004000020008cca9814050400000000004002000000020c0041008210220070001005c04102a4000051080001200009204080340020c020c02000220082a8008400000100001230200100c408441000100010020140208142826010001002400420802042180260020235804001802002806400010400400480001861840000820004600008000060804000001000018010000000040580802480101104000401200020200004000801204000000040240002000000000800008802400104800800000000800600010010052000020400d0040040200450040000040002040000102100008000440c700020600080008200004004110400880002810200100200a0400810008b00220400080da200002800020400000000002015004008000008028001084003206400200000140080000800080200a11081081000420400800840013000003224010000006000000002100010000800a2009100480a0902100021904010000000800200000800000000220108001042404200001804010200000004c400641820c8800809008410801e4000008045810003000004800c202409000000406041220808482204440000c2408008301000100151324040080000001808024000600100a84020005180684000008a00841000051048000000000000900088020020022002004c0000124000048000002040000022801240040040120038010000020448080411000a001000002600000200820d8190001040c0400a08030150000022000009200000604000004060008100408008c24001080006401202801800440104114205400000808201800002211100490100002008000008001038000412000803100540000912008005000012001808401040680064820048800000000040c000018020008038000240842000000000801000000000822400002002004002001400108008208028049204000202200001800c2000040090010000003004800008400040600210400044401004808402001000280600088006200028c2000102220008004081020802844000000012100930000300008824cc0200000118019000809000000204203020000480000184120000208210008090040402000118000440000402c1400120e0100839004000000402081000008a006c0900100080648042410102000804100001000410000280000c000001c800000800400212a052800002264830000020001003001004080000510020510400921004040420000000802481001001000040392010450000200082a018a0408120000b0004281248018004100009280000110102080000020400008803042000100800820a0000b00189832420090c000000600081d000400820001081800210010030040044112200004004000049000004280140880008008884804401c0002240002000030048120001100011040080280400520000204402050010000802000040a009010489000080300000020810a40422084000040080000421480004081000080000000194009040001c012800000000a1800048a00018202000000800a000000001002880865041104c1232081900024000300200400000010003000041800048000000020420804c0811019000040002003c20288880858200000040002070004004000201c00000a802208011800003005201142059020010020080020002000088a002020004800480040080900040200809408001844402000302000820004402000002900100000008400600e440000800040050000009208840000002000010802000002220082000100000030419120000084000130000201010044000020002420008414000000002013000010002490320190194204000080001800080c0880220000006083000ac020138180018440000007188120c082008092000000200004400100140000440022600400020040012880104200140200100048006002100008100c13001000280184100131424400000810881004000400880b40000300129080000070080004200c400002020000041118400100000a0000002048260214000800008040a0504010000400090892260000114408018004000404004a0520091a00483002082000000000a00000040600040480024040000008200502103000000820000030000100400016400000040810000000c001c00000000940280000058890800420018104000000001068000480020000000010001410800000400800100080204804000800004501881106001002509000800048000000012000030000223400800280804008000210020023204c0108080000441020890014808004410004400441e000c08d00001000000640414004110021004180a106080020002080820000920c011028c048050200001020001841050080000210010448c19000002004800060201000090040104101000022020081448000000009020808200210a12000400010408010c000005008040010400301410002000500411000091a0000100400024400b200921048002000800088104088200400800880484880c010201a112222800402120200100080900881006001100008200508200820809100420010040024000010040004804000100200011000800008100042088200012084200000810000000010310000080081800808008700400988000120490000000000000060012208000100180200041028100020800014601080042080500000240000000088000004c08008000000490002108001820040090048020408000000000001202c2008000002000801000040901102640000000000420001081008000411124408820c4c1b10104080080000031400030100200040000400000880c1002800010a0900021200000000040480000009020410241010004200080900400000890218400100860a450850100291609010400001000000400004000101880002800080000408900000000d6846202401000000440021084018210480000004000002012202000054114020004209002008003900012040000012420005004008400110000120e580120000048400000010000d80208200020850c00000018000000a000000040010000000000883100001000000408024085005003000100020ea0000002000000024042500600804009900840102200901004001600002000000480010620000400060003040401208010018805042000001804200418020800400243001005000048008180020400000504004004000100010001020002400104040050805dc2020000800000044100400002002000640208080000200020810048040a800804000401001a4801300220000200206400800010a000000000001902000000000010000028008012400000305000000004400000000440000004100000c01821010080240000001000010001008002000020000000800840040094800004102248002040002060841441188100020500000006a0000180a00040000804008026022008000800000008600980040002894050040000800088004340000490a000000010080440080080000480000000005800000400a41000000000000903019001000000040100c022200004c0400050100448000120020101a00809084084a280008208040000642040018040004080100010601001201000800010004000044000002800080906480000840020411002840400a0220601c200032008090001040512108001004010000000048c138080008880304600100008004000610008148000010200000130400104002020001020110000000002192000902600008860004080001008052404004002682c000440801081042002280088080011000400200003000000000840c00000100000400201008140004004000040c0001008118000000300000500012001010804c01000008980800000004009480a602022081800302010201220000e004802800040008020088080900000428000022085000000000000820030046020001000000010200c082a00c10000020881800003120000050c02408401848000600041000a20001040200200200821091a409010041000400800001000e002004c00508024418220840000411044001084408208001140a808e4000020440014008000013000104010010e00202801001000c010804005040841004010050a004002028005080411900401b04000100141004010008010280081401944100200440004400000008020b040800044000803400000802400010000000080800010080208000001004000940000104010000310200808200001001014009180404082d80860001050c000040010031100000022000020002821104000a00502840000000005002102001628010441800060020010108090e04011001080a0000048001404092400808084c0200801000012200803480080c100a1001024006800000300010000400004000100910a1080004800040c040400020a1200084288010000019001022800000004900802000080206480022014080c0814c01840851300001010000002100210800000082200800c80810220808800007002140000000c200040820c04180001080040200400200400050000008404000102080100860021081104887000040880400804001801020108012443220400802492041000000213148000ca0040208880004000214010c028020030800800000000000900000c4506009000000001320000102080220400040040060881248801000200a000020a0040400010021080009010021a000028504924602020844002280228300200000000001400200000c010818100000100800400011000088040150102402008c0200000008a04002000001200001000108200802000002080102200004000a20410000080020ac240030000008c0000600086041004000025000414a8000212008224180110008002910440880080506580000008046009100100800000001801c0000002000840800200080124812000000018188420000000210080400280004c00640000c804000c4110421001200a11001000150040000002088040000001019c00a00200120511c0084000008024212c0000080284000008880000405000208000228270000800008406000008006a10808040400000088300018122481411880442c0002411000008000001200082a00820200800081020000008002a004c10028400000a110460222060146000024400000200424024041100808048000800400000000281000200000088800048001022000208000490048010040001011080008002210001448000000200000000206024000068006014010800100002243000800a210ac840000402004011008806704900000000015100800040010000099300000e00088000101202400210018420a33400800808080a080001000040000200000050000050000185005100040400001090400008000a0058060004c003840002022d10400100c8100220002820e021014600a00414002091180082400002400020804010a05006801500001a348001210100048092200200000000000020008001440010008000a182000480040014000282014400400110081000021611000020002090220020890010030521002000a1001000100024008000a08020400204002022001202800d8100402880300010000008040001300040001080e0080000002000009410000410000402201000046741000004021020408004104000200040100d04080000904c10402000000001902841a0010820204801041804080108380844000140010000211500110448000001224100800000220002008840828030001000102412200000c200400111002000080000105010044010030c42000800180280000020000090002000000000c0022c29804000448000022000000000501608001000058a005820200000308100080046102215000800400c0080108000208048180c00000001204880200000000020000804c8211001000000900080004001000088000442120440400800920000000020020000608100012210080000000002080008000026800040101081180880000004024020008002010090204820000040608004001000400044000048010000b00000800c8962800800000003000100000020401084202850088014000800008060001000a010001400a0840000060004840005005310000000c000e00440800081204000100000039002002000080021000000080100350100002006802000000000810604800201400208192080204200003c004008040008010004280200000808000000014000000849840040084e8200601002000028800c0010000010200081423002000006b14004440020801008000020000064020018005140100401984200021211092000104c000844091204100440010000530098000000100080d220901400101082004808a0000c000800200d80208808010506108012801812004100011400010000008005000000000020904000002800800000000008400081102021004413020000200000110000500030040000084020211204014400440201002200000000000000082081000200005200200005040830264080000120020c04000800001000000002080030994a6405802000040920240009038000240405008000000800200000800440000000090008010021003005410400100120040000801008000c202000000000108409201401000291100404000060228410040002002808600801208b00444000021810820808042080880400000105480001100020902a811240400400880004118042200c00e1004810080140200042411020180102190140121804088240002006809000004020090200a020290000406000080600080088026800080041002011000103c0010020011604900040240040861620081008040041022020a00880002010a001002000211000410409030080048080200000400000000c0160049400012040000800202000c0100c000004800000800200004420204014200800080020000180218010800000400002002580080000080400802800008000480e0092540084c880000400200080068000100402000100481302040020480000000c0020022271820000000200010400002820400000000001000a1445410220010000100480400000000011000008030000000110001007000130200b00000140022000000006c82010001280050020100000121208080c6003008000088ca00000100081020001800000404001020100041c02210800040308010150098020018028060048001210002230c200080a00102020010440098408080001811000c21001120000400d08020cc00010900012820000002080204000c80022000001a003020084110000600091808022000010040408400000004500a4402400004050003001000000800200b04008220031008004004009001018808460248000801002000000105d04006200880c050020c000080125040800200100200000180023048121001000c00000003420008288102000000000030008001000010081004100000be00150400040010000000000000004800000400001000a010009304018080092148500000008203015440200240a010230c100083200500401005080804c0800001080400100100600020220020008010014000600000241840000000300b0820030418230000882028008410010010100001004b02680800200020a010040024440000640100040000083824044003000406803080008800911000002000042050202018000041022103094c0000040823849e04001000100041010240014014200010808440800c0c2210c11100183000100404180200110080001002010002000000200828200e402808000d9008200410011004040000180104080004100400282032040001100448c28041808002020401008200024008284002800000c1820000808000082000000400100000040007002000024400208810200082101a00000e0022011000000800001000110000024085802010022400800000824a088084800000201000108200002000800011014080000800010000501200441024040004080001001801f26800000000820000360088004068d0310102200002000000c000040100800010000822408828000000e80400090000020001000020000200200822200021000401080080002000020080800a8404001a000002000041010800040000001a54000021002002108200b460040220000118188110400060132001000008080000818c802400080a000200051020080402342000080000000000001041408010840000000002120401800820000d08000010040cc06005820c001809001040c0400080041490418000000200010400004144400129000038100226c206400002031080882000000090100280874a2000014804c802490004c20400c000000404000102520080081000010800008001304200122202008b10c0000200010201402000c000400080000020040001048000010008000000800004004a0d100000c60c0002009000800082441040d400001021208101e00100428004008004081004010504200200cc0000012004094200012c0000380000000100001000022c2020800042120090200c44004060000000002002000800000140008080001000000004000100000010810300020022180210600008400000860000006280242110000401820001031000000300000000c410002821100080000000180c000040500001220888804011028002044000008802c210100089f001200c01a02a440422220440000100000100000200000400040800140501308000420100080160000010000020c800008018000802500004200480640020000004100100000020c0003040020000068008000000800e0020081108040040010000800000500601000400240080020018012091000111000e00180000040200440108001005002004840000801008080040002142028207000080004430c0004020410010012104005800501a000802204d804000000008000491204400200042142000200001480000083000000301000040040020802048100028000c040008010000c010002000049c022900000000284802024000020000dc0032c800020001063025000000011000000063480d0000020010800000b02440100000040201120080020000100002208000003008029122249000019000400c00080042882402000c00000261004c8006001308088b00401024080004050220a0200000802c00211428001040200004004000600c02820000040104080000042018000000010400100004000210020011000008804000008240502021280ca0441080084080000810090c11004802000480a00000800d200c6004082004006000401418024402040c0000001800020300000c080120408004400200014800000165040008801420c1020000000088820000000000480924000802070000010900000000083204000204000000802000102084000400013001040000000108200c008208820200002c00040800420048000000a0400120000100004214e2000000004000460000022022002005004000000804200000000300f000c4000000803058402000109408800a04140010000804000000004004000091000840220220480120200020b00064000000181000480002000150010040100008000212642608800080122640120090020000603002002210280106e00010400814800020000100000800010100000204100040000408000064086184984c09203008800020240000000008208000000e0401800440022220040000888020000201010280008840c040a60080100898800000110002200010440100300980000184010110040400008201281201028008082000210000026044020000200800003043002042024084000041049070000000a005e000090200000004100882000800000800a084880008a80631000004050c0403000010200400401200140004001020000a00c0222240008008004000001002404500210204000318041908008020800010e1000000820090000014001312040401000080802510640320108001240002000884050100c1080000004020100000001000e010830044200060114002200004000008004012040401040000500400280084a100204182200010220000080000001004004044e001a0480021400080000004510029040000000047100900a80000000400808010001404002420000300001402250000142044400450c480000018011003001402002320800022000102080028a142510104008a2808e4000000010010000008800101008210202000000440c2000220040e1308000204040004c000009a040918828100040102000326604361480d048801040020001080400840000824880000200010000080000800008000041012400028004000600100810000020040204080150018000c12021500601080006100a00004004813000a000220020808040d020106000800200010000002200000000102400000100093800022003000402000080a20010088007200010041000200010440180800a000082004023210000080004282482804104080248521020560000124004815008800808000400010008a4008010000428210040008a0000200200000000000020002010440010000208040022400000005000481080000810090620110440000028010088002230082400802068100006200000010002a0c002000120000c08408c100041000080800100050008100a0900580040100010001060220000200800000808000800000501014100601000208000040000801004028081002838090004010400012008000440000000020000014010044100000004000001000802a44000100002001080801102000010808000400020182422890000002006010001c022000900800865001000200400000a50000044000018100000080001000530080408048020008040022008009003002000000000050108001040000011402688002401a302000240210208810080b00000930201020802014040102010404000802040022110018010000402608020000126540022010001080000040c803050008080095a08001004211000881940042218900080000280042060a420011080c8200008000301008042000083400a404400000c09000081080080120000280000049820103300028004010200841440812310900000100001114408000040321480000010300000200010020000048000c000002880200022008828140000008c008180444400101028020800000044004810200a80840036008000090000000024001020000100004001020020010000160004000080900501040c000000a0000000008215c0001020040000012004004009010000100000000618800800210000200088000100008e11400000041100208808030410000000019800010040080200000080001a0000000021c842208000000001401000240096000082404805030000006085a0000a0812000280000880040000000010a08620020001000000080048004000481340000059268081001000000000020080000000c440020280410400000418200010100044008000041880442020000000008424010220000d04c80040004002040000800000000010000000004030280000000092044180000000000c48000024000004000004000000808004000028000040800000000000800080100090240000104012004084c84000000004c0028080000000900240110204820220000008000000200c80440002000d0400000220012000000010000000200000004080004024000080004110a10101c0008406a102000000401062280086040000410108810244200020010000010c040082040408008100086002080100080000100028800a000000808000001000200045800210000000000409200010002008001b800450020088009200010050420040018402140880058802208840040800040000200000800014808088003000800240040449a0000001000002802010000b02400204102004118004c1000401080008008400204000004002205090800020080800040000041021008400000100800000100120100000800580804092880000000010000c304020011801820001000000a0c404000801022000100002004410200420408c000460220c200000001000144041000080800000006081000808080fa040014800200001900104000c010000000801421440182080610240300041100800500800800000420d00001000014000006220001106400000403800000020600004000000070800800000108200280c0084048003019104c020260001000020041000480000620020849040042022000310100000000c20122041000000004050002c58104000004009140080222013014a0020390108a8882204032050a04002028490000801080010040c00106000001484900042002488001020500008064004030211206200800603004006628060214000280a820008020041022118002100c01000009010620400020804000812400010880000201000818200090a00460800002009004a00008002020621200380000010204220020100002100200000c08000840100009000000000008024400040010040e000008101831005000020102200400001882400002000200c40000080820010204100008840108040140104800400400000200008441105000034401020010000010a100080000024000220000448c1310000404202038000000040000040000a00440288000010c900001820044000000020600020401001810821040000000000200060000100300002008000800a0002a0440806400150402000440020b604002a4008000000004010102811430080001091048050005030800008200020080140000820010082008100102004002000148000042401024088000014000080001180000100000810401100400082040220201200020100003820002104000200010a2cc0860002040004060221008020100010804000680000020400100000080004200000024080806000000000040080000808040000200400408800661800000c22401100008004800002400008020101000000012001200480000000022000000400000840c088a0000100000410000100001c00010000088a048902200000000020420120000100400000400000c100030800040000080100000000000100010009020000c00104003000201220010200020002000010800400000014080000000002000404040020848014080040800010101082085040102081410000020008000000040000000608040100864020050002002000000a10a41008840000c891140347361000088084021022001000090c00000a02000070118682080008010500044600000041180080200020001060040006000004100802009001810008104084002000000600c082000000800a212c404100010000000020004001100200002810c030404358130400100902080c18000496108400002c806017800202c000000200000c000020004100a21000101000004088010800800021ca000806600000429420000006801000000800001000008020420080000002000001000800002400200400208020212020028002000000004c00880000818000010160008009c10000801064088200300004600040840000004004200010000000a0080a0402400000000012214010050038040002014020201002210000080020400040058000000010000000800200804100580244098440060000102400000400800500088002120112400040110200401400001811004000118041830008028841001280000000722200200020010282cc0001004090000000040101200100000042040000c28004018000000e000102420100c00040200080488000000010409420a000200803081100201006110201440028480000002000138010008009400001200300044100008000404884400000046b0448000000240204006000000016053000100c00045504006c8106800200c02524002000802040004040004000004042000400014104120400200000420808200823080000400a2006001000900220000100420002000840010c0c061000001882000002444800008400a000020810040120200042020010600004080022008c800101002108000000004010080000210026408000100000800008142100000140100404000000c00204002000140000030219410000001c080208802000100201000800a08000005080210100080400001000008404000400201200000429030180000220220808002053800000320000282010004001104840803800086100210d02494020000006010000000800020000090140100400040300080400220102009802000c101000004033800080804881000000a0045204001000080040400800810040201a0301180800020300580002049010088108a00003001140820010120100004000410200c840140002080106000c1020020002000030021000c01c12000a0404820002808807095080800840100210124800020003000410004002002080020484600032000400050020881000083a03020520890b60a04240000004001100804400000000000100000220400008400000000002000000410820ca9302000090011022080009410206000000520040100400020008204011104418020c0202000010604200000044006400000008c0202000000001001040000000200038360010050001006206055024001021c200405a100000c4202000000068080840010000140402001200100640000438000000000004012018000040800d0200852410110a04082008040801d200411201121c20048000302404003000030045012a82600000800010020010100820022005208a0242264001088061810000080012002a02040100000504000088004803000900200000004200c0000012200408d224100012812544080000000008814020930001000000800001a000020110900000802a00520000000842aa4008824700401084c2200108012071041040002008a86000100200000c008000500008100200101800c2008001084490440020420000008406000002c008210442c040224010048000805400000104408200004028490830801008090004401201d000400400040410081040000434000044820008000020101308000000020080400181000000100008004901040100002810008000040000001000048022000020000902600020090024080404001100082001090000400040001000000850004920014924800188800440010002040008000000402006800007880084020408100400a0000483100920409000c611220800490080014180000000008000080004280000008700020000c40000400208000080201400820041240800904088100001009009904002000d080c200030080003002208108300100000100048084000110310000084000002002000002030000a01000000082084844020000900a900000d28a0010248110008200a40000001004020300110000260000000002000102000428000000100a2100220000060a00880010008004100000800008001904002200000450090000100002040040000098008801800810081890040020000010020000100002003240000000002044060000040004892008000c040800010100800000081080100200000121800048101008800010212000000000444104000400040012400040402000100204900020010821c00240002000004000000a000808c000004200008400420400120820001040801224810a020002040200000010881000510400c20080104020000020094018880040c020020902000840a00640c297000000400c050001000000442044000000401800004140842004002680100424a02008020101004004120000258000805c030040ca20202000802c000414819a090001000010001801413a03002020240204008048400020428001884000000004000040020880410240020082104408201c004000c00400000000000002000000480c3000000900400000040004804040000004002a001004619004004242080209886008100002050039065000002106800400020c0001010010402010401000c00044100200010019004820040088020544284b0484c4003000320414200600004084042040002018410c0084008820400000100000000081300804020400440080008008004208000482000008000000020020020020000805000064802804200180c808000100a089480000f0008006004820400021800000008c840020110c2101010008004000120000000220000090001d0200001020001a030120080800680000080202020020098040406000010000c002010004000000026080000000108130010000000022080000007041300c40c2000000000402000000800408018068000001020800011300004401102100402802100000080080004502048d000008014c0b4004004000100840400001320000004010000002284006010002000400400020c000010181800000800000000420000000011000080000a001800002002008020402400420040044216200101041000000208204002005000000110804104008800410800301404000a0880010000f00002010c80100000021000001025000203000004000480206d00021000000480004030008000802442100080020609040009000002001000208000001c049009820070000200002a2a0000102c002200140a201900400040008300a406080000a000a001800304001421301100240040080800085810012000a88900000000008000440014800800202000810002202a000801005821800020800112400008000400400400001004004000000200a000000200110082081120002058002010003000102200200810a2008406002800000040104922c0200000048e00000480020141020400020080008c601040100400a86001000004205a000401200c82400001008300008000800408040c290000000010000088000001a80100500000040100100640c045248900200028200001003100c00100400200480004000804000184000021c802010000000000012881080040420252000204064808c008002000180801020000022201004400002141000000000600a00020c00481000200000c000100020c00020080000080204084101821110002000100000040110a080100c00000088000084004001200014000000040400100142010500600130020010500043141106090110012040040200400018000005781421900140008200020002002060003004a00014400100000b0000680200000000530a4000200034010000000020010202c000084200000000000000818084081009809008002000800204042600020100001008010081001000080000000400064d3080000000200a400000c0050060912004000020003008042002205802002000004088000006100201040224440300060100008004092000000002010000000096602020080020110008000004000001000800002000000002000020400110000000010800c430050081000800182000091892440814000148000018018008c008840000040020000122000420010130000200600000100000080030002109080000500480088000020801c20800240500140800020b000080400820000882c0000320000400c00000002000110200000030000342000044000400200040900440004080422004800c0020109408420000000c00800000100020408400010100411160040200008104401000000000081082091148008440400000000600000000b800008141400004880120c10840802020102000000c110000882000406000100160000251300c480060030a000b4c4310210210c02000000130060000000100801800000000180002024b601000084000238060088308004012840040480000c080048a0200090009400001440000800000000081841600020100018004000021400000a0090000882000000000001000024800b084000651900005200040000400400504404400400500800081000000e0100000001002320020124000040050020488002000402000404000010100048002000002000208000001040085000200080000490010020c010001a0010004030401900d020808110000000040030001000000006080210000081804000100040021026080480a2820020046080000300000800600221081004048000000a000200209000450140040020200a4060086000080010002050000800040000304000400080080000a800000a1110108002080104c1000004000000000400002480044048200100024e80000020002000000058000000cc0000000080804000010000200420930000000000800748100200000c041420450002100808014002420003000820000200840400a4013004004080e0060020000025044188000024000000400000000002040408404000a810040188020080400000480e040300160c001010c00002409082128814040000508008050000001800002004182200000000180080008000024000004d01440040300a802a000000404003001000002010c00401082006000149200040400000300024040400204800040002004103800881400140508520040110000044000000000208c012001000822882100208000048041010028400804004404008000000000004230000102001100000102000840c0200000000008061204000008000002a118200430c204d110008000010000000000c00b080801000202010034d002000003010a0080006040810a002800001a8c4004400090000100008a000001002002a00000401c004410800801148490008080021826003280000002040400800800000c00840c0500500000401500000210000128200008000001e404020000802811001080a00000608001000006816001004008201240f1060040000000800100041000020402202100008090000025000010008008a000a40a0022200000180004000108800000c000004008800400000880020000402001000040080688014810202128000010000180200008068021080900000002809100014c084000020000020010000044000022018020100002000000400080000000410001000100044000000400200c0000000008148a0000100080000210008010020120020000108010400022000082044002000244400400680104800401000000000000c1200040000000000800000800022000020084e000020002000414201000081204280610008024890001004002102088102420c0204011000004400000108082022008008000000120003000800000a8004002000800260004800401410c0000002408010004000200100001880082000000084048020043040802401020200010010054000008001004508402000040a1408500000021005000484410c002040000000001a1000004008000480900c0004010000024128000024000040080000084000820080212000000006004200220205080d2002818001204401003000a00040011008014008044004000800000000240000002c00200010040100c08000009802400102000818218028018404001002099040414001c000020420c0040090004040400080204422c02214004000000018040d2800000200420201000208000001104001000c00000801060001104a00400030040000083048881100800208000800080324020080000000020200004010c1c288020084008010000082020401008030813c00c080000400200000181083040001040604011080001054880a0808001041084008008600808001000890000030108000000104840200a26101000100480008400ca000020980100021404002006084068000200010240124ac12200400000081002104000200040000080002101000000000000a08000c0008016200088100c00040c000206080008008200820040010004044020000008002001001a400220000000022048a0402500800001400202080a000001240088180461004090180000010a1084080220100018020400002002000800000010030c010080000008820000204080008000040c0000100060480028001020811042080000022208100210003009920813004102a11000420801800000088302000002100803010054040000402000000080000000100e4c0010240801200040020000889041000200030440022000000443060000018908004cc00000002a20020040900100204814000000400001004000404002201020200100880000008004010002400102000000000001080002c100480000102090840200000080300040408040100006000004000040014000011400000000000000042000800010080004003000480020444220800440008300080001001014080800001001240282010a00000000200801000000440180000000000104549150004000c4802010100004a001180150000c4092008010000800000c02100020500011008020000140225400800008c0001000203090040a001481008008200001208000000c020500104000440000c00001000c81303000020410a0001004804000190001820000010000240024020088005100000082000820001100800000006000000080809200002204800c0000115c000000280001000001022000004000400200000008000010808110080000011001400a000000000000440910004200020000010000000020400200a0000008000040200000005c00c0000000008040d000100000000000000002000000800044800000000004190048026000002448000000000004442440220033480810003310000102042c300009000000004c08208001100180001040010001010060000a0008a04010902002000840000041000100020020040080403209009004000108000000000060230061088000010000010400b1300104004020000010400a0000020009008044000000004080014040000900010300000400242000021800d0d802a00000808804040a200000020b20285040000422000006200022020a008002a000000010000001000000480080400000000000001000000000410800800800000080012804000008080601100040082008004ec02000120000020251402000804002000400000031000000c28000000010082000008002400800480130100062000100802004400002000000820008b02400800013150000000000400802800000020000000080020000188040006025000a18810e00000400680200870014420001010040800001108d04000000600080982009004000080000200003008204000026200000800000000048004204830000120001000000100040814050008000004040040140004100408a10000060100000008000000600804040000001100000406002200200004044000080000200000014010000030010000400241101000100a4000028120005040040900080280301028000022001000080304006442100e8000024110008800020842492000402120000240011434000208000a015101c0d20600040000904004104800000420040441080100408000480000009001041280080000d01258002000200010081008000484104440004008180042000002000081000000000100000314a4800040000082224808100e5014000010021000008b000404000080400086002001001020240030000084000800028200c00234000800502041002000002810021000800000810204240400000120008009000118000020400000000124400108000c440882140020000000223022004000802020800069002221040000008060408000000000010146c1010820402148880900001228000088034000046004200c000000000200011400000000000008000000100040842004004800105000000c0002881800040040000204802000002000000408200000021020000083b042040204008080000421f280000005000100004008100020001c10041000002000824408000150000840008022040120000002010000001000000040000620018008001803000105b200012118408200802302c020040004641182124a00210018095022a821010081202240801004010a800000041004401c00020020490304012210000004822042810000005d0800001400001110621000001a201010c4080800000150800008000004000285180081000a008810100020002000918c00010008108400c144000020ca400000001000021000022804042a0020020080801404028200c00a01020001000880200000c2800122400110204100104000000002010000000008000021000000008080080218800060008046800001804800b080241000000410000080104009002018018010000000001112480240225100421001011081304594010200100000000001000084804129000040040c10000190804102240080408020440802101120080108002a400010c110000020820900240080002000020010008420000400400200180204008220009440000008034040004000100004800000400140010801000000000201400002300002000200000003499000001008021000000001080280181600000010260000000401020010114020014902000002310100100001001800001000000000008100042048010080310000a00c00820080102000208280010040200019008001000c091000000041000080c000080000830680010100080020002002110000040410000000004048000010480820040001008002001041800000800124210080008008008004e0048000000040040820000800100200911b0040005100002208000000000a000440c220014000000000a0011082001010005a1000c0004001000810000000200000000800100500010030001104c402000c0100084004e0800000a044003002044000000a00084c0004020400000800001140000080200000039004002020100040004000a00000a4005000000c008003250b00000000401101a8010220402000000000080000100400020041000040010810080840002400044008088440100250811020002008002802000530800c08380048800004320000004044004180080100002401221020040400008005000102140248a10c00010000109900000018001a000004040068000000100002c8100010002018844080201c0100081026011000004000421000940c80080204030010200020010001000000100000800a8010510000402001200020400404100001000800000000004002020044008c284008000040a006c020010004004000002080000010000a30c20000001406044c0c00100412a0000021021802010000000010822800014001420880040000440200000100000022044100201b00000801088000040002108150c10000c110008400062001002100a01008304000c1200200043800100480408220c2000001000800400022030000010088000000800041004400000020d1010000000150013000940102002101000000008000800012002000904000016000225c2002000018098244800200031800040200204100008010200000004004008808800011201082180880044010021240401002200000940400110014000010002800008004201200900000852200410088002048000401a0240300190000c20021021000200044202a008400040088081800051324010088060038008801822000800000000500000002040030000010100900c00000020d220800440140808000400080040830098810000800001044201400020000122004030000010000000068c050000020a05800800000000310410060001082000080000019000400a8004002024000602808420010440001100208058000010080018020200108000380200040049005000000008000000001000000000000060042001022a89000081000200021120080200002802088008000001c00004001200084054080260100010005002112002000842000400c00000420080094054024008081101048084100148400011020004000400011000020501031800800450301a800000026010900000004228000000c0280000000002418002008006000000001204d4040080238000800902140800800004001a0000000400000400500020822050000002002008000240001001208000084028c1000000080600800448003001828081000009000040000800100400140500004010268200009800042044080940204000000020800400000a00310a0000041004008002000105001080800000c02100450060110540000000010000104000000040024c016020080a040d1200300400000488000400004400720400a00080020008840000200010080900c008240c19844800847000000820818230010400440000a84049008000011020044040000200402018110080000c0200160820001030284022000880080210a002042810528100000000202008a20108810035080008004000100200020011c08004020001000500020611000080006b0804008000001208a05500008658002005001025002000800404400020000800020020a5000000100000100004000200100440a410001000482200002200004400000004000400020040150000240c820000230080406000080000320580200400020000020840000000000001008002040340800000000000820800103401120000300d00000e90240040008400004000000108000c000001800000102000800010404810040040044002000108100a000228000e0042480008008820408060008c064140011000000000081308806240100008002040000c000029002040820000880002d004800202080300100400c0102a014000000100080000c200000180820000000000800294400000000010404000400582124a200025000200200c0080000070000112002020028101080004441220510200840026010808002401000ad0885000120018002104110010002017801800040080000040408000800100090a0802400080202088000418048001004200208906104080000100008200001004481100c0901080198040130800200400000400214001104100004000404009003008040440800500002280120214000024020000840002000000100080804120008000441033008001800202208800800000000000080004014028410c060a832008104448800000008c00200000400080840102100040002008000054140004200080990200a200002004000006000830820014000004008410a02040900001002000440001020400000800120000201110004c044010000440800552000506128320000980000880a000400000000010a803000080000000001041400081000000048800800a0084846018802000060000000081100500040002000810200000004002300324000152004802082040080004012400400000110000000104002460024402102410000080b0400002021900088060080188010a0041200090004000402010802010852808080400402011000048000820001208020000800340b8b0201000090000400020010a400480420100480000211057881012e2260042006010108108400c20000120280110580000181100280001108004006a0008188284004104050006200e1000000040440220000040200008800008802400008080200005014500000a0160000700590a040200008008041820809000002422000001200800100284880008310612000000440014080680044802000028000100009880a4000040001000100128008008808840010880044020220080000009202203001002000200600540440400008002040001000000000010a002001005009000084104400a00030000850082102104406900400001005020101000404046118100208c408002000000004880000000500005001000021000010008108800441800000300000000000100460460002001000000200c2044048110000000000000001900400000701112a00004403000008001040040b030002000000a00c80e6220000000800410801203000000110100085040000040401800090023180434000400390080062009054800030480280800000000012808208020816003000100002030100000441010100000080030010090100800000088881041002000020000022008004014b00a0100441060009240401800800021102400208004020028000012b001842000800002042002640168800000000010010044006014020048000003501000080300030001010000080010002000410002000000091210818208021000a11800c2060428418011000102801008400600600520002220015004008044100001048200022001000000128000010000000a00000900000102010000810c00000024418044200400801002000002508000600021001c010004014242c400210202015004240002110000000010000000004040b200008010000840020020004034080001804001200008210842002100002012a304010400081010020004800402140081024040020093040001000000c050420000400800806040000000000009200000000030126101801800204e008508020200400802082042100000000000000002000c03002000010000000008012001000003000008001c01004920004100088c304d0101200002044002000200780010001028082004400102009204a1000141084010418513c012040401082001410042004100006240641030420018000000000200c5a00180000400208a004010084001c240c020001000a2000004000500f008005240811401900484000042010200000002600804880280000000108410040800040040c0400a1800014092004981044402101190000b1c09008440800800008a80800000010000882048000010100080c298001204042070000000100114100410040420020080340310000500400012480101018008818820210020800008210094008280200850040004a0040008c20426000000000402000202001004020820180008100200000000002010200000800010001910400000000110025a060100100000040000002801000444060000000c2064006004000420020280000000262422000020130000828801140048122a00620041100022200020000000410414a20000008048a20100002008000001000000808200210008240044020000440004004c10405830011010ac0002103202c4c2118000200028092005011021002300008000a10308080198000401002224080100841241811880005000002002044000000000200141b00020400080028130000026000024000002002008180040104430010000050003180040004041000020002008000400448810020080220a06ac100a201004308040070004000000011204800008010000090521a0000002421000041080401100400008020240800000088000102810100242040843000080284010411080900012204800240a000000248080020a02004800200107421800000021a01824288262002204088400006400000040004004702000c10a0001004010a0020000082021201000102408203102021480000002418484000102000010000804040024680005c00100840004800010050004092040408840280408010089040029000228000480301010c000c32600825a600040002c000020001a0400080040820c420030010010020000880210000200822500000188800008804c010404000000000c0010004140800801040200121000498400030400000200001001000040020000204001002080304120804000040040048000010014000000000a0000051420000000004000a0110008060101041020000800208000840400002180008010000029041060000005000180108010000020000800001022004201801090200900111012000002021018060000400260464008000280920000804020040444c0001a30040006000200000000020622080200840081180800040010003088900001004a0020048404041102009800840a000000400003008000215000140000400a40042000140080105000000010021001102188000020009030440002000100080902010000010000880004200023801000800040002020020080420022c004024000010411400002000003110c0806011000000110680208800020080102802104400020100008c2400001240200020800008802000022241ba080044000001240814c04000200000280030040004001000000008002250080040000000000010000007028000000820400080200050080300180000050422001800004000001e60080000421004110000022280c808400100005800800c041400c4080a00100680000420920011000003012010000085000008099093408010401080d00000011100204600108300080080100408408641900401200a460240840000000200002004004000112403000000e00001008010068500180020000004200001600004810000080124000400000000088225000a800028093100400800030060110000041010050000820008088080400400000180000010020080000001000000004000220000080001104500408000280012008500000000804000000040011400004101010000a010000001200840601ac1000000200020430400000018005080040d00118000080100000100401a0a080001100004400000000010c2000000000880602a080009080c00000210800060000140000080418220042080080100400420420250810024802210002003100000010c000100a0004000014008112000401802081000300500044000050802000102000000420308004000002205100050080010022002028041004200014500240010000002024910448000000200008004880000610004008004002201000a04082200000200100c10080000200003000800c0440022000214204c540100000000010812020000280000208320401002080000000000091008400010021008801000906200020400020801004400200804100c0000001000000a04011000180040804200010c08010000500d0200000a004004000020000000044824080000082420a00200840100000008110004010081b0888000c20000080882041000000200440000100800482040020100030448000401000003380000180400221000000000506010200a04200000081500400001202080403030000000808802020000120c1028220000440000220200818004020081080024414254c080400420001812001c00000300200100408000000480948004000401800022400800000100240000c540020a08d04460802031802201000080000893040400260108208866010000001a622004a0080508200004000201040800802104a042000000408b0450320080218002010200008804400900000940301420008100000005008a040226002011a48000601000040810240310030000800000c83001000000b0c384000000010004180000000210109b040000000000a0180000800124060002000000c80011508120480080080000018204232000081400960080280191000400334880260001800181244210200060550100020900094080021a00803a422020001800008402000024400864800040080001022404100050420401000000206940b01100040400a24d010040002002900806000010110a0000000200004000ad00000100000023121004002102402080c0004001081000b14009020080000400000100008090000200404a2000800048000f4720020030210010042000044d002022004880302001400000c010000800008482000012408040020002481208000202800480800080002280000000030408000a00880810100080604008200000060000004800084002220000990020020000000000010000060c0042202108008420004003000180001400000080002200000002502002002a044200400002400018045b2008000046010000304080c1460000007024200802201a02440020181184002280010408a30410001200000040240140080009020100528006004001000022048400000100100200080400020440818000840484120000810cb00200840800060100100400606205c280000010100c00220240003004000401040060c10408c00842202000000420000008000100301022000002500000400024080200400c0040000010340004400010860000001900018004e20740000000010000201000480020081000420400200008004c20102200000040b41000000002020002408180403818109080800000000000000002100105600006410010a200400020100000680014400000000028003040c8000060000800000000000008008000a40a4d0808fc0480000000040608210010050a04000020009d00d0120094060800280001000100420088000004080000000010000830000008018008cc102001016081000008400c0230000001000000050040c00000100000080000045000854630004001204080000c40400880020802080044000210402000010000201220080148010012010020100001000000a100090000c0000940000800214069401
private def highMask : ℕ := 0x0

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (944242688+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (944242688+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 458521 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(944242688+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (944242688+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 944242688 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
