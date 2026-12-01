import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x30040000141000000012004b104082000502a004100000b000004200c83069004c02020040080400900804010a004064400008502000000018406088440100000818000230008044045002100090140240000820a810048320860c0006410a004102400230200010c0200000000008c32c410032c0d030001001004112540a0119200404801004241160c00022880108000400421000806025040000818049a3002000202918200002050c000000024080000002058068000220000820084000100a00050260001122002040132014200280901000811000020041040410010000000002904282008820450210c201008c0000200000a008004000010004400100000004820000020090400001003108000105400000400a000004440a2448024010000200800221040100002310208000000888040114d0880060124080862802006109004002020a0100300428a0045280001400200110040048000026200202762400c004802000940940048080120000408025000000084904001c00c0040000000290405028802803182010042200204400804620010c4004a0208800000283009700a24aa020017108040000600c8002210010008008000000040041000004340634088008092c650000000041803000220000012200c280c800020000000006004002000000400010004000000042100002000200000000c8000041000800004021080800000801080020800800102800008804782100920000050000800180012414009010041101000000018810220920800058000001408400640001ac4402100000080100240120000240088000601144820000206080060004020000200808880008a60c000642002000084501442000404600024080051003002480200140690040480c04000004410040004400400008803288810500ad02c002600180a80002448012014222003200840002201020c80804084000982400010c1340000000000200420802050800000002402a0002409084000810001000044810000b000804000300c010c020000300000000b0608e400026000008399240002a28809a000a208a100400104d80208108800414045012000c804e00010300112400b209004004000200006040a000008088000021138000020208300004004100028c2004040204c0060000410400100108024053104001104002200000200400280080000240060100000228c200010831808080201800008000000460020040808000100000202000000c00aa200008248000000a004c010440030000000221000402010400000840000040680000818019c6d10040000000408010406600041040042200800400220111844882000000004508800004200120081080010010410a0400a000809404105000000401400040000000282010208004100011081584404400040018610000040011082002098210900000c00020c001c880001000a008042e010024c01124001200000500000040830400c100490000290140d020100400208020080004403a0220230088000410001000000120400000000064014800088040082010018000891400a14240400210c1844ca00010040100220000a2c05110400103008040400401401004880440001008004024104048811080000100100680200000000801200202408024a00500003b000000800001120e802840a080040000e02000900400670640022441104009480588004481200800420c80001180004022000000504022008004300a00009022a100c4800008200e00504010100900100400050b900080088000010000020000000808804030006000044020200180201800000010010802002040900104400000000002001001188600410200a0080000002801210038020800240000200441040100088000010800c024008004085004018410c600a000000080000841a2901020008a05000022003050004011012420e120400200990001003002018040100121000251844c800802064c2040200090108081044100004080401a2900a000403102080000800040420000001001001988082440420010000044027010000c002118008000100c30080110104000048018010451000003108802000301408580405040010840080014012048c002000208100020401000840000660220110000000800010080018401100008040060280a084000480221000004028008041000000409180810a10200008c8000000000060020100088b21184040000c08013000800206e08200000544200110048002000014114080100050c0004122008010013800210080000201000f020800004400000100048020500116010a00400000100442802000001010004060002004840000200400008c100000000000040108100282000816601120820c204000404890080800100c123001401001800004022000280002100009000810400910004900221100100208c0082108210c08320100118880440008000108000602000a20044088800000224044d00940880004409510010680030200423044064000000800090400500010080240000000a0086402100a008124420200a100002400100a04802120181080022028214201020c014193048003000002101000c0208004082000502602022100010000211204100400020010801180000080100e000008000008220a0024002a00702601201008000860482020008020131000250010c0001000814024a000040001000002000120c0403100884090409001040080420000002984090400000028004000006209004850400010840000881100982486440020000205800020800a200804a80200000600400300000148010000202000440040c1008050404c3000018800118230c200200a00000000120300002008802000c120291004000d400100000000401000008408240200098400002001106005004000a200000040000209820188c8022001040400600000602040000020000000002000015000000500000a0000010c010012080214014001802800000000884200a2000002180004201039190000440080102040450018800800820002001000010000200002000860000206000026001800000000401040000080000000100000000001020182094304010088002014134100000c124208800104100001a2100000a00031003000800004000000888620010050001040103089019010202280808040101600000008010001060042102803202041001840120101114000c0000060050041221208248200000401400000400010000100008030890040802100408801400020101024000241180210001008320001804000080013128000100b9400000820402008000000b3004501428802024000000010648100060000878030084804000000000a04c0044108800a00004c024200000000000000a200223400443014502408081040000020005023020c41100088240082300004000a102400300180448400115800001000214000080000640000000080409805181220440d600002a0184000180001400240010000a00080841000a00000041100080980408120c103104000800400841102400101000410600008b880c00442000a000440002070206120000020306000884e01340400010211018880841020040190114000000640010012000200000040020221a0004800200000008c02000028001024000202c000808800200010c00983080000080044000420010040c4040300000000045a02419800000100200000025000400040081002012000001121800024982008800001020440862110000080004410000000001002000098400100000018001020080104180409600008008044000000103844000600000094022003104124814010000480800c8820120048800000100000540000220100400800000080500100208220001000420c010400000c402000090808006408500448e00001021098440010120012808c8406000100005000000060488802090181111010120400182014800194000886820610200080200004021100c00400481800000801001c008440000008010010000020003120380000000801000400409002000080110e120000804004260021900040009000000228010000000c800c000008aa18062010042c200408010808144c8004a00802058002200028600400c1000042000000200058840c02001000c0000024011008014004814800000080000010920008010100000c40100c20204000044860000020010006661100040400080008200500069100140000088222400088004080101083804400020220000020101810009000001008000980089082304004200102008000810006801000000440110800080009000000008c0064200080200122010040800c03008004880000010834810411c0620000800020020100410002084802000000e20000018030082140100000008000000090084020000000214080e4080003004500883040108001002200000018a0240100000620001000018850080451140000000608c112000a024008040007220800b8000080808000880a01800000001810c170ca00401c0200cd10008800c200810c0000100260050114880005042020000e8040100103400802008000000120201400008400854210018801102054200188000622000050060040a0000011444612006000200c04000110001803201000406280e80080010000000108102000020222010e00000001100384044281112000044000c11100880120550220011000004021900045010000021009800012104092004008040805804882002010000200640100090060000a0200003000030200204040044840050040001a10100280140a1002086140000804600010c020c080208e00400421e00802040200411104810020090009001000000008204e802003040a02020020119880082200081000000000400601000000200040004000c0000201018400028220002041000200004144b00400a008c080200021180e000000008140080000001410008804622010180848000028090044c21001000200142a0880300028042000008080008680020800088000240510800000001000030480006000813080025012200808108002300881082040044111000022032094001c00c480021080c00021040090a421240041304220460020240002804106020000b44a100001c0cc20080003150900000110300000048066001880808512100900000840000100602000000028800c0080204402048100011041080806000810200008200610020081020094208000804401200000000400940000000001014004264220200101400c80803020000100000012008020c00401080000181000822010800004040000000008090f000040000001f2c0080006400008000080080820008001024608208040020400000400e00040030081005008021000a0400000000048004e0201003840600181018098000002000001001002000000c080008c42e024900012010000000490480000008022050100a00a002000000200a04420a200000000810801201c420401001480824415140180120034000a1000604004440020832044821001110400922c8c110080484414a14098000040213061480000080400080000a104100500c0004103001034024010218800880080831012c2009100344080e65005600120480004012025110022002000180040100200100948260047004040c002102000004808408400a0000002120048000c614010000019005000801140544200008000000000001020080002000800c0004000022100a0881026200020000021010260180006000a008100580302048010c8002000006004484021200180802130300b00404040041040003042090008800208001020880843002009110881800c20800010a0220028000014042620000000c0404040002201304080000340a482210000000081200009210088000000c418023000020801804000008389100100020080000023404110020006404a0008020410a0003002c40090d6103011001c8008800022008004012810008c0001008005012020010021104002304008148c088000100400c10021221021a4049003210800080081208670c948062321000800a00720012004094000180040812040a0020c40c24800a01002000403270014401220060042840000400208109020808001181200418000280408020418000804084200100101014000081002044020020220000800400130c441030000401010404000011410000a00200300380800171520021080002006000008c240400804023012880100100000b00000384000004000082c40002080202990300001000100201200004c0800440140000184002404801020a01000000000000000000000008000240900009004201070482a0440305420020c40026008820380004604110880000001240001210a10201000000124040010041008409000010800c02000200004480440100010100a000004010090025200802a0420100300044185040004012002c0c8208408202a00099d04800802440120181240001924800050c00201132004010080100000220040c114040048800003916801002480a00100080c4038408000048c05020002500008054004000052020000820004d200880100808200010040080000000100a22008100400800c52000680200180900001004000002102000041420410021004003080264180105024208080008020400350804400010000882040044000000100c00080041080002000204a0801800404000180180000802014080003003008802082800001000080340132190000060020440000000002808706880430000000882001016008096c1a4010811000c202039401023a4040001100020000800010804046024008000800220300900800022480019880ca00420000812022041800080084600011000800000005001200200000001000800004000000408440030401400000011008000402200b0491200a0410000004940202100000040c24a000030040000001344410808c002206102c0026002000009c04450e040100844c200208c100002502002288501401100a0c080500200000030080014010080400000411001020044000200004750043080840c810120087a088a0000200600c804810600008c0200012088030004c00000000081400050c14810841841008100a0160010000010000112200800000430089802025000064112048040000204001040008208c1840c00800000004000000001400090140204018002008430081082e200000088203000000200000000ec000090a0100211000000c400042600504020000100000806000022060800400120e0008200800620241000020000840000020400901c38000c00840200008400040010048000800102000920001040008400082040080601000010008801200006000219104400400020000060020004048000280810008c204000001081908040240a800100000010200080804000660082808000028200482084048000060044018200180040002000000a201002500400a000001000400000400000000000082110204020c088000012210020005000210a00e00060009000d8250100209822060a0000018044c280000000a0144005008000000810012000000092168009000808ac000100040005012114014042100008100000001011001000000204200005030a0224000804001a00001300002080000004000008030c00c800000002802044105200000800ac02018801600010060104008600580420c108088020401000208000402a001001188212181000100100020101040024802040402000060881004082280100800800000180422114000820008900001845080040400014210036000208080200003104000000010000822009002009940400200811200810200ab004800800000000040020090000414404810085005000400000220b1104400400001204e01821028002881064804004300001000c0e04090810020084690802010000400410c004c0012201108088012200224098800c1040240020005005840408008184000205401000094008094200006450130000814044000882900400300a1000004202200000840a5040000002402a80500801000940028010001008050008040a04091018c80d048002080400900924180890900010410401000400883004084028000204010119060011911080420400000001088880083010018002082100040022481801098c0000020430082000404201000600000000000040000021000100200001011184490110010860090040000040000208432200000800224082002c0b0000182084004201020402008444c0008c0080081010280000300400000008024000010080000c4244022ac20c800040a0088088000000813100000800000000000000106020102224009408100400aa2040080080040000070000034000020802f0208020108060840001015000102043801842a00000104080002010050000060814000120100c00c30020180402016906818809402400080041600022020000040040030000002000300000410001231000181800040011001210c0480000100800000803810004000000000800020210160083040304020000408810908004000000000206000000c6800200102098040022a01010000080008006002002000120800062000004030056050015d010020981008000000c00602100000020040000000000100000000000a502401080c0010002000004038001000208000280208100011020041800000000000020410001823004100408840048018000a2208140218000200000000000088001428040c002000002000861000101080100601100480000100010010200056000020000000100000089000020020000008443201000000100c0102000000044031244000088040200000000002020020804a20a0301810800a08002000004080002002500c400010000500000040004000088004003313060002010104b0001e02a0008110000a0004004000010623282244000040400048044008004849000c020404016001000000720011004c80201e8104402a0010880488004400003200800401000000020c1012800000104080000000a0024002088114000a13000020009640008002818028808432c020008002089806090000000000820c2008121008821000420884000005060010c0400882000000540101000441002020000181926002900001a200810220a004781000000080104404000300980040402043a02009120c00c00020000200080091000600101810089802201181010402611200401201421002083004810028010004840608200000000c01000400840003000000004000c4011082004100c01800002410001080100c000040080008088200020011901400002400804003040000260000200002000100200010128000084020000200000415c2040000100500028001000220400004001080c0000000000440100200b420804020809001000400980200180408a00508c004400220814041112884012a44022000000004000401000002010a000000000460828000002200014495000c00000042008001448018220080a0404140100400081000023011004480200080200c0424010400000022c202010000002040801020c0a18814200800100040340108e00000100890005820005101008d0000004040200240010311010c0092200001000022048000401142001100010420480a2011100c8260080008040628041200a00044280140140000000220020140018404012010430020200800480900110180404800400a0040000008210a0a04444400020100a4026018020048420041002040010100200e0908810000008404d000408201208820020212010020008800010044c8004680100c042000158a08e0c8098221010001010000800088880042000000080080180000210400230080000820c0ac0831051000830205009006010240808006500700024008024858008000a2880030300020082201182040000664120400a06041006081040010340211006801002088008002200010409804c600000004000001000000200800000000000f400801046a0500120120208800a290201080200080000104000028018260180040048000100e08800021020404904880024010800044020804a0008040003020810044011108800020811001200b001460862408100100200098000008000011210000008000200010004000020825144012000400880002148204054004010020020088400000004800215000001e801080004908040094310b2000800882044100000500611350840000003066a0c10019830001011080b806002000204022180008120004500a0300048032010820f110088000005a0822022001101006204601260060002009000880000000800010028080000009020380200880c0048024800040411000020084c0500002041800041602000040280688e1a82100004500a00c107600c200414008c42400812000482c001004000840140080130801000020090008000201100c009000c840600001400000181900080040002b0040480000001500040601000082004000004030c0880000894021110000c210000420800000ca000001a000301400c104000422000a0468100408060013c24018000002405200000000e01a10c0080010400240a000000c00000028015002800400904401090080100000204200200480820030008009006020100200020820020040088402100a02106000821100020000108010820048000024000000102000000090200c04200004204110422009248c12000000080300020000820200020001011600c0a0008504000e043004000000000420000000008000000100000014000088012000004001000288020100002049200089062401000000420000400c00e000320002440400080022a240012001000008102a10008001020041004080020010501418613344028000001008408800080226000102004024850000010000806104000400000320012008042420000000800200011085480420201102080000211110000002400000504348000400180080080001452040020411600008001000040040018040200010010440440000000240501100000045820220000000b22400122100800400100140048001400c000060814020010004880050200810020088000070848840002400004000000400200900000a001f010001000a0110c0402000e020108800002210380802000802004008102000000050022001000000588010068090230020200000002100401000001080000000080000000126410000006000700000010000020080040841000000000000000481000000004000300400008424001006006004001020401000813000c0002a103048000000801000004000000021080000823801020004040000200100940820040101000085000008010000012149020000080100016008030082001802902050610a0000a4000640000044440080000008044010400a010040000009000082a010000040280214010404000c5018408008a04000200040440000004102a000008000004018021020001200000080000000a02060025804010000200840004200a0400018211042401000928004409248208c000008728002409022000010001020008028c00206483620000822081014000444a000a0001018200400280000402010040400000001000080020004802004000b1000026088084010010018804800060182200280000000000801206004408100480000000120812040000000048004080209005044060020000480000021100c580a0080001a00200a0201008080004000000400203202000002064480000802400021100001000100040000110004008021441004040604000900c000a801204400020402001000000001100100000009800c100400840007040000000000002010400022284080080100210010098400480000120044000200498050001400012000204800a008000001000202110080000104018400440020101000881110200000830250b0080008804801210000881400024080102202002003240020010008204110200020090400a0003a001000402200a081040021600c00e8044000c020000a582408610000440800000801081000418001a02604002340010318281210081429c0220100000009240000080004800410280005c0120182404100000400001000180000210e08080020800044400002280008000800000a00006000020140008400002002c805a08040010081100044020001008000220800004408000501020c00820200020902008940220881080c03c001100480006400315000400224004900021120000104000001830000000000000020100044804200800843026502204100148608020810101802004098150400000100008080041100a01040000030800140404801480a008000a100020014000224402000004004210910014060063240880402004480108201b00050820444020002006001008008040000800112021102000000014080048000202a00011800000042104002020128000000c074008000024064000500180c8c4810200114d02100000400002000800508000000004400800080004200100408860012071a000004a0008000a00200030000088200810040200430000280c8020000400001000000000800204d8840110000c880010011000040c9000000100448500000810008000003008008302c0023011040104340000800800470062000040002000100010410011b080040a02000300914804441030000040010104000080922600000241c0220200098200c4016000200018000010480800016402000180a004800301c1000120018005020800c11000000080088100100044000000000202189001210250208240200180000040000000000801000441a1040224014221084000080000800a0022000001404002221080080642012104002004840b2101100114014000008468220010001022200d00040000600402100000000002010081000000040003900004090100800004002000200000340c10004800401904604180450202010410041000460000120100000810000040020000102200c0002810000081408002000014202400400020880200200b0801122482204000000000120c80000002001008200180006022000000441080c1800002102080100c00020800020009040002000313a14200c00004c040900000089810200104000080000022000004004054601a00410004018080008008022002200800070200000440a841200208800610204400000008a02900005104030410200007402040400080200000405000044000800204088180010048000040000010090000440401021884100300340c080240301404000010026015000004003010200040024052008410200a1920000164000240184084020008091100004a0002020040040100008808800280001c4000004430004002820003005900000000204034018041006002808008c000084000000c00060c204011440000300400200004000004280020088800291804019000408402002024020040100110c00440024000000000420068300000604006280000004020210800800141042800404104000028000040800400100100721000800000000003180000000019c4000842410300410000000000c8100004204028008000004400008908c000080000a8420202181000004926200200010043100108008000a1008100408400400000001802028002080208111800040000c01040080100000008010020802000002040354808000202000800041090010540000414280410004228000080000080011800090400108140100480150000042c400004000204480020020908610600031002040008290440340000044013008800400330200900420043520000004102000010210000102041218882010200082402c145001012000602000482418020000060211000000000204c0c000400100a09400014400000288020002020000820000002801100d00c00000000040210000018000100900a01004010500000000440000030088101040504008820210000602080082200488240c0100410800080000c88026010040017208200a1020030a002082050000000a0d048020002042a808600040225002000600800a9880000000020200020100100043000000880000004000000002000883500000502001020c00440040110110a404240018100008b000000000030a02200082020040000000008801040390010002440003200000c00020400008008028012000088444800200186480810641000400002890101088400001040c010005042000840840a00100000810000a2000400000021040124200400102000208842200840048080140040910000020200c3084081204000000802000502008208080012001904c4000080001000000200400002080c000000400700000040000041000c8081090820800020081000002020011000e00c0090010008004801008002400000109004480000000102411214a00806820000000000802308000410010401002420080600880009c0800308001002633008002402501500100500100011c8800c10004000c214030000028c0202006010004020080204881404014084808048840110401201080200340000a62c448080000200a011480000c020049010e0000114000402c018011020042000004000c00208022000020004004004004020044802024501080400008a10018000001042021000002403340000400000120000204002090098410840002001000184400000090000000809801400406100000000c805c00400204000001000080018400000008000011004200500a8224080a02081820000000e0000330044010204c000400000100406001101000020a0012000000010041500180802060010000000008010010000000c90204004000040010c200050f0001000020000a0100000044004004810001120c000000000800882c001000402280080800410060010000520826101408200600502a00000c0400000082c070020001000004000200014800000060c2008084100210320c00400000000103010400220a020000080010820080026000120080000c8100081000000420810700842240300a08c004120100891828008000191004903001900088c0020004118100000a212014040400002900844000404000138011068021100004002100708c0108842101118000da20000004001ac08804ce0040a100001081400002200000a801006000c101080400020010042050004086040200840142492024044c035800464000401308090d00001040040470280203010200c101210010101000400802848000488120010010824000009408220008800008000381004518008010000289487802000202200d004400008180060000054c10000002000012000810006022c0001004001000000008804201200a0000201086200200411200008e420080400480c02040040c2030060006108184540c009002218404200020110028000200002014000a00020800002003000000408220003001000004083304500200880c00010200022220000008040002800080900080020000000040020000000200108401014003020002000040000202000008a08001801080000040032800026c00000408002806000101000008400100000404000900008080a000090008801042e00001008908081400104004666380900400400430c0304004040100098040009430100000004300420080202883001b9b211024400330000050001104922400200010010040000100002220000700020042000a00002000000000c008806800005800000800a0100060030a6a0804008010c01800800100011022000040010204300540215000850001c804000800017a4001a50000801004002002800a900600980101900800800002001800140005010800480000200000020010400100490618030042200201d160810010612b20000488880005100031100030210c200010041000814000040206090500020202000040030108001000008000404200000000480228010000040008080101004510410000000040040a0000001400c02a010040000001000041080602b00018100020060009240300000088000440221830480080000800001060402000000c000210010000000040203020000002009004100000002c0300088008040000000000401008400140400220400006880040400000002400006011502084100200000008020830001046804090000400420030001010040200b10000100820100404100000a2111010140000a0080004088cc0106001006080200008b1040086808000201800640020880140040124128200800020391a0c9020000102004000048200c120050801248010020000040110011000128400000040081024210008420004180804004000100108140400014000204380200000800c020000020020800603100000000022000000148261148084000400504010801020002800580204040201020400202082080088004a00340100000121051800008002102080400002410080200000400002402048208006081044400010000202001040212008004000a30000028000446414104800400000188010022810101020080a000000048020010021000104200000018000108200010000d0100900006405122000002900000400000a00240000080100c81000200040802004802000380c0100221006000820401042c0000008218009000880303c000000800006880040000000020000008040042a9090010200040000080104000420000000540020100610000000000050030012480000000004b1000280204018019000062080100800000420080008001045100000800000110000000840420080540800200020000300000000002100000320401008800c508804090090066800010008800010e0000204200100800c816000c02008440800000980020000040190090008004001018000004400200201440300010002c0042001002001604480204089048000010001008800880068c01842400128049200000000203004040a040000249800400108c0062060002000000480000100100192101e014280026400004005008a00001800400a10004210000040806012040044102204008004001400000a0020088010000c0000000820819880043000000124000401000000082281104010004000004012a008000401121005080000108108000400040040020000024b08204c00021014020000000100050040480000001048010201101201800040100008002803004010008001210220002004000042400812242b20040806800020000000c4311102100008000001000e2200000010211401c200006800969044081200400200400000010041110000000004001400c00800100080100000080820022010800a020c9200400800020012000004008100010504406000021040008400008394008a48002091000008000500000c801c03000a001026023400e00008004101010160020005708081106009c22c10040009060010244025004400008100081c2000022400020000a200610860401000c020801108101006201221400060800000880408044001010020804104004e80000361030c410c4842106000200810c02c000400000001004880015080322290400004000000804006c08300130600062020000042080240400109800000110800044000280008408b2200400501000200038850c4060000000882b000823009004200000102502014640c0200080001880204010000033240000000000400a0004400081010100005c0020000802024010008100000802601000c001001002000800000200800064004024510120050204003420000020202014920000840054801014880021018841044024400002004002080042000000000280008000028060090040103020108144e00282220008810400901080000000800000000104041280200900200302000000015102400048000020010c404820000b200000220001000888000110a041008a0004000004100080200048c100418520cc0000080010200900000005020301000040016004102100000001092480006021010c00200800020182141021000090204002780404000000410024210a00805104141040801000d100498000010a880804209830000000800000400280000004000a1488852040021891000020030000001000014442001802401008400040a4430003001100701000008c0006220800930800c00000800a809080400a2058020041008080002000240118600c0040404004200084111000080000034006000e0001200000080380400000000661020894001100801100011045130004002108400418001100400042980010080000002050040000000d001080007012300008840001009080140008000010258b000000020022000012000028080302018110c0000202000009800654080100904081a0490407000880900002021840010000908004000084004400710001040480400a10800048000800221003000a140100a00200000301100a08002021090010004000010810020473a0010801a00023082000420010004081024e010002000006030100101484084200a0004000040024100a042030009800401802001000010004880000400060802a00088008080420006000000441000090400011000010000901088000000400001201858d0162000000000004801000002002048202189000044000001000c808000180105100002001480880204220088000221410c00d00000102000100480020808000080045107308008200000408010801000020004026200400080040160800280100008000302880002200280000010800001a208a004018400811804902800105400704641a1080020240a1000400000808005100400810000801280300001000800484020000819001080000000000000000022000088008800000014404016400330a120109003810080040078010045008104100008002a000001008100802200700200102004400002002ec40010000a41003840800044402609910020000000022004328011401408000a0320890440480000ca10840001001002a010a0090001510a00210208180001008010000400c000002a10880000000200000818600020240080424209100800115801000c0008020020000320400002100c028105000200100800400004010020140234000000005240500c02000004100818000201800002244019042034c0006042011258012660400469900050001900188a0084042090880188000300000c02000420800008400221100001011024040018004c04b5018120001100012830026024000000084004010000010250a0008000a0c600200001000021040102890015601121010020000000001040000002000800518008024002600000202900000000400112010000040002491000000020001100c0a100000101004005421008c040414800801a0c404000400040e0004010002002204200000a0000010002025a002034008002940022080000100080210000014000000010001000004010000852000010008412400312020041045600100802102a1200002081004400052400220990204000000040206210084400840200000904084000090000219c0000000000308200190010100000200015041442202a002881043c010080000c0a400080888048000200a000000004021408084100100029108000400020e0a0002c81120010040000320018058310402090888a3860018081218c62002808940842400e0820000020800040043a0010001000024002850081000110c20138100003400020242010404302028005c00802400228000a0400000002000200001800f4004021010000c02000010604004400200020040000200007180000002a80010080040000000480004080400810400010085000401212000124000204000028080204800000520c0000000011008840000040000102000300000000047d0200000000004800021440042000047060402209040400202000000610405028015400000000040010208501000108003000007010018800a10a0200080200c000000108088000430002001006081200400400208b240a000240400400220800440001084400000000291a809a10002802102400600101200482210002002040010225419000001001851200000404302080490000060403000002800311c0000004092800008410401200808100000200180080100021080010206180108a808400000200000080300020080000024101008008212000001c000027050940ae00002100002040c0206012010108040a0240208208000010000801c82080080140000442108004054128008100008488001004001001003100400010000200811808000209206000200401130410104002484402100484000001010041440412000000045091001000401b1102084000820400201082a024125000a04100840002880a211001010085800604000418000080040085a040041209090008000401200000008020004000008400400811401459221000040084804100001045040804000004082a000100008000001225100010000040802200090030188440800608082500800040130880001080000100021c012808000c00400441600400000028a20000100842000080000d00000020020480080000580080410004010024621200008000000000c04048200010105090004000800601140b800820000883200a10200000818142800819018005c0240c80014004002009000100820011f041002200031000000480000201010000810102845402100890004800804180040090002200040042c4260000090000800391082a158210880010000000000240800400038068100001002000819000c0002200028440140010142084820c000000010c0840880008004000200002108800000100100440020834412080000500011c00020001208220001000200000006000000040000828102001300210024040070880104000004108002010604020040200150d244c00000001400206218011690000828000408081010020c1000008e00000020c2008000000011001c90a040200040852003110400000680240090800400100d005000080094048000000a01000910020041340830000022004080004002440208440000091000084240033024030484124000000c80200408240410040000820008268002000200810000022122001000400028482208c0620100026000100d0022000010101111810a0484000810822000044802080888049000008001240023001004884000000800000e6106204004a0008020000000080004001300480004100022c000c80310910820018c200112800020052000000802003000a828011000041800642020688180400140000028006020010000010400106020810044000020200000402000000000000088280090609020014008c02282402200008a0000024908000000000100800c140020801000084180220000242d340220000060160000005080104400200004100000408404404232008018000320000031288100020048108240008420080000118400200208104400041030120a1004451000400200000000508045000000318000000040030881000a001020c0324203009409040880300000080000104100000022880003982800ca000000404208d000000208020810888004a0000130009071400040000064a1000080004080200006004480000a000000510540c18a41026040220002000018000586405d8014041000900000202200001000810000401a60900480020a0000000040400000800012850018048080112200188210400000c3084104010010201000801000502c00a1001000202848242000200000048120084000a0002000080400300189000011860001004004024090000881800483020800148010220000041000000000048011000220000030200000101000c06200000008800001202000100084808400000200202120900400201204480110041000080000100000808b20000000020868100000020010202020002040088881300240000000030002048100200800200a020062024820100080020808004100000020108105040008041000000202020000001021484000006010800001a004c40003980200000100000004020301001808100000201c080a000000004000500100011e0004440000220200048000001400000400080020010020040000411000000206c00200001400b00008002220f800440080408200001000800800180200802600100080000000028001000a81222280002000020020018000080820001062020800010020804008018088008048000410008004802000044040201000028000050c0320581000000000960080008000300200020000004a4028640010018000480000044100080a002101000c030200300100020101280c100480014052904000804808201002a04002244002600010050122840040008140410000002b00500000200108800041400210402000906202000080080900060000840082100030200000e00020822a049c0104000000848000000008120000018180001140000082202c3022200444000204805130400020820000000600080002000440438004012080220408014000004201000bd000000021800044080600000180400a000000000020080000800488008000988410000c00002901980402102300040080109080804402601000202014000112190804010cc80000208020420110000826005000000000001020008840200200c0660a084c00102808c00000000021120004020001a0001480021004041244820000004006408010003262020c0010000000400006000102108020188208002052041000c22020000381c830800100b8000000000815404c0042002100000060002180000000281000b0060100001c000018004002008058004802400800ca00010209000000680504005402004000003800a0c0002002041412001021010402301222200430040210481840000001008200010020030080000000a0580110040069280000800400010020021410501000080440470000c0008202928210402840006000009080000002001a28802000001904480100840086001004822240c0400520120100010001505401200400611080a400040292203000444202310a0481180020050418100203802000480060811010002c020000001101000020000100e044040098111c1802210202004104000401891810008a0005000000000008304058104080040800304002200102220132041800000020000110008208040000007001c100084001000400008000400400480000040804502008002000200e0208040000030010c00010000000300002001030111208c4140000200810340890040000062000001800801882000122080300140010014441030048108040030408a000800400010040604200401206800024002002000800003808004400008010108488001330005012061000e0000044000418802000021008b88080054500200840400010002000200000000500c00122008000000084005800002c00810200140000802421a00800200021120080004a01450101000904100100000220040020009000a80000080600410000010000880044008000004a000000200008e0240310080000020001c1c004004410080842000203410082480020a100100481008910010c00c04082008000046210400020090604042020000000010408050400a604000001002000a76280808208012198808004000018000450200830400000004000001104808718800020000220000140018220302008000000882000408420816010000400002016908808440c10800040080000010100000000014009001100060141010804400028c10000020800008000a028000080884800500000910c08282440020460020206122880004400104180000002000110000408410c06001c204010000c000048062008026000122a000020100001220c000024800028080041420201020c00000005000250002200a00900840040200000008000000210808000441840040000400102001010041410000a005800014000410000002000820a00001300012008a100110010001000110180488202000002800200400040830080030012102008024401010000020c0020080040c828004090002040000510040a008e10000802081020040100012200002041820244000a00920085100200028410300081000004280402300000c00000020002000000000480000100404000a00000008a50000000011030000000900000001240a0004000090405840020a0040400c102100000009060010003000000020600c04440020008105010004010221a1220401200000008008000931008100000200000080ca00000800000522c000120180206040200090021c000090004800010004000040000000004c000028c000000020000a00810400902244014a08030040c00000125c803208000240400000000010389001100408320200208c001000d000454640041042001000400000802600c2000000041900120029421024820200040124480000810040002020111052400000220080888400a200f102000025400004018200804022081100002008010282840040204041008046302008104400200010800c001400011000054000200010410002871003c020000090800009804444100c000080011000004800a000002048440620002020041006000048082000e20408820a8840234014820800600c008000000800011800d902006810a4008004000009806a24000104002800023160028008200d81000001804000248500000000644020003004001000204100810200000640002428800022004c09006000000080302800000530000118040801000013608000003810000801008600008900400031000008a81002611824808a40000000000040000008280100200100000910102004000310042004000c22c100040281201000420400a028002010513980404883220400410001c000018820800c088200018200001010014a0400041000000004000008100000001000540102440000110001004220002201102400200028000010220881488003084008000808a5100088020205100002060000300800a00e80240080c00880710542000000600a025430040800260210880000200000110800044001011000000502010040d300601042001810040000080000c200004002000028400011140404000000098c882000008801a00101090804040024000150000400003000100000080208032420822013810020c402186008014800a002500200021001c8000000024000000400002004102008408900018000109034022000820104401012000084c010060881094200000230401a400000d00d040809550000001000060000444000080024d0050204871008000000004480500000060000000401200818041000240a0000012480028110080800000880020100980010030008001800021118008001001030041002040200128000000804880008001200100084c002000501908040001000001000103018080008000e001000088004a018400000040000400200490e2000080008010001a000801020000211028000340000a04020010c9230080500c4004004010010040000a0c64024203000018820c8200180440201100020940800240000408510644208200080100100008200000000a2284043020048101400004800040080000800000c000a0003000000001000c900818000040a0040002400a14200011000480120000100210040200080040809c14000000904002001000030009000040804040208003045d420804240002100a00364508000100080068084000028820400000001800002a8420210208002800206848020408594000010020021834048000204a022401008800441024004020080a000c000400100008010000020108002400284002000404844220ca08800020420041000004250304020c9146010004008004081210882400840a1001900de000000000402042883a000004800122000010400000210101c0004000280000400440040040040080018481044002404040490002000020400060809000200018000014a0080000068008811000408000008112042002000508010000900001404000202208f800000006001000c02282004010200640a10002c000046404041080004400a9060028011080200030400a0000182a4800200202800400400010008000440c810010020042308080104808000000840020000000000140810020110004400001010280800240100a8120046200100a10080008041101008006810106c4000040202101805006001010046882000008200c00000108240020200402092000080042121088808000300c044214000200a0806800804011000018000000110502014880298001010900102900102000001801455000000408008284cd080822240020a02080400004000010000806080000108004240a210020240100401000099202401004a9000008204010204c05400800800080200110000001000820841800a04012288004cc02000120008806000008180010010000211000003100400000000000a20100140204401218450150061040204c0a80d110080010226004000240084402000040c88301003020807044082008b82400c80002010840002000408408000030401400004000211020000e22000cb00810004020004608402016000009c0040220200018280003438c10064408004614004040020000004044700001004012081080000188040300a00020020032012800006000e1290143200800008810000a300491100040210a1004410082842000c0004400000200800090000800006802400020002002800200106010002400000108100002000203846600101040021080022004100208000c000044220003000086044400000010008004021c81000100800a20240004201960080000010620000c40040000110084080200200040000004840081000000200080900401000050012004000000418181c0000000000000300080804200004c0094008884804212880240280080c00000040840000208514000010640402006001008510098890a001300c1002003000008010440011020000022119160808028400244040004022001b160090040000320011722a008248000001000001000000120210004080141c032600422000002110400c09224002040a0a00041100800000002084008618010409000007042000400000708101000804024402840000106001600000490004200004852000021400800000400000200c06201080404841001210108101200c802402800000100004904004006010000012000018022000204403001c40012020021811808220000010208401001100100040000494010062400102831080000601809090020501080400201130200018008886003120080600200142410200000000090040000000010000104020200008006404000800000a02004008c0608000812001084080210101000040a20010010000002008004000000400201100090101704130020000093000000848400204c400c10a0120084000056c040080000a21801080018401080000c0046001081000080c0000022050080000210009111040041481a20c80080080020002128010800024080503008140500040020002808020003000002e00082008880480222800810400c61000040204ac444004000040800014180020442000800004020300274000092020010001104401200040000400020200008040000002c120060848a018000022020011010800800410000800200021008800400982000010000012410201000080480070140004000048940000000000100a2200068001000900050006c00004081800394008008020503c40a004040023701008002900019000000040005040002840102010422004200002100408000240500493004a0000400c02980440880004022080301208500a81821800084040100110012040007041048003200108a080000210824820400a800000149500802060830580000801001000c061800100802000200918021c000000000401000000154188044420020004000c8000028102400000801080005004c03100010400000c0c18008020000012010000081000088044012023000800800080000000001051023000002240138001800000000001982000200080c4c41b0342160c1901002000c1002401624004108000080001040001081400600a3040006022d08084001048a2241081200002c88100400020000100000420000021000040c1000212400031000d1088020c4410211000000100400800000220420000000020601000400c20000b000000000080200000200000000080140020010001248402228040085080338200000814a692000128420030800150800008310009840004680a0010000102090301200086000101008020804025004044806841048800200420020811884040000008045000202481811801000000000000001002100048880200031000484040000188100000020109100c514080000040836040081800002400b100000004629200010008008020008200004980401001002410124009880000400402084a020011200008400000000000000001210010002020000000004004a410000985a40000200080804101200002848800100020409004080900a00004000400220840200210020100802000000000000002960190000d60402010004004401d042c08004d020041003000d6080810414020902000800006400401800000400040000008024002011004802080200808600401010100200000100001200800144200081170001010081814000a220010809020008006080164c013040a00001c180100204404925201a00880000100008020000402008000004010051000510230902104180002012208402400000001128080850308201010000000022000000802040000400020214010082026080200100000004000320000000000010200200000000c0006a618204001900020000800140c06006400480280010000881002002210c2020c040000001000800010a01001840402000088006040010150000c802620a000020040852008a00b00805100a00420000003092400004026108008000e2220120200800020040000002000000000040000120131000040821209002922a000c05100820c00000082022101802000408800000401095002000110948812400020081000800100008080113021001004802c000000040100822019080000004080001003002004400000062060000024001000400013000c0200010000414222108040400841402408000840080090252448040010802080642401200000000208428c222000008014000008081206400401400222900800008145108000000400400000002044480000020408200100020889140804090001040110a882800480040000002094100c000080000081008400000a048040000061302001080400800400010040800088000008c2000000003106a000000001084ca000000009121500001008900042000210012010012860012018000816020a102004208c002000100000a2000085004d354080000c088000820419120204008200044502800900808cc00a0002884002110210000800000050040080302220008008000514510800800480211110440042000802030018042000000000001010a00008414b001a0008029030401004404200c0012400100000000288200c800400000040016400004400004030820c800440022004024004010001000006101040800008080008100004200010000040a0000040020040050000800201020001401000040000a010a8028000005200448802101110400010a00000028004000004002000000600010400010408000080040041800088200c001000810c05000400300400c007002400a0020000000108008c00820a02888400000180100040002c25810000002201004e000a004822080000000000a009020800a200001008802401800a800200401604c20000003340002080004010010b018040000018208041000a021000006000001288180004000010022880022289804402100204001000448102000028800c040030004224040410100006800800420420242100000181001024011800040022008a0090410011040904004080a101030402000490f000500400000a00822801a0080108000000200200000008040048040061811001008004410809a1448000480100018000081200012040400300000448041007080104000300400020000000001000880011300000000002082100042060000802000084401002008100804200010028080041004a00000040390201020000001040008980006088120040062080108006200800200100c000000080444000254000048000001810008400100006009020680261000000000004000208000050a0020010040002022000001612421a0020004008424010000000100000084c88030000200008260020048c20004a004c8a00508000030000c18054102001108004600200410a0880020000048c0220a041000100000110408062042000011000200000000400000000200040090004020200000c9040040000080400001000c01000002201204020c00000800040000000000000900010000000002d002200040459100184120480424012020a8000cb002008100200822000044400062010000010000000080008103000008080014224010000000080812009000050400600802401442200000009104000a1900024040000000008040144000000122400000000020001000080014450002008200000805020200021040180001012000201008007080400419000800204100708080200020410525000100000301410000020808008024090408004000d0042011084020404000400020080000000ca001000000900008800001324c000080101900a1301000004100002000044880190240008020c4001e0110012080040000081104420a00011824c09000880808009400806081c020010024092004c8204000300088028802000080540082400000001180000008000a200000200020468a021508000c000280020000820101202008c04401050c01840110000010008453005035800022001440000044100000080008000402002000200211120002104022390098208220040010009801060500241100400000208286082080810010890002a0002040a400100220020005831004044c0814440040000000001020800900001400000000880211110040a1001020000480488000448022004000000020406200501110082000a102002910004000004840018000019041008c8403500010008222008600000270201d2000000410111085400002100080004400000800000434026100000100a4080000100a068920088008001002000020022021503201412400001008c8c004000002000c018180008008020000022020600001101008840011b4203210000000010808058000016101400c006000408001882c0020110000200809009081040042300000200028200110098060020500800800000000000548000100090408004400080005042c2c0040100400900300000c0000006142048886000010000004000222128042950040001341080000380001090408040082000000002118222902800028004080000231024008205000000004800840800a018800000100000300040000000005020181800401800002810b00040000d4000080000022010c208c0000080104000000180280804c4804224000034082006080048089404200000c020444020c80040408000020008001018000000806242048100008000382931400c000014370840110004040300022523009910000180000020400000030040009800000201430a1080200000001020904400c00082000000020c09000406408000400500009300100230000000012040111088000000200000840410088800020018024092001002000001304940000100048000000240004800000110240040020040400040000400000001000044a020000080040920000201506020200100004008102018009102820002020100140081050860c00002000804004404080100000082800304100000012000000040900c0802004001000020008120090000000120082040000090098200300200000000102300000000220000a000400420a200000324900360010400008102412001000400408000000440100000404044010400124002001301020100000020104000244110021a0000008c29038008842024401900020c120800020209000000000c000000000c0000040000808102010a02081a25408100010180081044800004801280400000800d8100040008200012080008802004418300808048412060680040c060181000000000400200001000000048100000022d01000000000e030228100001000000100400000020041020008970008012800001000010402208000000009220050003201202400b02400000201440980024000003100008002400200a4118248080000000100000280b200004000408000c00c88000000000000040208004021a00589000840004028000620000c200020840804448000100002108401000400500200892060061040800044000000500280020001a32098004020010090000888220262000402061180188014108800010100800002000204d2080090000808000902000000000c20000000080000002202000830040010900210100000013080820004c004040020007008008000000200082000000220008400020408000000002001000a140000002401100080c2004102018420c00000000140000200000008024006082200980000000004040400181080000004002031000010860040049200000240a298ac000800000000810506008220808000831004084005100000100800001000200800000200201000060000005805800024000320a00031008810080106001000040061a0000070400c0006403104400200011000482002002090a1810001248804088100c90000008800688000000030680070022000100006001040000003200800080180000103040504020000800421401000144810804800000002c428105101080004404080210a400020108001820a0300090118040000000020000280001300a004804221041000403210018004140002080480006000008000004008214010000020022880008000180810404800201204200848840110001240410004100025014400020000004003004100004820e040301000400012400880004002000998802000000800140002002100400111000040080005004200400004202401000020100408105000010048022841020080400008a004802400400844160200000180000000000050000000000510100000040c0042040200380100080c804a002810048802400440108000801000100080929004083004002414190100c1041880009083000002003c200882800c008000008000000080000c000000000600029e0090060200603240041880020b440408008000240110008100005c200044004011121008800e01510000014800001000080204040220401024012002020010000008c0014806501102580082a200009230004001004080080410010008050000882040200100242b10008400100040000000100560011100202090100132200000010010044600080002080900000a2200002300000140002005080280120049004800001008842c03200040000100690990002004001410002000002000009022021000000008082020014000a000800800080804000208000684180040030004044000410008200c1020100000000000831501002008100204600200a3214182004200080b0208001301413000020620214010100000000808202200004008000900000820000061200014000000004100001000c20a0008000412025480000084008003008100000430000200004044008008011a8441020188400000200000a000020828010001802201204000420c00004008040486002410000002208004048102600310010040020000000004400400300000a0044106000006480000000004990042004000040a200000a800224404000008080006200103008840400200880000441500280082400808010004810000500000801440020000084884044088008052c48210860010000100000b10100130019000000000000624804040111020080054000088610102800201080802804000908000000810200003100000200000000800001080101104100004200420001020040640042000010400820000002604800480120004c00010228002048080040cb200002004012008404052000201848048240041000400218800060085000110010002610400010800006208008080040040001008140022940400081000000a280600a800402004400000400000901060400080010a01001400100004410e100004000f0100000489218800020001042882000200300810452002400804c08008400108008000400440008003010401c0000020000b80000000000100008c00100000820010401224810200001000100008800620001820382404022180004200016400001042401080001880280040115000840100000060406000001009c3248042470050c060020801008e004034011000512000818200800404802008080000004010200012022000200a00000444080000000004800008200209c1112000244000082101100002000882e00000004631088070040400001005400300208040001080580008c8020000104801a00000220020200c154000000811800013014101200400000202a0880400000c900002010024842e0008204001002810000c00000002240825410410641104400142090100009001000860000003100320181010020101000504000400000000410000040882402000050010605c0040000082000240132008000004c0400010040106009800c0c02440902000000000900010020842402018104084000008000080000000004900002012000100c4024059010208200000100000e0002003109044911080408a000302020384400c008200a000801201813051000ca120108010028a00401000080240000000804a0024080c006088000240022c008c2000201010008104000802000002084002480000400300c81440000004000200080400204808002005006000200062800081004820c02001300000600050080050040500100004400000480804401401020400420008c101018000041d0001a00804004820104c400640011081114024100310c066044028110000902802000404a100010080184000400a0000000800401210000900284864002000178002813044c00000040130440200180100048000007200808800000051004001140020880000000000000008080000180000001200200052041049081080100204042240100002102000280090070040000141205000088800c404000100120c8000483000008000000900380004091028110008001000200001002401200900a200000201800141300008082041a0401090020500280000224000060250110800800018040500480400020040040026a2440000000000000040cc80008000030020000800000804380032501120050488001200088008082810c0a00080080010090330008000005800080024080202100064100020100000040148062400080804002008006180c000a100800100009040400051948020080084000a06481200b804a000020005801400003204201084400c0000000802000d00a1808202012000203006000640184c0600000c200048000801000080020801200000100000041280e010004000440018002010008c012064820001a000000032003048010480800108000011240840022004202401014008800000908082000000008044000012000200800402000009000020428000002404022500001200020001082c00420100000080020820022810408c021000000404005500000e821000204400810609000c1001052a000580100000400800800800024000240002008034001084410002200000040041100010a0440000000100462941082000048024008004a0000041300c92000200304002020002202000100130500140020040048000008000400100001000000020100008c100800a2001853000206480582a20240000860418042000010002000830050120480440200001010540810200a40004001500a001004200100000000001102000088040020488a0040100040160040000489013400900401200800004010040090100008000004004000810001010000008000110000000090000006080000800c18420000020020221400024000080a20c028011089070000001000204018140810040830088000000802400030200820200100100200260006008204000004029040d0220112008840182000108800c00443005180001020290410040020000000120040500110100444106281801488040c0000000104004021118008001002006048980a140018202200009234002440000000080208000004040d10c02001000100150010090411029020000000200c00021020902840200001000008e008000000030010000500800100208704118403001010204001203040000001692440028010200030100000300880200801002b00006888080100000100100000000400040100010201000104000020004460000811401280b000000000089040000200000008000864300114000100002000a00802410040002000080010640006815010403002000000018060080000020088080600420000a2008001239208428820c819001000044405000004420a3001000088000000000e14c0200000010008025000000850800120000202000069803003400200b00700080400002808000410100110200881044c0101810010006000412004140000200000c9040010200008104000001000030046000300010a00000010c00000212800980000c200688000511000430010008010020000023020082a00d008811402800008000202020800000040000208141008030809004482605000300080000510000814000402a00100040820440000058144081208000000c100008004802820001044300008000040900000112480000813000200010800040002808082004881111041003080001004000202108000c800000200000804008086000800412000410a0062210019008008000002020000000c180501301418020220002002802032110002c00018058000080400090180094820400024888240102000408048c400100000980600000000040042000000080000102001102200200840000000000102e00800010420240000402024a9080008400001040102100040024000100031000082000c000988100108a0400020000042000200820048c000202000a20822400000300000548120000412001004000301000600000000890402140040100091022421000000201c0048040068001101020000404e0080200040000800410802104110c409000031000800400200000000000000000300109144000000800400004481100000000210011800044003100000404000200000000051125100004100610020040842200820140010c58010410003081480040084100000012801000040502108008000402090c401802200800d0100040600000008a0000240020c020004038041080000090000004400002000020900440300001400b20000000001000480008100000420020000082284002398148c0040000080004a0402181009080200110000020000c0101008400480100860069024220010000002041840800404000305100004010220118080c0404c0000d1400001050040044402006000008804000c01300006000110000200440001000804810a00000000080001000080010004100048800800133400a0000000400040680008081000100a010008000a04000000004110000600002018009005002000808040200022d100a00002000010840040000040404408200000500446006800800004202018008142000100200000000040264008040004104000000021100804004005000024000004200002000043820400201080a0440001080034a084080003040c001210006014800442000000000000020010228000008001000043210200000220490325000084004000834040022001002000100050220808020030000000160803000204800804001020001220a0802041880000200080060000000000080002808010400201400200040000058101030000108000c40000902400400000220048000001008200000000004110002c80011018200100002000240822001241280004000200c802c401000488800c082000200000020080200000100408020001040102003008028840019001000808443808000102a00000800000c00000530000094009230020000804010000000802020000100010200000400004005c300008200095110200010283810000088010000000048024000420000020400c0008008008002e2102080400030010180008848000101080008400040000902844621080a800003002080008022c003008440000001028204480110221900484100808004004000000600020100080260194088000020010004002403840a00000c02000b50020400008000020040801000810c009006108010400200004108484000200400009006010200400000082020000052004048000000500081000280000101800010000108062000000001600500040280200000045200130820408181005440380024028088100200080005900000044000602241000001000802041080348002048049a0100041100008300410195800002449200002220001002d0004840010802c0040000012000008000888000c0001a0002101100c50a4001040010002402400800a10a022008120400000000001098000000084100000c8000010028010908882040011410060000000046004888220414a0204000001500c500180c0000800002100000800401110000202004000108902001004000460002301c00080200400081810060004200684206001000400200480824a00004000010601041800090000000580002000080001000001800004100210a00028040481100008020020240000004002008800208000324131448180144000021426c0002000a8249822010880001100100a0080000000041000b84c00020500040000203030008910020021008104086000028080040040011200041000110300800040224040512440200011180600002000018000603100220000000048001004440006000000100000082080882248041001010008a00403104000104028500d100008000820838808a00105900150004000005208800401008114028082018000202002a014000404040020000900341e400088102c400c0905800140008301054000040a11280101864000008830410020000080002006020025820010060480110c01024c1000200a00009b0589924002006540c040480020102a0100020013000c004000200009040201025198001280000090400000c4880000300a10122040010040002280290400020a010001820800000420d000890008600000010010002000110089a00000200c402020800008820000404808002091304010008010280002002600040a103088100400400800420000040000020008000010848d000001000600c080800204046100240001c200800420010820ca100000008800013036001820280000098400080000012005818802088600800000000201000000601022110880e410200009080502000208100200000008001040004020008004240212000120d02840280034040006021212041a044004440800008002200400010200020a00480004110000d100c4006401100c48200090201480042002001114200100200810848cc008008004800000a2008090402000808240841000041000809102821d006000002000990802000c0401205084060100010018e24c0400008900200000011440c0c0200004098020101020404006c2000088000000020401008004201100400080008001000200008020002220400002000850436060000000008000800000004041002100100440000091002040449001018000200a3050104e000200080008101000812009086002112500812400080004080001004008004000400c51000400080812100088400020200100284822008a00000200040040082000000000000088000400a000023424080000006400000560000010020401002043004c100008000000110001000100186a80800008030000082000804020412980200420091008200200000041000022801002103c4000000407200014000108200002000000042850044001000004040240802808000240120208502080430400003122000400080080081409040082016000000001200000009a0808060020084c00800080a001801404011200000a000000200014e014010120c0000104801000004c00c00040040a0810040242840002050221204c800001c00800c800c02003b000000040020090100002000010240411051900040080000108800c0044006010004a00000281000002200020000811000940480802264000080800480000110040040304001020201400010050800000000240000428030400100042104004202b002020210000081004000808010004008142010000046402401a250101000101000464000000080180021002208024020400000100201000000000004000010010160102001200904000200000080042040002002009040000060802209001260800a1103200081800e00402b2000104b0421226090040108220008010c20003880a080440002000180280100020c020080220000441050240032009100400800400200400803000050080022026000800000721000480000a2010000028b30c002008810800000000003c41102018000008442011900081845100100805000060040c090860801000210488000210246009002001082001800020001101920805413000080308682004110843480040008014004000000008080080220081002602320008040040045106220102208020000883c0014408101c1480341c0001010000025040c0004c000a301240420200ca045802888481028810404000000000240920010004008c000400408012280d40a04c000c0002c840040022004040010000488000400060420800000204410209088024882003002048110010000004800000a0028810010222100100081600240710000000030810008000a043000000080008001000801001480088223001010808801c844000048601082001002040ca242001000230000001001110c800000182001000060200088000000050949004008006380520914010021020008004010210001408000e01006400020204620210004880002a00132006004100e1000023018009002a00209010180210001a120080208012808000004000000108240512a4008040010000091018003002400b0488020408021000844491000188100000000030001000808014008041400020004008000000812000122021203004000000804000c204201008900400000048034004000018004001004080a8190001860030800004102000400240200200210042042041231810044008000180040000200000000040000000048000200301041040801000030000080408002020000430620000100c00000340500830082040440002008400080040400001080b10008000020a0040104200080401410004800404004100000001000000040800011002600001010044000000201040b004402100209000001000088842000004840008c000000010800000000022001400288000001c0002001500008080640139000a0028000208804050002000020040042080101d002081810040000082201000180400000041810122240100490011800200000c400022c04c010e0004001120104600040020042005881020080804500000010000000000000000028004420000200001508011d1048022400001000100290004880005045000a28201014200000c80162448224510250b280200030041a040c00000c802040010080080001212410400045c0000028000070000813000403000200080888044080080180002011600002600442208880c081023005000000204400820d08a440100080000028200000040000000400020000aa000082401000080240000000000200008000205800000008440001200402040040086000044100000a08000862400800d800802102400f02c20010228180080202041910080000401000800404480201010020000009905840306002001c000000280000330840140042040400101004080080400800000306380000000020000000400200200802401040c4060018060009a04800010408240110004100002100200012083081202800100434090720410080210040807008080841000200800100000020100c038000028080980040000000000026314010001800104800800064000801003002a82012800104060000000100008000802018000400420600c100c1081000120410a000094800000c0001200124a40240040500000368400000000022a80000900040500140080c400580610230030000120000804a040802003000000031a50040002201004521000000010001004000800088304e080403000050420007022010004000000400008c20000000200180028000411c1006100c041814025614000000822a40001400000000134210004040040880c0a000c00000128000c010000000000002002004280000030c00000804040194098000c2011001d0010062002420080080c0820010480200504000007200820000800a0004020012882140002086040218a01110190211c4288200200a00245842108000008000400011044c2200803044460080010240a008012080c0400400a4001009004000009827982088202a0000100034004002000804814010080000002340004000840021d285000011a51002840300a00000058024070094100840000a020000820084610a10c100414000000162a00000090080840000410244020424102600108810110c01860000003480200000028241200082302000210000a00000420040000a0060934a00a208090200408010184011118200000001802100000a001010104010020244040008050080700000000110020400024e2002001800810240000200a0a060d0040892249202315800448008061800005002204204048402000000880200808101000020100420c0c0819100012a008006022000100300001210801420040000040082000200000069c3600020040000004000804800000822e0920800024018000081000006020000880810000382000210000052060002000100504d1004004401202400005040040c4000099000013004010280001024000204880200001000010602012201a0281004a03424010010100000001800042000002100880e0001008800430a00080040001042007003404900000000040000200382810060800050082001000010440800040100208192080060000010004006000008040122008004080e000820208000009030001302001400400000c00902100020180420400000010028040201000640000400240488024800000c0018008060011080018000a04001001064022040d84040110200000208002085000020220410008002610001011004208200011108c01500c300491c080010800000444084020601000f224808204080020229000080004021200000020000081224400040010020000200006024002000040000000c009000820006800800000008490480490400002080924010000008c000200001000030410228100000004408000021044c002018004a040100401000080020200001180002120000004084000880010a80422000002100208110000040059060000000008b005a082001000402000012204400008148240018005180008856010800008100000000040041000000000046000020101020c0000100110001001010200100a03090200000010208060010040005108108500080a30440100002200209084412041800000002880400008100c40000050c0200500400081008020441030010060030040081000402001580100002020020080050000000008008404700000a0061404100818001044100100c00008c100000004020000800030000001000409000008a2000000048000000000000122000401c801200802200804800800a009030c402440000061000000020088700011010010004860004280100100000200000000041024000000041000001344080032000000010010000101400484060001380500800241080801c40100080700404c201400008c500034c0000041600084001280440004400006082210200208a40090004040040608000401000004c0000100c2000200000008e1802000042000100120000520440000084d2000200001d001200008000c4020000008202800000000008200000080000080490400058122000060000140080a00088008184100090210100200012000100000200c000600411800400001000002080041020809440000000303020000200240090340000020000000a10000021084112000012020010000100011800001a000000401182002404000000044200080000088012010c04800081002080182000010000018060007000080000100408200a4080000020008024242200010040100124c0000002001540020801240010400043080010019000000c8062104008002000080c09801682100800408c101208100010c0000130200000c082000c0004001420114000010801141804880401b0040419000005204004000008040004410051084c22888240400008020088000000000211044000018008034000002100000000200000e048008a0001000008000000000020280400a00490400400880002024102000040002000000801400000000112248000230b00000822010208001300210100c120000220040100080000408008498c02911200080205120004900850000100000880200481040100012802001092400010004001000000000000008000300204000808001041000208100201224204052000000840180018210008020010402001a020c0000100001008048008284804480200000310000204800290440064400400800000000400080002104008008420021022052000002000000000022c2086411800020500020208402801110118444004010088440000508000304418002020080204040030081a040001020010401002000280000202208900080180401000a40008400000201001003008100080144208028000000d000600001000802105200820c402402000800820022025344408c008384188000040010000004000120200100081000230500000020812020c0010080000a00008230080108088404042100080000018040040404c080000001040010c0800203830018022091001001002008004004000181080800008000020600081202000000400801000400002000080100100220010c008500459004180044010200e004004a04e010004000000032003004440020808008006014000001c00000000001100300c0001000044100241000041000640003b40440a80d00003000000200109585000640000050c0020002600000400080001000408200513008401c04000030900041281440800009200002012a0822200120011940008000109042c1200080500038200000001440044000101300000900840920000806004008000404401000402040008002088048060690002000000000220000880600240011005202121430024030420001080000000100113000000105098000114000800a0c0000400a320001000500040900808000000004104000200220804841000000800400000000942080106082010000200001000822222100480900000020029086640064504200404a40108261030200008000200408805001001c08004440100188010000020001441000011200400000008800000040002161000804c020000002000105808030a007104800200200204200060088090020204010000a100020010a0040040100120a4008800802690c00c0850200080201902208000820020200a02002204620040009022012210100000102000028240004001000100100003001e0040080218008008800000180040002004100ac04804000100010400d00001508002822401020000000780000102000000005400000802204041700222000010054080408000210205488201000010c802490c2088080060012010144000000200000408000002910000200904080004028042000401008400080034004220000008000804000000900600200000010040000001000002000c050401001400a0101080402400060042000003000000920405e01000081040022000000800040008000040e4212100a30004043100208800400210001050cc00048220840500004b0000b20404102000a6800022000101000802402440010404040010012000084401008200800042200050000008a00000008800002102a2000020001002010208800228010002000040000040000440084108061001000900488a002008004c001014410008c000000209020800822120080088012034008090000408102800110c100201040808000010000d000a212010001040521800000208006000d000000020201410481904000900020a084130001000880032040200048400021000a011002010801820200080000804a00000000010000030080000140401000009008420004280100080100801204000000001610100c8002084201004808640200000002088000000000018000400080002400000004000400008070002440000011004440100042102180002000788400031800008004400000411224c000102000000800040580050002000a0500a0040000002010041226000180200880602020800001000080040000102021040080c2201010000002000006000020148200290000270000002300800480c8065990108000010000a0882000d040048082200004a0840500000000400e106001000400000041000101080000070080108800000201006100400014010000004070081808009400000024800220010484484000012208030005000a10100044020000000008000000020042404002001008c00080082050c00010002809000c008031018004040000200004000c4001062088000000008100802822020000004022028000008020445000000000808220c1008410010001000000002001084102026100000840047820201100c8000001004c0c00604800240401003020100208280a10000420c0000000009808a040110418cc01000060100808086400400200001a090010c04960000040080004018000000000000404102480000400020010010000409000000000001810800100060a0001003820020800044084100200010801014100344002040310800000400001020100000042000348000004c120088004000000400300010028020100cc184000620000ac000030009000421002201100584020122000410021011002114a805040090080080000009805802420b800090040201000000008a61508011800000001200000640800042185006000100010484f024020010801020001000000008080000108008040811003000000902100010000000000181040002120843208020002000100080c080009a0820003200080200104200000008e000481200881040060020100000000020480100014002260000a01280000080000100801090040ca02020000041020416a002041040000000800100400200100080004800008000002602400a000a104208858000000101000080000088200000060031246104244102209000000052000020110000000002008208024044200800c000000284400810100000080004009100220000800c010c400010400012009804001020609000020360030040098044100288011400a11200080a4100018030c4308040100000001000060400000040400198104c106e0020000090000112001044003802c000802040300a0124060024003000000000200248000d00402040048080004100000800000820200488008200680000410c0509174048c0c4000240800040420052990010000000a09000800110a0009800404100800200002000400000c00480040128042000010000100640c2008204010c0020000080020604800010082004014402001042208800a001040048000104400008000002044041082940800100008210204690440020800200000004100608001800280c000003000000300902010040c0201014101100020c0060012004010800400040080000024500080690001011000008002802200001880800020009340008204200040420040001100120018100888440c00060190041802c20701209000080030041001882030430090082081040080002400c0040c00322400a001810106002410208180100400008c2001000001000440082000030008000a10242001002102000e00002081621101000000000130008c0260004040000801201012001000026120904000044250102008094020000000004c04000802410400282c1001000400001000004004410800804842081000210020000201000100200010000200c00018004840000000008000101400000010a0088244200800850600040104004104000100000400020020800200210288020ccb0000210040080354100002004008000402900040300300108000000a22000800020040e000010a0400140110209002010100409c0080022000104000005000a000004401040405084080a0c50804040100010004c00000011000a800401500120004000011000c808900000000088002200000408008408a0802102210200000020c02000000002882021000000000d80206201800206048080a00800120800002009000810801418020002001004200000300880411a0001000000030040021200000060009010004000444000002000000188808410040000010000100008034102201400021298000090004099008900003801200400000020000017040004081000604010400000048421008080002144b0201101882002018090004802010800001882100028e808000003008800540001200144102006000000000042081000000480c0000080000812001000000c402210400d310002020481040000080000100000004010400008025200200020080444215180010104048104000100002000802084000200010080200018008900008018100c004000140205024800002041198080000e08000088820001841008210090240100040000415020498040000000084000003100d000180002200000000000210040080040191001200e0820200181004410b188100001000009201006250020060800000400000902088400000300c04000000164080142400200000000200060a00000000089214804000019000911048401400100c080004002c10400004000081110008000108000400802404800000040002000000000000c2480000912440000020880401010014044400c00400180918220200000420064c0100408000600000d0838800222009208880240004100900202403008e28002480590140880400000008000025000008000200e009800100000000200100842000210044001000000290002000000028040800420060180000100010010085000c900800004004200000004942021000421020c4000040b004492110200004803440001008000600409020004080003208020c01900210820840006080004000020c0004004088010080083010420000104202041010120040008010000012088200400042000100000104009044000002cc8020100324000604000248032080000040802008000000000010100402040822000110068000000001400500408004c00040010000080222002020000000022200002288010008010008000000030801041000048000450002040120040040000000000008802201880064400000000018008001020000204000000100a808800000800000420040000010000008048100000000040b885048000c803000110400041010102080000000048108000000240401808a0010080000402000084000003400000480c800001020082000000000100008000810540c04000000102480060030200092021802000000204800000000000400000100000008000008c0006200200085044004004880001006000e080000814c004d100420c0000001000000602040006088000800000040040102a40008400100052920001000000014020204400089000040040110100000118610012800004502001100a004000411022a40220000ab00481000008408018a00022001008400d0200020400100811020000446000a0080000200004000020600052805044082280180110000000220002002004200488000c000040200910400400043000118a000040040405001021808002004c002000100808408d108004010200010020008046221008020000032819001400120110200100902002440400014000200004407040800900c8002c18d120009040012000400006002100800000000041000048001000004600020401001c00104000504110000000000000000104000240400000141000580003008400406001500085000002984018ad00100001200140800050214002001200000000200400114440024202400000000000089002038488800a00008028011040006004204244400000400800800100100101081240000008000002c04320000c822202100000820440061882a410020008882809204410650001c0280300810110002202002000802200080000000a642424300400022200304080443118000484400000000280020000200020184000000080000905c21600404022401004800008080822508080001002044c045080ca0000000004440100100001008000410200000001800900800008800500018062002841000402100c102000020810020010614400004000000200205000e4000004080538408040020088000c00010c000004242000a01a0402040024208000000903040100a004304a420001100001202608020431201d8106400800010081400048000020094c0025001800801400000010000020021000481000d001000018010220000000c000440003402012081100030090040233009008004000100000000004229a001400060a00010802101020010200402c000080000840808201a1002080002000e04200803100900810050022240008000000409020884700100000400e40110821000022080400000000c140a0000001140851200080000210140840201a00000508048014001000244800045030401000101000000604083004010200a000a08020400048110000180134000001910400000024000010001000000800802241004002000060000010080000000106044082000b0880000004801410a40100602800040800400280820008400840300006000010001000240000080380011044010020a00c080080000400002681000124590000700cc0000c010209810001020001410000946010201080100088280202040010402860208000210011401208061d842040002400032200008220083c302120200400000009400800016008084000020808001000000003218804000420810140820005800000018900000200084000400002a18048010100104008000410000c024013000820120003000842384404000802448000844004009a40002000440000040000c000002204010014000000010106004205008008002340400020814041001081000018008c7800100000110000008000084400200020120008200000241000402009800001400280804c000000a1880800010030508000003040040110080008828120006224104004014424820000900008100000080020064402001000000080088100000200000003020022007480048000c00000d0200180200409200000400000c000004018200000200d2124400020400000880000080045008008420044c10000001400120a00200418310a1080000801404400c010000880208a008090000000800482040100100800400000c00000c01100000200000010420010080000200001802020001001180880040e00020c0004001608004004080100002040888002000009000a12000601080440102010000020004000501000000000401000281124800044001132008260810601000006008208900000844400002c00100400200d181142810000ca0040014040000000400008a920010028041008020104000801220008010c002804020c040020500001000006220300000208420800040000001400900c002d225000008000011100c28402840100010008038422112040820003004080824401020010080000080012250404041880200282050020000000000204018000002100008280101200000080000008204040004001a02401200c002411000a00802108101000c8001001000504000600010d800000024040010081000017032000000040040080040000c00580512e101000410a000200080000048040180208001000000040000000000000084108024004080404000000000084000408200001000000002280440002402041041080004790208000000024091002401000000008000060000000840400000405008000003900108092240000528000269033080226010006240020410402000a810044000b300011582c010000000800000402842c940040021830000200002008100001608201020cb20201300100a4200034404111408000080a084800414001600d200100201c004ac60082643020841044040020500a008280100008408060015840026800304101004e10000c000040400043c2000810003110000282002842100004308040001810081154110000000200401008080000080004000280000108420040a00000120e1004800008818006208200c018000a800c000000c0c200030400b0280000008000001030088008001000201500c0020080000c0c1001001043000200823100000000000000120000040002000008004418000020001000000100400040120039000100001000020420000a001100000010200180000020002000910e03001000904c012801000980801640200408440001800000040080000421000008020080080000084011600106400aa0200b005c008438011048080203100110000222200190020040306000028c8000102c0014022002000180c40040010c3000002400000008354400010000441408000000000c80010802340c02000034822020000002083204402202120c604082a082018800040418601002040f803000054188504014004022020c2200200a0404901380020001800603000880352803030030608840109104280024249884c1024840040108000030009000844002000880034402800810000000000002040000d1010001844001a0000010004002004800800800401001000000230000200840120000000002000102000008080000801010004102000020200000400002000a10000020100000000000081000820000200204041040000142084000000018000080001000600080500000000000048820400010002882600420c10000888142004404090050000000a0001000000804001008200000002000200100010000018010040004000009100000810840000100040028000020e0001141000009801000c02040102400000040602400102401240200000000824890040001900c01084040000000000002000002001101000a00081440128000000142c40000120010081040800080300000000011800022004036420004004000040800021054408100400502060022000000401a4191828888022088004080000480b038140100411010120c8006010400000904002200481080061000800084006000000800a044020010002000000000040200a1061020804486413100a80022010020012000010080001011a2180000000aa0200404000107842800a0800100890010800680200183020820040080224000450025060821804000000000200010009801000000108220008940020008102100a02400120a000080100040000000102020002000a0028010001000040080100006000600000200000080842002044010820010b2000000400800800000104000000000d104002008000010800f0080004000801008860001000280050400120480400b110001110002c020800028800604032444000400802000b82080100101008800020801006000004022c40000080020040000028000000024000200a00040820180100140010240000400000400000080000801001500200020008100000c97000400800100280000001000c5004041000800008481080020030000004900010808000800200000080b0000020008242002114080080080024010000000009020018440000000340550488aa000804800900080220808200800810080004110080008600020220904000c02884080008002512810a058000100011002008000000d00c2082224010818444201800980004248304100244c500131000c2002082210000a0540280002420040210001040a12a420001043240000120090054840800081000c42000000820c2440000108400820050000e6000890012018020000800000880042000000011010800022014108030404001022880040080808000438400a20804801000c020800026800a100082200026071001048045850088010110000201108040800001a8000802100080008a0000040000000c44002108000001a00001808000200409014180018220000008040001000001300001000403198020000000288202480401820700202248000c144004800890020002102000904004800e088004190a000104001020c00810420800020214091004020010410004000000000000ca26010402802200c10300004084020000800080910043000082400101400010000000005106200908000600c0010b0c000611000c00024001006042220080002100040191004840a0840a491800440020125000048200201200040a228830001010420202900000810601c40100000461100000000020208000016000082000094009004410400841d4048120059000001020140089080240002101908000800018000420100408400007101000000082000c30041802080012002004008200411000082060003011400004020209a0000122000010088020002000014000410110810410a291102000c0222020000840124402000184c014010002120000c221401404c0060000002208600803d0210084010130001000001100809084010404020000100050c02000848400a012808200a204430040000402411010080a02000000804020000000002046000c10000c0008000004800004800060a01380000205101000028008028080000000804000000c128400310001000401020004100400010800000080040d0118002020000000884a001000800004400102000010810040020a0800800401040004900a00200000ac02a4800000209110c1000010406204101a00000000043402200000000f2000001001002000000208405100080020002101000008000003410000080402400001000000001101861400000010000000001000100444602780010009000200000080102440300100060018a0080300000300010422a800680000010164044100481208a0100080000e6022040800080000440000040000020500080108401500000000082040100088020001020a0240100a00201000401040012091008706200000a00044000020072080040000000009000040080002188821200c40009822040088004602400020800402010000480600000040010008420001100084090010000880082001021088000000100800200001000190000900002003001422004000300000c88208810100b0000410200102c0080200000200a020e002000104000000009202000003041300600100010800c000000030020008006002380808012000000a00d10000300108000000020048020014006000910810d200000400a000000410480080a083000020000100040000000044908040020000000000900000a805001300200004092820080208000100c0a008008008022400004000008000200e05000808000500e0080000140010800002004000002180010000204000008001000000014d021011000010900001000d00482080600110083a0404000e080004011104804000009024180000100081010009020400000000002100100800009000000123000042400480600800180402000484020000800040400000a010080010000020002802200004100080002d140800000120084010018200010451200040010000830808840108001c00402d1120000024040021086016020402000a0000008100010880840880004a0244421020003041000100000688000001011000000000000000400021000640000010400100280024440020000042800000250000082000080000000404010820000200000008000080000000080000032112800080006820100002001100001000c0000601000002000210100490004600224010008800000000e008214000200000020000848000c00000008001001802080000000902000000000040028144000004000400000000000e001000a84040020400080418094000090280040206004888000401804002000100000000c401006020000000001803240a2020000000410004804034401c0008000022000100044802420004404401249190098024020010006600200018100000050200004280001000024600824810000c0210410200408004800000900000804000024081080000002100004a20200208100000280c00009420010021000080400006200004200000018092001001003000004412002002b440828a0001020000184200000000100002000a802080009306000000200026010010040000010500000802422014980020240004c4002041000800320200300882040002020000008c002000801000401080000200080100000008a0c06040001210200010000011804808000004000a020030005000802002828000100100208900000010025014604001410100100050000010000004400004030000880240101100110200220048842001000030020024000000001000010d0049046001004001a800001000088030010000001081140061080004008828020000000082000280100010020818008010200080004000008900004000028006801016400080802802400000090204810040000201004000a000051008088200410400000800401140100081020014203c050000220808020c4001201900049020020203800100008000a0204008000010044000001400000008000004000004020102040000416002000000210140090100110008000400010a4442000088415000010010400000000200009800c400008900000000000200088040000800800021b920081800100200008a0040002002040080004000200081401643000080010000000002010404000101008d0040000008000100000020008000000201080000300030010004042002001004084200400000200018000003004402030200000800808080800850000111000000020000000100000008000c200202a000b140045942400200800000003000000000000230825209010d088000800000300208180404c2000003001000440400240b100080841801000000000010008000000001000002000000008000409220000040080020010600000000000000100180284008080030000480046004100110000000544200002014000000104000000040003000002402308308210004020400005302002a0080040200006000008020801000900500000000220400010008001089402801001000b0020002c094010020a34102008020040021082000648140580404829403001000903020010224b4048402000400200820041000008040080200008028c16244008006a01200302110400010100880000001002100042c100c0c10480100200810008004200011100204080400148010048000040000021000080000030082000010000010020c482004400400a0040800400088000d000400120000c2110200000000000000003dc000000023200080000880200180000000010100480108010000009820000000803100080400000004000018094000c02000000018500000211000060400081512104000210200000800000040300028082208000008342c83000200100005060000000040020008140000400001a009042040560540005400120009040005022000600400000050002800000100041004030a600200008040000000009000480211000e00ea00a0080004c0200001800480240100084094000800000820483000000224400633030000010048002088006600c000100e00001000a210010024002200020100401040000000804405000002a04200201000001000112a0000004800200000208088100c0041904001100200060840000120010084004110a44c20043001b8080208020000004000002000021c0009021100004004080000014004802008008008402014102400800c800060060004002200100100000440078040009002000208000c001009003000000040020010400510000050008082010100002021301904000000002000050028018000400800011000000800000220010100090148000200400402020000480000104106094001600014440100000000000010001090041000000081800024020002010414040400000011008008854020010046042401100400000220001101008000000125201000200d08800000300180014000020000800882002408108020000800104000140082088100400000500000400ea03440040002040000860002840000080000002001400100c00501000080080228010180602400080c801000800104100280200201120001c820000020882842002002111004020008a00000142000624280401408000001040000401100300000a400200400400020000080028414024a100040000801200c010642100089200080080450000d00a00880000010c0c00000040e40110045000144010082099000000000000000000a201050400090062080320010100430000003820000000c002b121188000180001200000001010004004041006000000000004b0000040088888220801810a80000000600808848840610002858022018004c090009807400001001204080124188044020008010030820109048004650200a0008104a021002000202000000400004e024010040a0020310100000402400040001000102a008010400001001010000080000120418240400000100008000008000c0024000030008020009010000040460080010240020801000800c0248001280081000040144100000400801900020000008020088004000000000000c0158040022802000849004002044810000a0400840080000000d00b000100090400b2010018054000040800300c0028810042022004000040000020010004b90401024340024008000000000842004800208000001400820020040400100004020001000104000000300020008000900211040002900008100800a005210a80800040000900000582010000c858120208813820800042401b448a060020080000004a000008000004108000000000000120308208800244000040946021100000104400b200a0808010000400a060020028084440000000080200800468200000080000260041204809000012241c0084000400010020401000100b008400400a0000000013121000000400008010080080251030001010100c200008600000010020e206220021088022000000000120040000041090040023091004010220c000004022000041000010440000030020080000083006182802400008900a4802200008000001040410403c00200000090004042200801c84912400100400000900220001004101200014020043000002224200300014041020400011000004040200040500091240480828a02000004018000002000421180080000000000222001455505807400800000404429022200042108200400020020082000000002080100008080008006000820003400400118b000211000400000000012041000000020010a000802040014081a8000108001060040008080010000840500104843040100010108b08c010008080068400080006005800c11b00000080100c281002043004010100000400f00c0410084500408001040020001010004200000200e000000000081300440022458012000020009878820108008b0002000803004888002c540002800005310800000421440840208000400000000044001002002000210a4081212a00000021300990002900004100080008400c102400020102003000000c016000008004a20a0000000008c080040088004080000000000220000100000900210820440000c00004040202810440814004800022082008824200000c008068094001820011b0041001000030001500010000182001080c40100040103008210401000c00040080100840600000000810820a00223818404b0001041400a04000100400000000000008004984a21000e000220200041408808020828055000418200010241c80000101184010000100005484c02002414400812000000501080720000a006080006002000600c448205000081906000800080000c001000100640402050112001006411100100a00000080041000000304000088200003c0000410e000200000000020000010000104200011404024040202040040010080000020000020010820002408100000202841188020000016020409200400404000000080000108028020230006840000084000008000a020004201a800400080100680801000002838286020020082080804248100c08180008164d84000102000000010c206400008101804821012400600400600010a0185a0000020088064120004811404000221902004000020000000200009014000804004006138000002a0100804804002b0002100204212000210c6003108018059000010003014006403108898180880080820009204004000004100021001c040060920020080800410404990c00024001150080400004600820514c320020a00104101108000000420800000404088c40040200600414080000090000064020001400021000880004081324010484101000016013020500086602a20088400880000000008012000000448000180000680100010040540522c1200c020606a000100008800304002211500000041008402008000c090000090000124c440002200144000308008300c00001000000000004800009001401c200030140003110002000088c00000000080002016000101018420000100f0002412008a008004012401020082000001804481220800020000020102401000000010c010100000020910000080004130048006440402008803040a01c10000008062001102c490010004000080200022008000102000008100080040008000020888040400004080860a8100090004413022010020013000a2010008000481000d44200000000030008040408000060000118400000001400081382040000100000000022090100080008198008000820d08040088047802008800044332202404010a2000100000001141001200000010000080400002200000028800800080800006240340090000800222012a04002000280861d004000388c400200500200402080000000002088004060400001400604044900400020010000080008302010008800400010840340008000311020800000003c00104000000180480000620800044000221408208801000e00800800400508000400012060081048806000100620402c6812008032000a0120094028038020001041000440488800002001102090800400020001117010200020000422c401100003220e2440009020d424000801081084a00004000000520204200000001810003001100401880000000000000002040020024001800b0000200004008048000002104008410000180082140028800403000030001000004400048a0a400200028400008004006080220002c03201c000241800018d010c020080000800006010b128000000c00221482500820882018108020320102010800c0010108002080100c22200000008285080800004070010040450004000c0100100000000000008408002101020008020c02000800444000049028000a00001000480002204040030400000020010010000005001440104108080050400010140100406002809420440002040100280a00001000000052000000080c0151008008000087040005c400200000404001020001041004001110e882000400200058048002804103004000002110200000000004040080228000000c40da520140540020000008000088000110000820041220010200400004008210010000100429082000000204014801000808042c0900400442000856010005411004c8020210210080048440000001004500009008020080b000810d00000000281082200000040400c0001008102808832040220048003082004085020000042040440080040419840026a00141002100080a2001c60042206004000008208841060829006906000000440000000a20800302320000000220810004000002102200d100008220849020800140001041014008000030000c00012200000080200500000460048818010000280100000000010c8020402840820140090011020002300404208800302080001000040208800830080c400000500001000000400029008019044020009880100000010220012000000804008800404a12202e00514000120288040040000400228000601204800000000500400000881802008000000011040040480060100084084628002040204001000441104000000020000020020100004000088000000100110020310010438a40002010001280082028001280020020190064000004021100a000010011100464c22000004002008000200000040022101008004404208810040422002000000004000008004000c410c5084080004400402000004004204006040c0000480000008000012004080800800100800044300080041060000088004001900000020c0000210b01008000040600090804002200000000014000004040006890008080c800a22068000001024080940088020010018048100102000801086101008140410002120000009400308000000402001890320002100010201000000041048084844004240000200080000c0004c1012201000008025108000900400c8034010000001a01080048034c008110010040850008881000880020004898100410900200080080020192000800800005004180280100018004641004000140024000004108120a040000000b820005080988242881080000080090000002244004008100008700010e2000010000012601a60012024151440400c003180020c2000002808004000200989000880040208008580020000008c01441022000100c00006212428000000801a0811c000400000a4141020040014009622282080000000033024800041040004a0000401204000000104004000000010c40c02001a00800000091014080008c820c088800440060a0001004000100112280000000004008900011009001800000000004210460160160000142102008400089800600182280100045008200024c0163c0404000038000c06000002000b840110802000040801050400010008418005003040581043202008000284230001002008202200008000002000804c1800008100015004020040100040008020920000000020202008000011000800c020024001100836102000020068040021002000a0018020801c8040100000044001142880008890028114201400040100060b04100270108130c00020092000000a05130208202000a0080800009802680001240104050200018c01c58041080040100000011080810000006000042000200010000020004040040004006028008840a000020000000070000010000a044005010000026801100988001040200802448a02898881080804882200008000c00200000184000804084048010070a000061400010084202000030000a10000400000826009200012208a010000100a0900404010200001084d020000000800004000601002180c70082000000120001001008800c8000414404460930801021101022a010041902000100000000021010011001010100112008a020231200cc00040618001802000000080100000000080010621040020208a080808000400620000000a0104000000412020001000002200900000220242000200002002100010001401022800440000a00118008800000010040084002000800000072200402000001000408240820040101804000000002000000811010188008200418011400000280400110000802002000108c040048000080900000012000510800244080801020040000000000200800100800220c00000010220810500940808001001420202040121240000080021089200082a000000408800508040101022000004100808c102405290080004001304008000021c020005000001210a94400002a801000000241000200080001006001000120100001100010603000002020080020228800000a0200100204010000000004a081003006001200c0060000814004094004a0800460080000080090010000000002012500a00440510e50120010140000800000000d0010000000222000000000022000402200128400080000050022000008000006003001000000000100080240009030c8001080100008100018002000001000002118101112100140841268280000200004024000002000002080402210090044220082004202108080200c00003410040100400982201018000001403020e8808044906181000000000080220811000a20008022250100410c00c0080208100451404204000000002d00000000040001210050040000004210100204000a8140215000001000400844a08200800108a200d60000000441120003004002a4200a00480000000800184420410020080045802000881480300040011081200400228008000080010800000901340080000002044000410804010018100a0046002000014084420401020c00000280100010202000004081880402940500480022100020a1080000040802a4000d020080108200340440000120880108000000300020118000809040224008009008000000250000000a080820000010c000000081248010001042840250e0800441040000040080260c100080060610020000a160016010001d0100000019400043400182800024080000900000288040020008896044110000802200180800000c020214822400000a2081400820080002404002200044003800024020008404002040100380000800000420022002000019000800c008110000e00a210000401020103c0000020004002010002002040800488c210000a00c01400004200110a4800054800001088004100120414204022008006c0600440202018040040108090022101501082209040021000200020240a004001042010009084000010001800483010001280000004030000c0004002200890010a8090000404d1000001000500222c0020000040022a00080000141800201806800560004008204221094800810400112400814800000020010008408010280000000080901002014340086010000000400c0000040100000c800000002287100000004000000009840400020000000230000002c080600000840000002000408080002020000940100004210000418424401001813304000250020000500028800804060000002000910001000cc0a831c0808001448000424001046820002020340004483000480018002404010000802241080000042402208000020148008081004000149003200960600020020084000004018480004083011100506200011000160008020a480001000000082000004002280104882080001068408004200200000883110804080002300122001125022002408004440008001143880021000800408004003000808000000808280400020008000488080002204201000e00001226480040011e088800400020120400c01010000040004200499000c8806080140000002050000100300600040008214000030008020802002100a018a40000200480112a010010040004244000040080004042008800a030c05100004800000b80000c08020120000200006010211000800801100004080201002908048041002008000b00030080000420660988410400004400809000080104000212800010d101008100000030090080088002000200040a0410080000004012200000000006000000004448200880c00000001002005420000001a00000108020020000026004100810062001330220810400220008000862004000010112000028844103040106004010048008019088004000000002c0040401840810c0001434800434008000302000c80008400800c5400000010024448404008000d10000801080022048802000018004220201000000400a0432011100002800088800480020c30680800202011000002484000a00800041084888048608202010000000440000100008209100140400200126028104000000c501a0018040a280080002688200000000651242001802100401180000620010021202045046800000f0040010808000080048050008040024402200418cb020004010200000000001e0480240030001400000226000500040004021030000466430200000085082200800800b00020900088a40000000040080400004000000000209c201080600000000024040000318000800001400800cc44920812380210000b0a80845044002200000c88301208010802010000612084a00c820a8880800001010110010000050888000002401000000000681000001040000300010200030009240502900642020c0008003000010000418a600808008000800000020086004002010440c4004000001184600a100000c00000824009000084100000120880000444000082608811808c10a00032200802000004e04220008201042015081a0000268088040000090480000c0404041108020000008050000880022400104c0020004204608104811100601860820200100060021420000010c064012002608002200186100500020048810003010000002848020301051002000108000100001801604000848004080001009000c00020000005405000000000000200000009004000201000040800002081044002000800200020400013040000020001402000800200000000002020030040081e84604000000804010011304080480001140200380010200844600000400100000020000100480032140000490000a4022000700000000010200000480200010100440004000408008004103a4004820c0340101a00001000040580440200010004000012010084d0044040020200c47212002000202004a10a0040000013008800000450200000041181444100010164a10000044080c1030000801108000000205404020001004400840182008002604030032000800181458088480420a000a0002004002000c0020460440130400208005000002084082004400488010020c10109003120200288000200000c40a02085102300160000210018000006000209380002068048080812c0000e081040c0000200180400010600200000560002204a0615204004000000000600990200050081042081880084000c10000010402c0000088004400000002002811068000000000441248011000408100a908000020001021008006081004140000400000000400010002c000800020041000002800000040080a200000800000000000080423018000000080102420a100049004a3024044000000000010010c20607202800080020210005002020801105808100022509110004020003005c000040008000010118200091800001021800000480000110820828448006017828400080008a408000200000000100000000008a00200a219920010002001081400000690018b0014060024001000000000c800000000401400000000402040000000780002001008082601100c0811018090008080004800000104004060030011c80003032009088024018601000080140180030000208010030000201c00002088482e4a0048b003800058000480432048000000040010010008208000402273800120300618048020020003049808000008603022010000080010000040200021008000102a00300410200600020002011000000800006201000020604482041800044000000000110a0088004010a400000020800882010380205004004000000c0c3800001201c000022400240200080040338200800000100000a0640002a0090110800020283148142240340118100003010001102441000011c0448020000000000000002011e00001100081040080204010028029040802200080088000080021008800000000000000410080000000440002900048604000a280808a00000004006220000040800000000000800040a000080020010000030401000040a0000090000c040000000082000822080400202000080800004020040000800100001000838843482200008024000441000800420041404002010108200c8104008100098840800200000008500080140028000020000000044403002008b80550200081108812008104410108800082000004008080000000000000020000040001000000012401a0000080001800001041808d02440010029100000904209004082001104000802200a000804000040028180404020406020110242200000061440544248005000060004108a04001001832841c0008100010401c10020000000080094180000040241030204009304100410001000420100080418280010000c918100018800242000220200000800010000000000006014141000000000a40400100304200000010004403262041a803801001910c08200440900202020000124090e051202002009020002418000c0000100000020000c200101002100006008100100401800000401280216004000c4102881020002211010880000000140200002804240930000880082040040040000000108400000008527002210402030010000100480001000000401a80000102000680100800051000010040082002008101000000001028040000202010204003600200810c000210100025102042000080048020c22800000a004000000002210800a1040008000320001804000540800246102448000440840040845000000400004002000040620810200009020102080b00400080000102040010040000810a000200440080802000108000010060088000184000180100008001030000000000800000320420000040040012024082000200006600283200422062148114018000010064004011008200000000840077080040d2821601880a8000100010000008002440800082100084240c8104083305820d44208000810100046100100010e084030a02000460000204480084040000000000825840a000c200400024080842800030010000004620002020c0000418002003000080000000480100245080005420040008200000ac2040002020100604005000000410040188028800200030200000020a000c21000931105482000020022011000000101800400000200100640000141200800001112a14821000081a2010000000c002008045120002604000150010000480000400004200008c8100809008020400008082800401c0040c000818200080110020020003000a0400080031c100500c8000000c020004120000401500808200804220000000400089004000008008220402020c1094000110630006002041400000880690800108404200212000001384042401200412021200000041010002008000042400401000204000040020084040040001081200011100410000000001000000100000c0c001008000001c00000018030100010042011000800000010241c0244046000090008200041000004000006200040410004811000280842510302041c10084000100802208130000400040c10840000480010400200008030131206000804082208110414213200020044000020000001040a820000000103800200040480008200c4004000410100c00400000024184010014402600010000000000a000401002e000214806201408852c00060000100002000010228480c100023008004c4110141110288000901001001001002000100c000400000a20220003102000128120008000000c0000340100808080003000240280213201000000061044010440004018c1800008248000410120471020808018c04b0048800010010100000000000003044000c0844060004041000400010208a1824002040000000202008820400202001a04002000008040008044081000400480600001322040040100418280004010010020000121000080010001022018828800003000000004082010000040000021008000000000200420144004030051011610001001004092800000304812400002880c20802000a118000410080400001010801b0000000c0880402200222130200800000800040800001400005b004900424000020800000c0440808000000080000028000800000004040004015002008002c00900400800000a00040064000020c040800040000016080084001002490040003000000000000020000408400002001000000400000108090040201403201080004001680c0004008004000008005001100002002040000402004d01000000049000208800002a8002010204000410041000802001000a08080040000080430a002020142002c4400240040000000008008004800200012120802008000090080000820040000001916100224008020a20050040000010403000800081040000d10100080022008004802000000404000209000c00000601002000202081013000024400a40000000154240100004890010802080902200200000200040000800020002000012000000410060020940040000100000020004020a04000081000002000800821100024004020021460001c020892808020000b22700080000000910080824026000000012c08100040240408440180000410290800200012080008404c102003000400010410040003400802001000208001090080121080041100040000400020001840407210100200a01500030800004000208000181020002001010292100120010840400021900000008004000104412041010040010200506200402000a32000000140a000809104500008000021080044083080000008000001344c02060026118040040200019801000008002104080200000022000106004200008080f11000000440382a04024c08000018040000000013e0180800003000004ac8046200000020102008000800200120000013400a02c0001002800041100200000205000209800180020801002058044210025088400081040840088110009020404010200000000040c109400a00000c000000000008220001000480204310088c0009003048904c0000240018000000002001000000400114100088a10000000010802000101204800600a80400800000100001008c020410401000600800000108842500101080100038020030000046001100000c10801080000000006100010000c200000000000821080010008040040300140060061c00808800804000800a041c480100000820008401080122a80282c100008c10010140000020020100002000000c000200400402468800840000080161000200018c268870068000002002001804000000840c00001094084018310200010058126a44100800010001040810000000020000000002080009410c4200808808a01040200a01000049028300000490045020000000804000000800002080a001840c0060501000008005012001180020020020120200001101480100000100000010402000042200080500a100010030200050000010002900000000400080500010040081010181000022610000a8004100416009008808004580060000008020900081810402100094002200010c0050082814408801c44000001018200002260a4100800000408000002008224182000048010011004010400102000092200142908058b4123900410c90030440000480022000001440000c0244090040110206a298002004000808005800084a05102100a2002048300008b0840a1204020411000a00c001c20040620080000088820080220010008003104000205000100501000800400120000833001000400000604002180100000044807086001004002502200080106444050100400100020081042100c000000000004a01000a9080080000201a00000000000040001002101500080804020041800010002000200418220020402040401012080112800000000e20040001222040008240000210860004400200000000602018a060c090408550a09040100240000040840020800020020000200000002008041224021001202008800008100009500080144040104008000052006a6000018108011c0a00000000428101200220000184008022000340601000400084800054000406000064822008104000610200004740000000140288044020601c00800080003002200000000208002000000001800880d02008110040203000a00002140408008000020001000000002000408800000041004010088000000e1804100002000500000a2020000020014000020020000008a168001880006900011000000020000082002004012000500822c00005b204000200808100800010100068240000003012044000002480800000280108220080444020080000001060000104010000010321040041000250004000020250801841080008000011800000818800004454800000c28000000102000028002000207006221000004404400001020028821130000080000000000290c0008004000042081200402000040000140008000200201428000000000200004480001060004819042400000214805001000800480850100018000400000002a81004080004100a004002600801000060010040c0900c002019004404012000204100005410010080480804102280805002c00000002200200004048000000000080044c81090040280102400180040204409000014160080630100280160220190008810008000000060060000208804080010410040404000011200000204040000144000060008480000000091408000408057d0000000002044809204800201960000041840800084040010111000402002104100284004000200041802002001080042c00900284401c20000000014a000044800408004c180820010448020010b040000100100000100010028000c000402020000100000210410028100000000808008000004c0050000000000000091808200104000000420c6000c4400044004020040022488303002624000204800801014110120112000408004041400000a00000081900240000010206800820002064c11960480080001000082004c08608800004050080820000010014020000021000000010000600001204200003000800040060012252000002002040002000e0010081008062000030605000290000820012140014400004816241000148898404124800002800a2608200000020401910088804000004000000c020000000400000c00820881000020000441264000000090204810024a004404008040200000000000830828804012008840400000401006c00000911400040000010404000400000808000003042040014080a40812004080008400200002000a0000018004200601000450000041000080080060000800410c0280018a4001002000c0a000382800020002004200000091c20200481050000102008600020010004051002084402400004000a1004002480800004080a110304c40c809221109020000006081024410010030002002040010008020404000000044009002024000002020010002402001800400840208010008820008004008100800a09401404c02048880014814c00122000800144082010320000620010080088248100100018420c80002800000100000000014220000000080200084002000400150041220460240080118a4090040200010010000430c09020f50001100014e006601348408201d000001110080000000100000108010000040800401840000b02010208010088c000070050003008802080804000020400005040107200001010204112000886000102200100808000280900080002010208200802001000c400460000040044010600430032808220201001080204c0840400408000102008008c0000002000080000410848000000886601100100020000061112000280010014440a111001808800801005010080600220011140008020802000800002601040880020000000048000021000800044000000002100000501008080001001191810400002020800400480000200040004110100200215002088140000000200030040042400000000004020201c1100000030100a800200030400001400a011822104104030200020c0080000081000000010000100a84441300400424910421000000000000600088004000120009928080104040094000250010004400642000080900064a008000104000844001200a000000006008602500200900060020100000000008830830000800002000a8020492040000000000402085780110420000800013202192009804a604a64000080015002301080800060a420000c41000020081200082015410008004000020001000002000288404008100010240c000021001804006c0118020060208000010002482002004004200401720008430000a14800000800500100101d80200001002804004005000001020242c0010002002400020001104004040080b20040160000484000018100005000a0108088001201020082c0208440014012000885000000800104003040b000000231200850481202121000082024000084100084800114000440811420102004002204820018000a0342000014040120480004800540098280048600139000000040020110604010a120412002000400501000000400004834060a000018210049404046180008b0a008080080c4010000008000600000001014042041424206210000140000000e0008010011050000002030009800408002080400200204008210a0001100104400000100a58006002010080240020200001100030002008080008001002001400008113208020021030c60100082200100000010800000000800401720028174200228920a8291a0045000101000c1048008080488200000001000011000000000400480000018001000010000080004200000b4000000080009840401000a0100010001100010008000815180100600a0002000024000840000824040085300188040000000408004c0032020000489884001080060204080000190818c000000520c082022201400a024c0328084004260014001048014006080084002600000040070000000000040400800000420020420120100080204000000010300002010206000420091200008040202004804900040002020401180108000428220430000001060002200120c0c4024c00044290100e308104080404030000402080830082088021801000100800c052009010000048060080185002008400209000441009000040301100010040024260501080003200910008100040800800008002222000000c4400040392000204010800802420400500901400000010000200400002211020800a8080094404400400030004402000880100ac438008041400800058080904000021200004000000002000012024aa120028000480000002a4000024270022000084103108820600c0060100818008009011c808020002401008000002001040880421002200208044003820c20800010002100102102040890400202810000021002080100180810001021810002004000201000408a00000108040024000000000024001801000802040000400000a89022450808008000001040c000100023800900008005684008048808110804c0410600a1000006005001204820802000440100041300001048020004010010001100000882100041c00001008030004000464804000480080810001200020000090000011007042018000c00a0044110008000000000004820d4124000000c00000c100004402205951440000000c0008002000400a0091000404040004000908404003800000084000201120010121810004002002410020004c030840008800112a043204181004008a000500320102420a14010000014188a010000010020108000000019041006044000000003008001002040001020200100490880000880001042106510808008010400d21002000120080000000801800018002080100000200000000403028002220008204000401500000004002000040000001005086100002a00540a209100208000000000000004008048200250011008000800040000300980200018000800008000408944202008000010000000404000004028001008012400100a040102c10208800420200240900008008000100401000000040000a00400200158001040014000a240020000800044100c0080900000344006008008000000491a404802482200040002000000098009003004202000001400800820004043000100000010018011000006005108100482240114800090006006008008000010880000c000601001800000560024101826061800410000080600011400012c400000008820c000200810050040000000400e2000000200000a0000041000204a80080010210060900040080216014008040400000001000210004000200044800100000008100400080102821884280010088014200019009006001000020601002c080b41c1800001105300044c0300000140001000100208021800400000000248130220040800922080900001284041000880500000040000000250210000404a008080000800001100000080002030401002c2850c020200100420240144000101000000000044231001c000007024001060800418101200800040100081000000508c00000422a002102648570c900800000024100000310040103000000800200000050100000000004180000020100424080000008043000012600300c810004008040020400000000003424004006810000400c0040000080408220401001a0000010b0081010000a019020c00c020000080c4208218a08010268001000000000001080000800080600402000044103031002100430628a00068202001098000002408000000006012000110000600000100020002000198000020207000201000600000580000000000403000000202880020000400020004090020026820044003201401088002508001001000480020800006480c20408e00800021204000000004002208a88221001000000404000010820411600001000100201084201e204e0a80000800480808000010808020802000a004002202009403c000414300010a102000220d00000030002010200c108c00000008010800020200000006400900000480420080404002000008401024c900039004c05000010204440004300800400041841809802044000000010501000040120404004200000800004080a00000508020001002051100010010000a040022008100000200101000001000042020806000034800020c00006280000800030210080c8020008622400030061108191000400020000284822000000008a00200004004000200008081088488c00008020400420102000004204a028088a040000100018048100002082308008610000080600080200040848000408010200100000020100334610000502450800022040140801608410240c42080040000404110120093c0880000400000000032004042801001006411200c020c00000140800201180000010008000010226000008001200288020820200999180804002001c003000801408000440048400000024430005800000001040104011090061d1000004004012200028c002000200c4000224200080004500001018b860002000080c02000040000000c82030120404000c004242000848021003c800000000085848004402210000000c00100010004001020004004060400b000408102040800081005600020000000004110000040000000400000806002100102836a0a000801000400080000a0c000431101001080021002002400800000a480001a000104200050c82000200100530000000080000000001000000010c0800801204008000015400800800000000104040008800020220023404988204b80010208c80602100000888220c90008402400500089180008042200040410000000003503180524200810000065050040080020312102009000000000800202046010030048a00401003480004288000681100000000000004000000020000940002320180200000110431442120000080000100510000040040080000004114008000091020492000100008c8044010088009000900000110011000000000480000010000000000c00824000000208a00000000002000002028c40002880000800002100088040000000020c000000008040002008802200102c045201013000450020901000014000000900000090000201000048146020000080021004042000000000060900448020020000000a40421801000202c11000504610400200020800120000809000002012405000400080300000000000000400001020102280140080419a000284004400000048090324012000054024640c00000054000000000100080000b00400200020000a000000a1040110045040a180030103410000202800822820040000180000442208020044011007202004400000100241002210180000400000010000000440200180100000010008801448006010004003080014000000000013010100000100008000c0040400800028025006084406002081241c400010000031001040000000000500001110200080002c105411008000600a224290c0280000140030208010088008a000008020000000c02000288050022208490021800100008008116400580a0080004000408100a400028104000000000a0048c404010020081280004000010244400a004120001420400902400286000000090040010000018a2408a0041008400a080118010000040303802100a00400801004008122801009a002000502018008500200080021000003180200084004c34291000040422901060400001820808000000000008800800049000112c00100c080000001000010008004608000020040488004001200010000050041880200b2200990000001100010610010000000018000440000080000000224010202810801000204812800231040c01204000080084000020010400003400400100502200288100010012002000604000000021000010400000000014008801410044084008549a044912000600000220418160090104000008011500000102001180228240102c10048820000820110100401100020000000004040000002000008005040c214000000000001080000900200000000082a00004200000400410000048102001002150408040200090440402000000080b0280002046080200810001000500000000089000826000012c02806058044c8044241100000114888001001000081420a000020803472004b00804066002010000032c0410120842021041000102020000d08c81c002010290080c82080100050000250010000600806000e00300400320000121800040000040000c4045026004008000010400440820101202318508288310800060260802090000884220100b2080002142010000c040043001008000290904a40000000002448000880000090204000a0180000098205424800814002801840000900000640012008020000902080004001000020480080204114401018201400041300000408900ac1200034481008424040801288952e0000441122148002009420090012600200810300001810040042000000002106080006800828022000018000004000002081004400040900009001428100240042003112000304c1022200042000000411000400040c000048124488080040020410000400004032000000044002200207c1c8c404400088000000c0108018400024460004841000000200000840021c20000000000805012208800001a2000000041812c0080088a0061002002002480409048408800040081010040230004001012a06014800930080000230010200040089002001008500100ca200280134009400002e000420010001440580010000120000840100404000000e0140be500b308008022110080c60800401000382080000080c510100052a100008400000c200000001a2005004020000000000000000110000090008010042004240000100010048028020000000028000012080000002440040004080002000008012082886048800000000880800040120002200100055000011810882040100904400310410008822006091200808201444000010040020044040008010081040000011000a00042004124040028000304018001812020402080402202001008019042100008020020906000804080000011060000004002000000004842209061c0004104041008001408c00100042400100020040800020080001000004101090a10000080015280000000008004800400851042180601500000040a4012208000001600060008c280c40088000208044012001020000020400221008400000004405040041200885c0c00830410002142002c0800004000000000018020800008080006002000000d80000040040001000000008800020001000802980020000016000024004000048012000000000040000008020100020401000840801403040980001400000010010a0000200008810200100000840000000202302c00000040000040000400958000000000420020040440000040801010000008056000820000000c2000000180090808400106408040000000a001800010000010410000040000858004040000019000c2020010040800820a0800c80240020002c0004208000a020000000258801444090340021014000400000000040021200802008400238121000102000000080000800000c006c806b10009204c0400200020000200830808002000082000a006200000289800580000040021480c20c901088a54000000401428820040000200000208000100200024002008034810e000004805000e20c00000140000014800000041004800040006030010000084410000001082080820000004000400820004090004024402098050022001000500420498000842481801110080005000008800000050041242000400110000000004000002000008000600000400220002000000104104000009c01c02414a8000012064100200441000202000000000028002004c000b0008101000000810104000440220000000014001800020080000140200900000000000000024100000001840001a200000840245100100044640c1040004100000000004880200260104004400013d1000000000020008224021080082008020000000908100148340080004008000008000400040800200084630000000000000000080100008182400148c000770001000902440020000004002000080008800000000940190000000180880040002001100500800000000802200000000010000820801100002240828604010200500000000209e26218004008400200000c0009244000041803002820000024000230900148800004100000001a151001011100801000000000042300210021000250402008006200184000000819020890140002400002108400400000814c0050022010808c03000200100490010e400200022080220040001008140008011800220040040800080500000086044200000002200000008200800050001000031008000060900c00002000106400000190020002020002094000004c000010240001200800004000020000000040000a308000800802006c090020800880804088000830100810400003a402100800020681020508000510000000000000408008000042880020200000002000080040405220100480080000890008420200000002100401200400c004102328010080220080112100000100261241000001020800020008008210003080002400001002810201803582114080810004400414009048001080142d002042080280000008041040060061110232008088000100400070500202080000000002408040840002800200080000440120180800002002020004000020080442114408200010c000040000802c400084100400000041801001008000c022004084002001e0000000030c0008000000001109110000020000000000c01218101000802001310000022008040230000402000001000826600020810400146100082880040400401c00000040000008008000000000000000010400408130400010008008420804800608000240418180880000000008080206002318064000000100024000000420000029000008000200200800880820d021a010000100002200000400240410100000292400006008004c40a21c00021800040100288030440010080000004108280824c0032002630000000400500a0044001038211020010008001000000000330448053000a020091c08160000000400028480500840008092000080420021000800000044400010020014180b1004004022090021800040020018002400000002000000420000004800140490340019801000041102888e80200a400012000893200c020820001080080800000100200020020000000002000c02008a000100208000004890003224000a60200420000001005004102600000428008098010045002011004801000810000010000246108044410a9000900000822800110001002000000108b1048006000004000020000000403020800080800c00030080008002c10003402200e01c01050810280010100180040000018002800020040040400004602808010002021010080088010c80030021602800000080a4480000110004605000440070820000015008002000000d0008240906241084000010010400802040302000000040010000840001100001a004000082111000400000001001010008051010804400880080104804000001070000004003000004000000400920c820200300000822000000008036408030841302040010010124081208022100400840023000001000012000800800002b800100500000000000400000005000010000b2c4002000000200201048020043c7000000004001a01a2404000052084000010400220d0800000202008000080000650061000221120010000020410000022008000180000000080000440002000000020808002480840b02040212200220c40000410048100006000000102000000001830800008000004090000ca0401a8004140000000020001202000006784220102180800000004080000900200080800100080000880100200010000000004100001005080000000000000006409040124640880000092c511420809020042240008100190000000a4400304020860850080062008000018200c090008000400002201724144210000010c4540400108840008000000080080088e092002000330001810802022c00000206004380221010081006900001000200901100000040100001682400400000010c082000808000c001000040221004240400040c000010419000c00080088100e804000000204412000000429010000202180000c000120008000140040100030102400800000220084024000000980808008088000041060010210800000401641000000002000002400042028002044822419800880000000100000000008020004000001000402024000020000100000009000889048040000000200000200210c1000004a00201180010200207000010040410018c00000603008088200030280cb00100020000000080904080010000c020a081110000040200210c08000000600280a0010001080000000014018008a824000121c00322400060280208d0b0044190004040024400a80900490010e0000004000089128080200410000880040110000010020816000010400100008000040020010400042021180000204004201106142001002004010009240021002041904000590900000000000040041081012008300304c012090202088000a54000444018200006000810010028046883000808010010c02080004588008000025000400810000c800c4010448001000000009002080000211210402000080080800048008048001041800000000184200400b0800000001000500408001048000100108008000000024000000000400200268001000020a2000208100200000020994000000002008200000000020081182440300000000215004800008040a00000000a02041002100044000000000064100e2000b220800000100028400804800005080001380200200041000000100010021420008c1084002000000408002201820010104010100000442040201180004022044000000800204100104000020020000008000403001800a0030880040600004900094002800018201800000026600006006a000030008410440012008002684000000080849000000000080204818000004c00000041060080184c085200001051210000001000012a51100000100500000500200204120430a008080000000021021008008106480000c0408020000000101c40800000081400000020088c8080201208080004a042008400210111040850401024008080040002c2200000040204000001000401005180d801842200104000040200000080008000263020000522200a001000402881484082000500020030004040800100806004080200001c00048080003800404000002008102122000810228600000018024000001002c089004a080000000004008440808440001b210000801040048200852200200022012024002009086e0000050c0011000801000000142008300200008400021805000840a00000220000000221085000011000202104000800801002000420100500c10041000801208c0282000030040000088030401000418201100800023a0081802804000800000a10401200020090405022084004400208001c004000000000a4000028100248144890030410040400240020002896228204000500004c036480140001020c400040022001b0d8000102180004000004a102000040c9048001918001602000400000401000100048020800040088080000a8a2241000000412000120008060010020444008400a0000044804210010200840020000008001004018000812030080e001808000024001100040020020000022402100104808000008080003017004002304000680a300400e00e1002084400050220830420c8000008a004000400020102028000004c002020606209008011002045100020444000010100606000042000214002010100200a0002006408010440c20800104240200803202080002810301082a00010040202200001008088008804000110448b00801201100020420024004080090448000c411c4000200000084c500080120c40a2000200200000270008a081000c00c00180028001209200018ac04482208000020014501400402012400a00001120208400500e14810010c08424081440000280880010180020204008000400040200a100000d05228100a00080081c4001003100012005000400b000400001010200681080c006204122118010000402409853002000200100088242401020008000026088010000401420c110c00490300180082200208000080200052009008000824009000490040401020102204000000100c03000000100c809145000c0002040052000080024420180900200021060000080060111400000004202205008280400500a200d000000000104800041001030100006000011640c00000001140000102060128800048e124920080082020000a4400088802020004048104000200045441080122c10200028408c30a600001001820001000008420000212040000080060902008098000280000000000106280804a00a0005018000a00000102c008008e00400103480000000002d080220000404800242042250140220a4018002000010002010010e008810000000040103601800009000650100428422001104002004000000000400020802300000100000004808800040240182100c826209180014210020000888004010012004020c304092008004020100200f8420000100000148000028000468020c000104001241000000280044110050104620c000409804400240180008000200000010530102048000004000100201000184002364000c100100000040624020066001040804002200009400001000000004054000e0c0008200004800800002400004088000100000882001a8800008900403200000006080004010000801000100241000000000c00021094200c06c00100000202010040080060000002002004000200002002482240100200000000030040002015000000900000000200c000810200080400002040026010000008021208002090324800488a0002010015002001000020000820404884000618100000005c020400002000244180000080028000000122080022203008008420010006601000800300880000c242100010000000000b0000804003000080000210804003342c02c020018000820000000000080000000011040a0400008010000200080000041000000009920100000008810000010000c008082008030029801058021400088a190101001008020a002202600000c20500c0010000540080000002000401a0080021804d000010040201000020800c4104080008200050001005000481028000608e008000000c1c010421081817020006811000008020108506020210000000020000013604801000412040000080024008096000800000000081000001200001100400000228262401102002c082c46005041000000280a00000040000200010090800406000009020001487a20400400010000081000001080080090c6000000000064610089001081801000c08a10440240010c4200480700600000040001000040a4414020004300400000000000410200000000080000c0108050000001808010c0061000082001000400400003001001020000000c180081004100100028060008048800005048102c03200c1050000100001800000280400000000000011418030028010800000808006100004001244000024200040000011900800008200200100b0003010008000002c80008084064000090004000408200004404881046804200420210048204080848001208000601010080900401021011000200d00002000411401800100b00010060000000445000000200100c001010c0800205280026000040000001008d8000410030000020089000042a08000620b018000020050000480004100000004370850880002404502000802000c8000a00004880091a210049004c02020a40c4800a011800009100403008108022000004100040000040801009500008001000024040802100180088200018008570600104084040240a0008002210100a881020020102f0200d00000000020000064003801002000104308020800000020820040004200040020900801960102054001180004020400004000080404201800a0042000000818000404600043400c80040524200200002004001804040080110208030000000024028204900200000000802090000081120400120008020100000022020000008e08100080040041280020001010a00120808000840004406304418010005830000089002280000640014001120001044040002002000002000840c0008840018015040000000040060c0800040a80a0802000020080008008002010000a20200000020080508002030882000836230048002000000880800000800040041048200104000004000000020102000000000840402123060000008020a00060000821112824008000400402110120482308000480002060018010003002000880010002e0080000004000091045002800900484002040021800010000000001080080400018200800001020830080000200048040a004640090100c220401000c004400402001900000a2000112004082020000c04260c2c00118348a00a03880004600240200000100046010020000040142000100200622401001403140301804484004400a20000800080300c0840841100030408d08a18801080004003004092244200000208200020200100210500000020088020040040018020008821000004800060000000004000010009800445b8200868001400080116008800410a0800000001010408141800a0540100890002023001000840012408d18080000001810044200281100080002821a000901001220408100408248000222088000200000004080000000000c4490100000208c0400140044000000820004000012002300208400060000012811440880820020000800000080480040440002018218080012004004000004820488000200120009022120014030020c000401412c50200010000500440200022010068402020000122000000100a004a00000000180400080000088030000008001141140010600400c4a0000120802820000080120206400030802400001800000000244200090200400c010850021c70800008200800200020909802040100000024000001040000000000001000800000000204000000000408004000200000d008020043881004000000000406401400028410000804203a01024830e008100810110c2011000504400000000200820108034002044200002000041000500020140480040020000080004110000800001000024000a0460400112001000480000000ca4c0002020000c824001200820010000180100180400080410210c22051001240d08000100700000000020010010004030080840020000000004401022022000000000010000000009e0028180081202002004012000c015008001000002a000000800000000000000000030000040440b96104008818030040200800100002080084260002021006a600000d0000102000c01000083824010000810108c02010800000208080100000001c10c000040202031004400000218001008c00040200040040224122208100000023000724000100480222010000033084190008000605081480000080000080000090011000000000344080000810000220428004000404008834002a400000000022088080000a280401104091202020088508060202059900019002c000044000c1080044080000040210044000210340501562280030168048000000040002200000208900100c0200222000000000c0500200200850009c48041000202308850200019100000040012009000000822801100000200680120008100020001800600480108201424080430000aa12040161000000226000200100000101000000400400120020280423200884901402040214000442a00000010080200110400a1420200102118004004400000044002240119008200280000040080204a00019201014001802000804000130000861a00
private def highMask : ℕ := 0xfffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffeffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffebfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff9ffffffffffff7ffffffffffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffff7ffffffbffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffbfffffffffdffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffbffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffffbfffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffefffffffbffffffffffffffffffeffff7fffffffffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbffffffff7fffffeffff7fefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffdfffffffffffffffdfffdffffffffffffdfbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffdfffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbffffffffffbfffffffefffffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffdfffffffffffffffffffffffffffbfffffffffffffffffefffffdfffffffffffffffffffdfffffbffffffffffffffffffefffffffffffffffffffffffeffffffffffffffffffffffefffefffffffffffffffff7fffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffbffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffdfffffffffdffffffffffffff7fffffefffffffffff7dfffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfeffffffffffbffffffffffffffffffdfffffffffeffffffffbfffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffdffffffedfffffffffffffffffffffffffffffffffffffefffffeeffefffffffffff7ffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffbfffff7ffffffffffffffffffffffffefffffffffffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffdffffcfff7fffffdfffffefffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffeffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffdfffffffffffffffffffffffffffffffffffdfffff7bfffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdeffffffffffdffefffffffffffffffffffffffffffffffffbffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffeffffffffffffffffff5ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffefffefffffffffff7ffffffffbffffffffffffbffffffffffffff7ffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffffffffbfffffffffbfffffffffffefffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffeffffffffffffffffffffffffff7fdffffffeffffffffffffdffffffffffffffff7fffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffff7fffffffffffff7fffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffeffffffffffffffff7ffffffefffffffffffffffffffffffffffffffffffffffffffffffffffbfffffefffffffffffffffdffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdfefffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffdffbffffffdfffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffffff7fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffbfffffffffffffdfffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbff7ffffffffffffffffbfffffffffffffffffeefffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffbffeffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffcffffffffdfffffedffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffbffffffffffffffff7fffbfffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffff7ffffffffffffffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffefbfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7fffff7fffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbfdffffffffffffffffeffffbdffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdff7fffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffff7fff5fffeffffffffffffffffffffffffffffffffffffffffeffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffbf7ffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdffffffff7fffffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffbfffffffffffefffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffdff7fffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffffffffffffffffffbff7ffffffffffffffffffffffffffffffdfbfffbfcfffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffe7ffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffeffffff7fffbffffffbfffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffffffefffffffffffffffffffffffffffffffffefffffffbffffff7fbffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffeffffffffffffffffbffffffffffffffffffffffffffbfffffffe7fffff7ffdfffffffffffffffbfffdffffffffffffffffffffeffffffffffffff7ffffffffffffffffffffffffffffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffbffffffffffffffffffffbfffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffdfffffffffffdfffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffdfff7ffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ff7fefffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffff3ffffffffffffffeffffffffffffffffffffffffeffffffffffffffffffbfffffffffff7ffffffffffffffffffffffffbffffffffffff7fffffffffffeffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffffdfffeffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffdfffff7ffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffeffffbffffffffffffffff7fffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffff7fffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffff6ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffdfffffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffdffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffefffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffff7fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffff7ffeff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffbffffffff7ffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbeffffffefffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffdffffffffffffff7ffffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffbffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffff7ffffffffefffffffffffbfffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffbfffffefffffffffffff7ff7fffefffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffffffffbfffbfffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffdffffebffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffdffffffffffffffffffffffffdfffffbffffffffffbfffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffbfffffbffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffffffffffffffffff3fffbfffffffffffffffffffffffff7fffffefffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffefffffffffffdffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffeffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffefffffffffffffbfff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffefffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffeffffffffffefffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffbffffffffffff7fffffffdffdefffffffffffffffffffbffffffffffffffffffffffffffffffe7ffffffffeffffffffffffffffffffffffffdffeffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffbffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff3fdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffefffffffffffffffefffffffffff7ffffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffefffffdffffffffffffbffffffffffffdffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbffffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffbffffffbffffffffffffdffffff9fffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7fffffdffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffbfffffffffffffffffdfffffffffffffffedffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffdfffffff7ffdfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdf7ffffffdffffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7dffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffffffdfbfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbf7fdffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffdfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffeffffffffffffffffdffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffffffffffffffffeffffffffffffffbfffbffffffffffffffffffffffffffffffffffffefffffffeffbffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7feffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffefffe7fffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbffbfffffffffffdffffffffbfffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdfffffffffffffffffffffffefffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffbfffffffbffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdff7fffffffffffffffffffffffffbfffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7fffffffffffffffffffffffffffffffffffaffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffefffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7ffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbffbffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffff7ffffffbfffff7fffffffffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbf77ffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffeffffffefffffffffffffeffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbbffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffdfffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffdffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffff7fffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7ffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffedffffffffffeffffffffffffffffffffffffffffdffffffffffffffffffffffffffbff7fffffffffffffffffffffffffffffffffffeffff7fffdffffffbffff7fffffefffffffffffffffffffffffffff7feffffffffffffffffffffffffffffffdfbffffffdfffffffffffffffffdffffffffffffdfffffffffbffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffff77ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffefffffffff7ffffffffffffffdffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffdffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffdffffffffffefffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffeffdf7ffffffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffff7ffffffffffdffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffbfffffffffffeffffffffffdfffffffffffffff5ffffeffffffffffffff7efffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffbfffbffffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffbffffffffffbffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfbfffffffffffffffdffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffdffffffff7fffdfffffffffffffffffeffff7fffbfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7feffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffd7ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdfffdffffffffffffff7fffffffffffffffffffffffdfffbf7fffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffdffffffff7fffffffdfffffffffffffbffffffffffffffffffffffbffffffffeffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffff7fffffffffffffeffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7fffffffffffffffffffffffdfffff7ffffffffffffffffffffffffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffefffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffbfffff7fffbffffffffffdfffffffffffffffffffffffffffffffffbffffffbfffff7ffffff7fffffffffffffffffffffffffffffffbfffffffffdffdfffffffffffffffffffffffffffffffefffffffffffff7ffffffffffdfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffff77ff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffff7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdf7fffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffeffffffffffffffffffffffffffbffffffffffff7fffffffffffefffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffdffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffffffffffffffffffffff7fffffffffffffff7ffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffeffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffbffbfffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffffffffffffffffffbfffff7fffff7ffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffeffbfffffbfffffffffdfffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffdffeffffffffffffffffffdffffffffefffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffff7ffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefdffffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffbfffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdffffffffffffffffffffffffbffffffffffffffffffffffffdfffeffffbfefffffffffffffff7ffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7fffff7ffffffbfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffff7fffbfffffffffffffffffffffffffffffffffff3fefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdff7ffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffbffffffffdffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffbfffffffffff7fffffffffffffffffffffffffffffdfffffffffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbffffffff7fffffffbfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffdbfffbffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffffffffffffffffdfffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffdffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffff7ffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffff7fffffffffffffffffffffffffbfffffffffff7fffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffffffffdfffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffeffffffffffefffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffff7ffffffffffffffebffffffffffffff7effffffffffffffffffffefffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffffffffffffffefffffffffffdffffffffffffffffffffffffffffffffdfffbfffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffdfffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffeffffffffffffffffdfffffffffff7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffdfffffffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffff7ffffffffdfffffffeffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffeffffffffffffeffffffdfffffffffffffffffffffffffffffffff9fffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffffffffffdfffffffffffffeffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffffffffffeffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffffffeffffffff7fffffffffffffffffffffffffeffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7fffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffdbfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff3fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffdffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdffffffffffffffffffffffefffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffbffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffbfffdffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbffffffffffffffdffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffeffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffebffffffffeffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffffbfffffffffffffffffffffffffffffffffffefdffffffffffefffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fff7fffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffeffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffefffffffffbfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffff7ffffffffffeffff7ffffffffff7fffffffffdffffdffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdffffffffffffffefffffffeffbfffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fff7fffffffffbfffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffbffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffbfffffff7fffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffff3fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffff7ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7dffb7ffffffffffffefffffffff7ffffffffeffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdffeffffbfffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffbfffbfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffdfffffffffffffffffeffffffffdffbffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffffefffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffff7ffdffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffff7fffffffbfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffffdffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffbffffffffffffffff7fffffffffffffffffffffeffffffffffffffeffffffffffedffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffbffdffff7fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffdffffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffeffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbdfffffdffffffffffffffffffffffffffffffffffffffbbfeffffffffffffffffffffff9ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdfdffffffffffffffffbffffffffffffffffffffffffdffffffffffffffffdffffffffffffffffff7ffffffffffdfffffffffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffbfff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffbffffffffffeffffffffffffffffffffdfffffbffffffffffffffffbffffffffffff7fffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffffff7fffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffeffffffbffffffffffffdfffffffffffffff7ffffffffffffffff7fffffeffffffffffffffffffffbfdfffffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffbfffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff7ffffffffffffffffffffffefffd7ffffffffffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffefefffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffbfffffffffffffffffffefffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffff7fffffffffffffffffffffffffff7ffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7fffffefffffffffffffffffffffffffff7fffffffdffffffffffffffeffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffbfffffffffffffeffbffffffff7ffffffffffeffffffffffffffffffffffffffffffffffffffeffff7ffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffbfffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffffffffffdff7fffffffffffffbff3fffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffbffffffbfffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffff7ffffffffffffffbfffdffffffffeffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffbffefffeffffffffffffffffffbfffffffffffffffffffffffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffbffffffffffeffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffdffeffffffbdffffffffffffffffef7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbf7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffbfffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffdffffffffffffffffffffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffd7fffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfffeffffffefbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffbfffffffffffffffffffefffffffffffffefffffbfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefff7ffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffff7fffffffefffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdfffffffffffffffffffbfffffefffffffffffffffffffffffffffffffffffffffeffdffffffffeffffffbffffffffffdffffffffffffffeffffffffffbbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffdfffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffff7fff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfff7ffffffffffffffffdffffeffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffdffefffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffff7fffffffffffffffeffefffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffbfffbffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffeffffffdfffffffffffffffefbffffffffffffffffffffffffffffffbffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffff7ffffffffffbffbffbfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffefffffffffffffeffffffffffffffffffefffbffffffffdffffffffffffffffffffbfffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff3ffffffffffffffffdffffffffffffffffffeffffffffbfffffffefffffeffbffdfffffffffffffffffffffffdffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffbfffffffffbffffffffffff7ffffbfffffffffffffffffffffffdffffffffffeffffffffff7ffffffffffffffffffffffffffffffffff7ffffffffffefffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfefffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffefffffffffffffdfffffffffffbffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffeffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffffffffffffdfffffffffffffffffffeffff7fffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7fffeffffeffffffffffffffffffffffefffffffffffffffffffffffbfffffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbffffffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffdffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdbfffffffffffffffefffffffffefffffffffffffffff7ffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffbfffffffffffdffffffffffbffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7ffffdfffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffefffdffffffffffffffffefffffffffff7ffbffffffffffffffffbfffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7ffffffffeffffffffffffbffffffffffffffffffffeffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffbfffffffffffffffffbfffffffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffeff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffffffffefff7ffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffdffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffedffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffefffbfffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffbfffffffffbffffffffffffffffffffffffffffbfffffffbfbffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffe7ffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffbffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffd7fffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffff7ffffffffffffffffffffffffffdffffddffeffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffeffffffffffffffffffffff7fffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffbfffbfffffffdffffffffffffffffffffffffffefffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffbfffffffffffffffbfffffffffffffffffff7fffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffff7fffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbf7fffffdffffefffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffff3ffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffdfffffffffffffffefffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffffff7ffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffdffbfffdffdffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffeffff7ffffffffffffffffffffffffff7ffffeffefffffffffffffffffffffffdfffffffffffffff7ffff7ffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff7ffffffffffffdffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffdfffffffffffffffeff7ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffdffffffffbfffeffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffefffffffffffffffffffffffffffffffffffffffeffbffffffffffff7fffffffdfffffffffff7fffffffffffffffffbfffffffefffffeffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffdffffff7ffffffffffffffffffffdfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffff7fffffffffffffff7ffffffffffdfffffffffffffff7ffffffffffffffffffffffffbfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffbf7fffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffbfffeffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffdffffffffffffffeffff7fffffffffffffffffffffffffffffffffffeffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7bfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbfffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdffefdfffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7fffffffffbfefffffffffeffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffff7fffffffffffffffffffffeffbffffffffffffffffffffffffffffdfffffffeffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffffdfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffdffff7ffffdfffffffffffffffffffffffffffffffffffffffffffef7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffdfffffffffffffffffffffffffffffffeffffbffffffffffffffffffffffffffffffffffffffff7ffffffffffffffeffffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffeffffffdfffffffffffffdffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbffeffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffbfffffffff7ffffffbfffffffffffffffffffffbffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffefeffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff3fffffffffffffffffffffffffffffffff7fffef7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffeffffffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffdffffffffffff7fffffffff7fff7fffff7ffffefffffffffff7ffffffffffffffffffffffffffffffffffbfffff7ffffffffefffffffffffffffffffeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffbffffffffffffffffedfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffffffffffffffffffffffff7fdffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffeffffffdffffffffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefeffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffefffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffdffffffffffffffff7fffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdffffffefff7fffffffffffffffffffffeffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffefff7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfff7ffffffffbffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdff7ffbffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff9fff7fffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffffffeffffffdfffffffffffffffffffffffff7ffffffffffffffff7fffffffff7fefffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffff7ffffefffffffffffffffefffffffffffffffffffdffffffffffffffffffffffffffdfffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffffbfffffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffff3fffffffffffffffffffffffedffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7ffffffffffff7fffffffffeffffffffffffffffffffffdfffffffffbffff7fd7fffffefffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffcffffffffffffdffffffffffffffffffffffbffffffffffffffffffefffffdffffffffffffffffffffffffffdfffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdff7fffffffffffffffffff7ffffffffffffffffffffdfffffffffffffbffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7effffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffffbffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbffffffffff7fffffffeffdfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fffffffffffffffffffffffffbfffffffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7fffffefff7ffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffdfffefff77ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffcffffffffffffff7ffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffedffffffffffffdffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffdfffffffffffffffbfffffffffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffbfffff7fffffffffffefffffffffffffffff7fffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffff7fffbfffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbffffffffefff7fffbfefffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffff7bfffdffffffffffffffffffffffbffffffffffffffffffffdffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffffffefffffffffff7fffffffffbffffffffffffffffefffffff7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff9ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffefffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffefffffffffffdfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff9fffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdffffffff7ffffffffffffffffffffffffff7fffffffffffffffffdfffdffefffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffeffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffdfff7ffffbfffffffffffffbffffffffdfff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffbffffffffdffffffffffffffffffffffffffffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffbfffffffffffffffefffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffff7ffffffffffffffdfffbffffffffffffffeffffffffdffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefdffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdffff7ffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffeffbfffffffffdfffdef7ffffffffffffffffffffffffffffffffffff7ffffffbffffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbbfffffffffffffffffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffff77fffffeffffffffffffffff7ffffffffffffffffffffefffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffdfffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffedf9ffffffffffdffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffff7fffffffffffffbfffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffafffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffbfffff7ffffffffffbf7ffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffefffffffbfffffffefffffffffffffffffffffffffbfffbfffffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffdfffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbffffffdffffffffffffffffffffffffff7ffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffff7ffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffbfffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffff7fffffffffffffffffffffffffffffff7fffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffcfdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffefffffbfffff7ffffffffffffffff7fffffff7fffffffff7fffffffffffffffffffffffffffffffdfffffbfffffffffdfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffeffffffffdffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffffffffffff7f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdfffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffefffffffffdffff7feffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffbfffffeffffbffffff7f7fffffffffffffffffffffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffeffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffffffffdff9fffbffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffefffffffffffffffffffff7bffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbfffffffdffffffffffffffffff7fffff7ffffffffffffffffffffffdffffffffdfffffffffffffffdfffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffbffffffffffffffffffffffffffffffffbffffffffffffffffffdfffffffffffffeffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffbffffff7fffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7fdfbffffffffffffffffffffffffbff7ffffffff7fffffffffffffdffffffffffffffffffffffbffffbfffeffffffffffffbfffffffffffffffdffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffefffffffff7fffeffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffbffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7ffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffff7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfeffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdfffffefffffffffffffffffdfffffffffffffffbffffffffffffffefffffffffffffffeffff7ffffff7ffffffffffffffffffdfffffffffffffff7fffffffffffffffffffffeffffffffffffffff7fdffffffffffdffffffffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffffffffffffffffefffff5fffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffebfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbffffffffffffff7fffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffbffffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffff7fffefffdffefffebfffffffdefeffffffffffffffffdffffffffffffffffffffffffffff7ffffffffffffefffffffffeffdfffefffffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffeffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffff7fffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffbfefffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7fffbffffffbfffbffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffdbffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffbfffffffffffffffffffffffffffffffffffffbfffffdfffefffffffffffffffffffffffffffffffffffffffffffff7fffdffbfffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffbfffdfffffffff7ffffffffffffffffffffffffffffffbffffffffffff7fffdfffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffeffffffffffffffffffafbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbffffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfffffffffffffffffffffdfffffffffedbffffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbfffffffffffffeefffffffffffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffbfffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdffffff7ffffff7ffffff7fffffffffffffbfffdfffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffef7fffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfdfffdff7ffffffffffffffffffffffffffffffffffff7ffffffbffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7ffeffffffffffffffffffdffffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffffffffeffffffffffdfffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffefffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffbffffff7fffffffffffffffffffffffbffffffffffffffffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdefffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffff7fffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffdfdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffdffffffffffffffffffff7fffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffffffffffffffffffdffffff7fffffffffffffffffffff7ffffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffffffffbffffffffffffbfffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffefffefffffefffffffffffffbffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffefffbfffbffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbfffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffefffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdfffffffff7fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdfffffffffffffffffffffff7ffbffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbfffffffffffffffbffffffffffffffffffffffffffff7ffffffffffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffdfffffbffefffffffffffffffffffffffffffffbff7ffffff7ffbffffffffffffffffffffdfff7ffffffffffffffffffffffffffff7fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbfffffffffdffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffdffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffdffffffffffffbfffffffffffffeffffffffffffffffffffffffffffffeffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdfeffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbfffffffff7dfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffff7efffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffbefffffffffffffffffffcfff7fbdfffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffeffffffffffffffff7fffdffffffffffdfdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffff7ffff7fffffffffffffeffffffffffffffffffbfffffffffbfefffffffffffffffdfffffffffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffff7ffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffeffffffefffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7ffffffffffefffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7ffffffffffffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffbffffffffffff7fffffffffffffffeffdfffeffffffffffffffffffffffdffffffffffffbffffffffffffffffffffefffffffffff7fffffffffffffffffdfffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfff7fffffffffffffffffffffffffffbfffffffffffffdfffffffffdffffffffffffffffffffffbff7fffffffffffffffffffffff7ffffffffffffffffffdfffffffffafffffffffffffffffffefffffffeffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeeffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffdfffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffeffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffff7ffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffdffffffffffbf7fffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7fffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedfffffffffffdfffffbffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffbfffffffffffffffffffffffffcfbffffffffffffffff7fffffffffffffffffffffffffefffffffffeffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ff7fffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffffff7fefffffbfffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdffffffffff7fffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffdfffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffffeffffefffffeffffffffdfffffffeffffffffffffcffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffefffffffffdffffffffffff7fffbf7ffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffbffffffffffff7fffffffffffeffdffffffefffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffbbfffffffffffffffffffff7ffffffffffffffffbffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffff7ffffffffffffffdfffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffd7fdffffffffffffffffefffffffffffffffffffffffff7fffffffffbffffffffffbffffffffffff7ffffffffffffffffffffbfffffffffffffeeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffcffffffffffffffffeffffffffffffffffffffefffffffefffffffffeffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffff7ffffdfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbffffffefffffffffffffffffffffffefffffffffffffffff7fffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffefdffffffffffdfffffffffffffffbfff7ffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffeffffffffff7fffffefffffffffffffffbfffefff7fffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffeffffffffffffffffefffffffffffffffff7efffffffeffeffffffffffffffffffffffdffffffffffffffff7ffffffdfffdf7ffffffffffdffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffff9fffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffeffffffff7fffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffff7ffffffffffeffffffffffffffffffffffffffdffffffffffffefffbffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffbffffffffffffefffffff7f7fffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffff7fffffffdfbfffffffffffffffffff7fffffffffffffffffffffeffffffffffffeffffffbffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffbffffffffffffffffffffffffff7ffffffffdfffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffff7fffffcffffffffffffffffffffffdfffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffddffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffddffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffefffffff

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1285554176+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1285554176+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 3931 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1285554176+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1285554176+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1285554176 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
