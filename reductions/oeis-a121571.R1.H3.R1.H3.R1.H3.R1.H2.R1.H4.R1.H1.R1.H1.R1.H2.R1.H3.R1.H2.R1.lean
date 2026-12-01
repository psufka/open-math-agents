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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x2811000080000808380c00226080400814400000200100410100041014000802102023080000900080000400440400010400000001140808006440020000440e00000083040024030000000800801804001000401200800600000030081204016002304004800000060040010000010031804020028010a0c00000090000023004040000300c00240020100082802000001400010009201000180040234420014810002081800d22488480004c000211210c0080080e04900410600000000180040004000090048400002108002311804400400820400024000054c00040086004210002003000080020000418421002000001002d00082400701080200001000000200401200200450a0000100008020120820824040100406000008000880024044050805095000432040000e0804400820000000002012c000001083080010d00c10090302480014188020000014400409010000000240000c100020500050020c4001200000800e000842001c004000800001800090480104808808110000e008000045010808000000800008800000000040080104324070008140034c812001a40862102000a8400880483000000c000000000004400020400802000000000100800280100200008504002200000ce0800001800044000042200000010010c0012000400524010824000000000100ec06001124002000001000840004112202022008802208000204800501000600008200400801008000300100200001010010000004202430210004003001140040d2400024040181a004000185000400c80040024000040000040400060210108000a000e28009100a100008080000000000008008000001040010000000080094501212010002404c600812000004881118080010040200004800000508a0510000801074100011004a0110014980838000000000080000080000420004000020000080202000008410000c0000010000400030299000006284000004500200030410020002000000004400c000010804008000100a8080000222001220002000000304080000140400100040910480000410002b01c600030452a02800cd1280404025080000101000244000000211a80080001180210000004810020084002001001240500000440018c00000800880043004020200c0088042003008108a000000088a42100c23200300000001110040041804001000809400401008000040240020000048140208400a881626001000001000c0000000207000008113081020000181c2c3624801021800140104100010064000041002102002101000100008080200900008026000119000424101080880182320000091008800100090000000004014000016802001138080418302400a081120028090240802400800100028270809081000940140180830804400300000840481000000008001220800808420400100088a063000208000400080040000040000000000000800044120180d000003a180004004842000106002240004060022825092000000000028040820946000100100408070000100818040820210001008022400030004004482016049800801a0081800400024010020000021580200b80410a100500000c0002880008e200900000000000a010408000000381080000008001202010000000004000048002c11004000a00000001110808014202002a8082180004208002020002004282000100019000e002600040801884002080440004804000005804800012101244016021022040020048004004002880000800000152400000006000208010488000049240018000010240420000882004a073c8c00203c1220180901020402810000004081000084900012040808458825101008000280c2000800000200000000c80802080001b10080220800900401000012044181004000400000040a000c480000020c22000000a4008a10004104546048000000d00221810020040060003000100400002000000480040029008898000213081a0a004000800002000400181a804880240002020220004030108000c400021800000840000000008800000060000062080000040100800000000800082000000000010414020208001281102000000010020012060000a00012008807400050a180041402020403000882000010208800044000000d010000000002a040004400804080060401000a9204004028481084021004400a000100210000c008080810200000200800040080088800001028400040010040a00000700263000005068081013000a00002200c1804089000848004c00000100000c22040410411050ac00020090588822002003004124600018008402063404080011030220201c20042000000024000c4083004208004280a401038c020070000400c40000004004800520128010c8840942000208400a48001120000048001008000000040800800301046140380400814030401804c0004222d0004202a10222404840005a12002a00000002208000c0102040000258000004080004002200200c10002d048008001c0018008003018620c100202c0dc20182200900004100a000000180420040828054105002058004a002020401004442065881380700080010008010014001101044001280b0000044220004b0680040a48100488280042808c11340a185000086004004222100610404040020022040006020001480002c10100100840000000018000040a40400040400202c002080a000110019008000008090000042100000000030245037000383422004281100808910210800140026102000008206042240687004020004104088800004842401806010200101e040083018880281420004140004805090808801b02a122401142084002000048082400160100081000000008207000a030c01001806022281008880200320018a820002400040040000202102204493009c81450100008100800090200000011460404400480808b024000c209002004400000104000080200580402006202000828445801004003180300000080491060000080000002400000080402102224b0244a0240002420006004020080901208002100000a1040480000520502600a01000d1240001084601c08042248900000200402020b113000020090881000122010808400200800204022200001008004000810011800000821000102802408a81000000001141000000100201000804080000080080028000000081004801110289100020020080130040a068004110182050100010010002000200808c00200050808000090100000c844800000000004400200010000864400b02200200448012201000b8300220020050020004000000000000000c8285001000288a000200806003002101001040820080c40100c1040082a00010040804400000000200000010004000c40540080100d000001105488006101830010020101002088014000000000001c81002100044010c010082000000821c1020008000620110100801004202a040804042020010000000400000000500101181080280020020080844000410200a00090011000004022024720218c0200420200000040201024028001801000600408200090880100000040001294080800400500802d108980005088180244308800011040000218000000010100c1114010b0001400400020908208284022420000800000011300104000020800082092004202000000210460d000802800101080000010000320000040009809002002064000200000400180200000841000220210082101085000084200624200020044802005000080084380110800c604000800000002080002100000020020541000010001000080000400060000808000800008408000c000000800c4100400010040240421080000046180006800020021020081000020008819000520000100081812090024010108074020002000001000100c08014001905140004018048090842402050022040480800014008000020000009000000000100320e8024102009000814803421c00804000004000000060240008200002080240000a00aa10000000000020000404208024300000000240c011c10022081202220002400208280000800220990000a844081100410400000401101180040808000200803400033018044002040010040c4020410231200050100004880018000200012010805010804008242084348808400c41201804840404000400500000300030800c418882080100800100231021000012800000480400011000c00001402004142008214410012d001004810020a00842292000000004630019000000000013800808aa00000004c0040012000910008160041c0a020002000000000060330110900040002060000508200605c2400000250023001000140a04001702800040000100012004110090101400042e0004050010002410801800040002010000000020010080020000008010002218a2000112c0001208a80540c8024c04a068000214100004001001000400042000060888018028108100008900e0002018100060a000010000c2000c00004010402b800000022010020dc800220608650144061081601120488000500040001000080400008008a08000002980200004008008404040420a800840a1040000000440800004801020800200250800040320802084000000010000800010020000000000a00c10080920028083a0408640a018206002006010c002018082000c10408100a00140801804400300c900106102100a004280300404c689100c002082310800030062080004000000004000030400000001b040008482900008004020000e0000009430800802121201300140000160810100404000082204102000000040c00400050900110084000000000a0008000320000024022080000005c8e08188a4018841101428480001084000058000000088000404802500005080a4003000040002502000180420800024002440008000103001e00420018004040000100048240a0882001800000620081c00000084802011f00040a06401200d01069088818c0800000600040590210200011c0004810101000848012800010100006403000024000000c00080100020142010c0080200440000008f000000120004c222000000000840008188010040010001020000802200a01c00300470880040200000018188008020048002200002000300558040000a80092004c9001d80080002006080008b000080100001080010204500400280200110818040010082a008022004004000014008020080000020810000300700004000041001880000440c082040006820452088100a22202242012400068034000005020080044480014010000136002000100002200920440440000420280884010228015004801021082300020020098a001404209000c810c080000004830a0000088c048040604010855080020960020b5440000401200921000680c020200a001003800804400200200c001640800000c02225106080000020820c48004200005004100c0000000002000000e880001004100804000000300080a040001000200000000801840002004000404110000190408000310a060c4220c180004028001230018804006004000000400220041000405044111088000004222003000800800002120400100031000000c402800088004000a0030000000020400400100200881001880400180200200020030020800000004081008000004042080080000034102010048c00021081000850000100410008010010001001001416000c008000089400100140000384910018434440a80220002403142310000080420048041006100003288008001e08401400000040aaa0004808020410002001020001001100040000280c0000200200304200000841200006004102508432001000c28000000200089000088008001010820228000000401000080c008440000100800100000200282800400420001000004002812000400080140002a808002202000012010098000020000c242001040044000000248100c4041a040821048004100004800800a41012a40100406004800000040041600204000000610200400608000120002001024105c0080020084008050824401001018240c000000002088000400000c005200000800c8008413024001401a62021184100490218110000040002018088400220040b20402004200102088014200244003a2408122100049800020001d010020009102100004200204a08ca04810000812800002000000c8802a412444000060215900818201c0000100000882430a00184008080b40101004026040c9800014400008110c0801008220100800a00860080000102a001100804244001600c0000e480000080000c2200082102000500400410800040a2000108800031860060400002284000008204620001840000003288881000000040008840040080001400a0008000089110000020810200c010004800000806180220008a000001000800408804e01120080004001000080044000020800082208040020050000041000000420110701002000003004800001204100011a4080000010012c540000040811100040000005088000602a0002400014900200100040804052110144404009100c081400032401102c320200101044000002101048831000a100008004001001092400a010220400c100440408010c1844240020000200240009000000040100100c8100003202100844409a001980701200400110c0026000c0200810002100116800000002000300000000410000400024020808000000010001280081820400180002300000001001a004210000000010820400001018220010b02881018000008008420000000004000281148100408020862010001804002a010808001024010200009002070410004028013801b01080000001240c00a0400080018006402301200000c01020180000002210002400c8440004038000000b0003100a00388040200010004001000400200400308c10044810020060000022c108462084000031000000008422000862c042004248500809000500900010104021500040c00c04082100108080011100a002200120810048000040019001a0000000008000240200000050040046244100000200408020080800080000800120000b00410000001000040008404202000c00800009020480200000030010206002002082040004000010090900083008140110000000001000c0140000020000020000000080000000400102506020011100011048000000001c018000008020d011022001004108009800200000c8002208010400212241980840126100000008000035024099c040c00100004000224410b00480200000000080000010001826401641081200c880800000682108240400120200040000014804080080c020040c0440400000040220220040040481801000080a0268000080804804c10208100a4055714000014000800900008040404808500024014051101206a0320412020040010c0300800c000880a010041c001000000040c0004000010000004010c100841008040809002644020404380888000100000812004000010820082220480900086a204101400800662062030140004001100018401000020100000200020038018c24800080008002220012018c501001800800100c0000408800000204402000000040410088000020002003000044001000000000020005104079c010000128000000002000800c03002509b1c01c000080120802004000a00b000400020010001004501000000000002202000102008015281002084000200020880240003004000204010c18a10c1002040000410c04018a0000204024100880080801000011202210000501000880000010000401140020000800400003441a040100000003020810408080a840c8000040621000000884040204002020d012948002040820080400040880080404010200100510242040002081000010810080240080a00000480c0054003100102000002000520008040150008088010000020040400080000180400000108028010b0003200081900040121180004100006408000016002400a0808040000140841010420001100440000028008080804002008020054001040403080200100000038a04020002048020780000118c004000142108480a8009000a0800042002100200420802000002c41080201020090402000001080142028401a000480014180010002202014c080c014008088008800402080000200c9000120004012048800484ca0080284409408610002400820052101104100008220100010800080026002120800240080c0042244030000110820431040020000010110900440820000096000104001200800a000270440002100280088202000810001000884400c000001080020400400114080020185004004020880040040400c1209188000020029e82040802082704000a1c000000900014900024108400131c010041881c00001200002204000a9100100c80a0b028000088000024020840080024c0000000080003a9000801010004100402000150810020040087002010183200100020900a020001c0080402100040021883c021000b40808880b008101000000200a000510800000501000408084640000078804043820881060081f2000000c0000044400000342021000000100c982400200000038001101040208100480404420088000002a0801200a00000d140d00002080104080212008000810002082046805000000408401202c0004600204120a00022200084148004000012118420002101000c040202600000980441c7010000a001102405808020090288b000820082880c00000090200210040084868084000004600200801000440008010908040052140004004810009104081100500320018a0000224080e0022002009200810008091900829001190000504008122000000042400200364400800000082000082000000001000e010000000000463022004000650100008888063000009006000001111a0000001400010c10000c0000080000004520000200801200440800100008000270084204200108280400000010010c0200010000c0020201104c00000012e41000800000400000000008000810400044000108011804800001040a000d02001200080088a80b0088008602200200c00000400000100040004a002400040000000801100c0000000f005000040302c01a860c0490090000c8012101100008004208400800424009000084680280021020248080010003085201800020031c4000210088020c0000008100005110010020008008000700c000002e0040c00480086190964004100020080000000000208386030020000080890060418d001088004c002204008000220011001400000800100206008806440040014002401100426200420000041000102004424040000a008202c40309004000418040040850110464002000000006200101220c00440020050010040020030400000001000890040200000078848000011448088000000200210e800220011880141000110200008000222089008c0b802000a081000000401008008470080018040001000201000c0060040010010000000148500840080200880a0080001001800000201c0080200406000041401c0082500010610000001810001a0600020451008400012081482010e108010008800010100534c031a00028b01c80940400410084020083920044904000204400100a061409800922020180214010604030008040080000000020000000800180000020903000006800002400100084008000008004232001000000202000400808000c4028080100000220001104980600102000001120002808000342381010000002300210100080026100040820c0041820088244000108808048400000000200000648280010040012000008c000001000120a004208010000011800044000000000200300010020441220000000405080202028002202400042048080011000840004022201010000101120010001000080000000014406400108b0086028a12844020821000c000000c0000100008060052009018002a8000000008064400000000040001800800001000014830725040203050008484002400280c800800408000000060601120444004232001022000801981080a802010118000000801058450000066000008100804040004024000000201098080060010c02220000800301018880200208301811004204200040c001100004208800006004000000004a00004008a02000200000000100150900288da00000020c8060000800c205000400001020860420c00001820010403000082000222208200200030441800080000103100008010800002001000002100804000210c100188c84860003008006020210008400c000c080414278211001a0184152c0000800004200a0160800480505006003000000601080040004400302108000410040401084000c0008020150082112108028400a400418008820e500018021000003104400200550000010020020024002004080012001408a000c10004490404100020210000821000650840180000404310120601021082040221238200418200c0180148d06418010000c00800000200060480400401080908002010000890201002001000000200044300400004010240000102c11008880640041240100002004102200450a004210000002400810081104080124210008008020196800100208212000000100020148018001202001400820060810000085408000440110041000082024500a190002084000001a1244400028014a20201a02840502200241000288d0000005c0240060032048044412010000c00400100a004000002250100400024800488018020032202086002200400a080416620801010000240080088000058030410245480400009002480020000a048282400190088010004a10039140000601003100980040000a0006000007000000005020c4404858c80000300092040288054042240200030049040000000c010a000044c11240808000800048801880100068004008000118001c0040800000000818010020001042180601000944908440000080008000024012a001010000000400500000062000000c410248980200aa026089000400402018018080001000080000000222001401804416000240806e4220040840004420048a0000000100003090c004090200c014508002009030a203084810040012100200208800c4111004820000a0100294400004030800020001080808000880010500413850023011000800802010000000000009000000040001640002200810309010104480020224000090040000040000d00822415804800800008080000300804000842002400000100084000d0080008000c80804084000000010002c84000008081004822802200019400300000800020080000d04004a001880008418240110250100008480100004004a6100810480b02601500008004001020000004008400000100004008000298009400200080250000000002060080600009020110046112001100000a3000100000800011400400c0000000000010045102002000209000a0001080082020000c0200040a8000020480000200a00010040408062009008422000100201620110000c500a44028004000009014020298000f004018041002000000202004012101600c00001000020084000211410000004800005040004000120424003060000100800005021400041800021010054802204410001000400000408100000000380100021040400000020814202100a600580000010004c812001086004002040100098a4004006000800481620090090004024023000000201108401080000062210008080608000000006008001000121490c20240010000004100004400a00241a08c8050100232009010002203c0000010414430000000004000001291400400080180000404810008400003803404004040620530000042100001080000200510060008130080004100000000808010001020000206ba400400a0008200404100008000040200005010041a6001060100010000809000004001040090100000600202000010003000644230000018001060b802410000802902340300000040020000800000802400005800802c0134040000000043402000d00042190000000020020021041002000040980c101a0044020000402001180000800000000c001405080401804000008020002ad114000200000082058000831180418100180008000c62084401000004128501c0000100000120000425402000014040812204402c100424208000020001003240081001800000011011000088008008600241800c8000002021201014a020001430001000008104000202200000000000080902008008100100300800020000100082244800010042a004017008000a0200020000001040000000a0008240142084084000800058020500801001108582000208000810848891000902400300000210c000010210000802088ad0191184002c2001900000140054000040040020041006004000001090180454000016008020010060031024403001148220021010089400050120000140000701449008405130000000041000000080802004882000100009c000240200c005000708020400040108004008008120200001461402405804802000189100900000002023088000000209822411030202200000020028000801005101000100446b1040502045200004800c004008110c208400008083040008080040010005c200260000020000888222800110102200a0082008a02010004480000801040404040420040d0004082020080140030800002020022100000000000480008040b02c8200010000200000080008106000000002034241800002100004080c202001202540c90e0880004020210808040400c0004004008040020801e0600082028140012001810090018200000201100000200420100820010001002540000440200988110418000803820004008010c1411020116004004448000000a0080000008000400200000001804102400010000021411300012248011000010001200040700102004608030008000204201009040c09801110d0000002096000320202510908040184310060008c5904000000e8009c040000c0240002030051520a4a040c0002a11a0000220190404802001093000000000030408000c410000004401400240860108004108841000400000b200000004000041802000201000010004102001808080000100a4000484000210801844042002202128000000200000042001184110204440c02003906102008003082010000d010029040021000882000080200000900002450020000048606000030000860a0000210041420020001001000000204008600a412008a000c00608800800100640100008200a411008100a00004200800160000982000a0048020006a10008a01802101c0003000010030860000804000182200000204180c21020011002101004814250841e000000480001882100282004481226010220001202b001081202004200001000c000200800a610020400800000100521100008028032014012000100040008480cc0524020a400000005a001040a8124906008c5080200840108000248400002000000000200108000060a20800208005000000a10c00a80000002100004020500000840010521000b000009800001a00403080488090001100000100a400480014010000840800209000420520008022002020a004040406401442008021a0001800900448000808b04205000009014909a08300600c0048084080000408e520188000a01003111a808802100548140604260800148005030410028228200041000000000910020c12204000029098500c010040a100890060040001052004a40428400400000282100009004200005802040403402000480008220100c4000003000210800200c2000a0444009404080088000008401002000029000200c10e40022c0044004010001020500152004000080120000608010891c230009201802a028203040900083004000a800580050000102030020844010242090848000800104000420000000010011000000082000240202808220300000020062081402000224c300000200000420043001500400080020000000810000006060000068604001400800048040130006448026811540040404008102010000010008008040202420000018802602450001500288220018604821002882001002200301000000008804184100000000418a000014010002064800c010000006400000209c104004400000010c380018620060020242a0408010440844a001000c020016002000006800300c80200201200a82000000400001000800805005000800080020000010002000001004109080140020000400804c420404c842408b0040400010002800c00082040008002611024020020048100101005010400004004010040002008220008000080040080a0810400c0100002100908001100080820108002108200404003800041009104001120021000001820108000080088580680010021050081a009000000018408210000110041040811a4000002008000003100100000001804c08020000000004020416045040001aa0021102500000350c3002020400406481200090110010000000020080009000000040842004000344001000818080080000004401001200021401800008060240004400400080413412840040a40000001000840020808042001200101000490c4001000200800200410010000c111001080080200451480020020022212802001104401a180008a081218014000400b0080140440400010040b0b0020092002002200300c000021001208a8090258014011030820000801800080020010210440460070080800801622000b00300e00030150910002012210800004401c410400000005a000808800002800b000000000000000000000182046480000008288211451c120031400488084000100480420008041990204810002000410802202800028000280084410028013800840046004202000001360000002150044000008008802800040800400c004002140000340100300001202000300a0040600041090004481080814018020204040830100000000080212c002000004000a630010010040080100008286101011004000862006082080102062c7800010210000144000040424100011180104000023418008044000051008054202009608804002090080c004000010a1440001026082800002020000400c0000018000080000442000000080680244030000120600090009000240b00c01620000040000404404200839020a0024010018008844020000a49022000002020088444002c8c10000400240180080000000012004000403000800022006300888000521801000000021500010000000841001080000480060000084048400080000c09042408000100060800000088200614089800020a50010a80002080120001804802023088004000a00020e0090244002002006c0019000808000002020e0300580204088002089050082006880000800288c0000002804110000c0000000100020424040401080848080700004a10000020080040042400404000912010a018000200881481220402000180489014040002000502000014980110e10041011090a9003000221400100104040891004012808a0c0010c09001001020200040408040440200000000000002010120001030803a000000442400408e1001800440000080300000201090402100000000008038018100040402011000100000210064000200041800a02088000061010800000040200080400880808481040000404412004b100000008134400a3000201002004211401601800a80040101202c04000008203810001208141108081020000089020006550108001010001000c0000000120004400201004004020582010019000428022106000000401b20808000200046080000000011484044811002100040802400108260a2804300108020800420200004004000000c00000020802601182040220108521480000001044000a72020a28400c00040184300605020210000000a044402000083402201200100600112200120048822080010408200c028111200002480c00208000702010800014040002006200e041002004010a0800001a0048028d100001908040403800112000004438014449180021000c80204000600000024490000000440822211010841022400140290204c81220000a000420022c0044c0002000080101202100010808002000401102000006180140841004008003808000000200900e4040408081000c400030440800080c120005420000001001040808020800400c001000001040000002306000640001002001080b00008000001000200122091142002001000c07800000a000010040002002180008004000400040081000100000000500020000091009002810008000020008000004304800014020020022480244c81000090884130040010000001004800808080040800000800002100583012804221c0040004c080082000900404820010000000006080009000260033001400000c0040000080000000801000452208100400024008010080100000000021000080002008182020008c32a991018420080c8004e302000108ac21004011201010000d942021100000084980186000ba4823000000000402400204180402412120480aa64002288808012080410900844540203100800408a9421880100003300304100088464008040000034040800320844a31280a8030410000006440412405800000408131041005030208000a00156020c2880480106000420402400910880280900410100850240020040110240800200b0040118000420008001c028000d9004000a000000083100408504001002c480c0012004400088310260c000010040c000400080001884449010470200020441000086000804020001812000b00090232010086234a00008242040440040a5022012001400040c2020020082060002218000a008008008400c0044200918240210030000001116612000908300cf12401000010682040810100110010004220004480001881040618000900400000420300004203200c00000040102204008405100c21000000000a83100200000210720081024080004011000004003800408500414362000000482000401840c018060820001007402100000a00400820000240c06012410409812200c01018900500004210845004c80040048803001104400000442b2140008011a403400800c00001401004c00000601008140040821805006896105280a90082400c080c0800421013009080401b30200040000900140000800421806000800006200008900080068202100918020001401200024001003003484010210210400422000020088001000120000200807080018000006210000010400504949280090680100409d0044000800800c60884141000889001102408030000000040840002100091000000000230008882214004209408040000410106090200030000008000402818188080500100810c2000002140008c806404a800048000101002000080024320028c0022003000200c040009010800204401a08440400088000018010814122000009440790100000408800010001003005200000180c02401088402060112010110000822000001c00206000088480400101022802102002200000000410042411044000052a04015820001000040a0808000001030005004601000008005008000440040000008a08400404080002a1180838002010040002610080048012000000009020068060000000401200090080000201110120c000000200001004020061000200000001006000c0a0400240c0300002a30400200000088040184c0400112102100022c2310018042012e0c0000000008010010010800600000980404080488000800430218004002800050000492cc0010000b63048804804010408430011460121540006800008400020042001088006a02380b800003160a4000004080080018044220300021040804048100468060a9000600900800410c01830008004002018000002760100c0000000234001000804203810110840200122840002046004180808242000941440040200ba00c01000b00128000a000420304810428004003080804000080028880400000001188a0020426200000080040880220000000020021000408202008000490400142000502014226048800c0501208104008010010402000100406200000900010190810248184006212000800020006d001504000081184804000410000c800a000408882000060220080800406000212008c800000089001000000001080050280360408022000000802001a40090000001d0000401008001001001010000000000160122089000010080080020c04008208c00020240002002220810418821c060000000000000002080108480001880108040400092080004000000220a00000020000110000000c1000440100c00221a80000042200400044002000100000040021200080000001060811000022103008060000421000080000008000009200002012091c60001080104d28090428830000010100140608000000a4a34008500910411000a484804030140000ca2000410000108804000001802e00000418100880080410500080000014000000020041251000082120500288028000401880004023005208100804010220800004000024014204100040100048004000400000040440201001204140000308444048030000084010421002008040004801420000d802001040a002104121401002c000000010000503004022004008200000400c038200000012204000004404000018000100000000c8200480110800004041000080002000220420404090000010202200009000840000000004e042000102000200004002300c0020a290080008020142a114044000005410008200201a0041000088200038008008020c00002824480000120114440060010010002002400000048c2800804408048400000409000000600084008008008821000000000108081082080560110200804082000080010011080000100482042100020004840000002c010021000803c30016200000000004023940a020028408200840800000000808c28010004100014602040111800800200002411006a000100100650000840300040000088120000000000020001000840000182980c00400000000000108112010800c00000800000040220010080080084090000008102228801100910800040002118022122018802401440208844002220120808001000021047108084400040820001040001000080322050019631004800001990081200020410040005000028000204c0170008005000128011008801c2108000000004210010003002040100111140000800000005480001020000800612000080440460001130040820480914441200010202c80000001060801001802100100244802000401308b81000002081000020000015000609008110300802c412040220000002848080044010000420000000001200080302400111900400132a040000081204201900880500a1010000022215035001000001010005000006525210808000000032041200280010c10000000021998000028401042000002800008009200c20400801100000251110001000a08423401104000300000000004c2001000c1006028200089000004004c49a20c420095411401c04000004100004401230890000022081c50100080c00238010000000220111440864201a0100002100811094051080008258b00120010200100089044102260000a024010088000820000019900488100000384109014139000000024002440800020000201833802800000108811000a002405008004020400004600001000012018060112080001020200001000801044006044600204011008808000003009000080000000800000060000010020020402321840801087100c002440120000810000020021800c019004400200001490302011010a10242000020080040220000100601092480386410042100400ac104600000210800040c008100049201080104208000800109080800000040004000010004900e00044022090000800400010c00422000000080018a20510012042002000110590004018000004044008108803009e8240028000000136091004040c08010815004180320000420821224a3c0040019001020190308000900820040420080901008014000003000880400120444084d0004080012009000010200a00ae80400228800442020064030080410490205441c00000300f080210000600100008164020040100488d050080084001060181400820020c0805020228080020000c01500100a8002002000011080032421041690204468100010e0000106000080000400148002051284920000000c022002011348800001100000800028018020088010004204100500134000010502000110002084000812008000630004000004448200011000450014002000000000802800114400a0008804b50c238201004020320412000102000102228000018042044000008000808001000004453020001200230414000600800008200804002000038020004020204090448080c48020008c2148322018840000400111820440080101800020802023041000000001200180880010830320000002a008700014440108403844248221000008210000440248024063212000004000088041080808460000010400000020000402000002250390490228008000000000007000000800a810018000a408010020000802080c30580c08208132081160000080404200480000c0018808000000040101b00482080c080c00000180080c106c00000200400c4020020208004a2080400000404205004065004040006000980400120014060050042002c00006c400200818004680001823c20080408028484021601000000004081204a30400410001002080040405108028200041000040800002b12018000300020810000008403200080880480120400000000002c1824000284008000000400013000100040004000000108110320024008510015088004a004000000008000c0038098402000000002880704000608200400040010280000004201180009c018000280420020200001c0402001006010000004009100400810000020000046004204028000c0002140000005200240009c00064018010100000220000008508022000208000900011000a040000002000004080240200280000144020000844804202000000840000000880180200050000189a40000200010000202001002048000000001004500400400020c010020440900802000008000110004090000000184010220102000000050004084000201200802801001004c010005000400800c080004100328000e030104980c00000020020004008130000008c2220184008302200020004046840000400000a0000000040000024610100080a420044000122008000008020201220008002040c0000000000110800002001000480180300000080100044000042004011800000120000500021501000221100084061020390328802200400a800030823020c00000420000090044040020000004980404118100900000030841208600132008d010014840841040047040000102a1441021001004010004001304802410850088008084000080080000a00000a8200e8416000200d8402203082080a004100000040000400100445082021004008000042e0041040000a18568a100080620a10408080004102009100048810000906848288020004418020808009000004500008800120000368000401024010b1840a0006120610010000c01200700081000120000010800020001008408400101200080240320008008100000008041221c020040010000900200581080020781800000024001008080004882240804080a1804100411004002040200c40002604000240422000010018e02010800040010040200102204008100010800800000002200190001020800001003022080204050802002800000800002500009200801c01800804000001900200ac00100010000040202040856c00000648008801c000c00009010204000000000030160035000408801481004880040a21800920040004080008400020402003016e04300000020258004a0810000e0040010004001804100000100400009000400004008008a300800020200000000001002601200000232c210a0418ae820a00431803020180000048000008440018000808100100a400008110002283010c2280001000021400030002080944412028290401402000012a4d0020040008602018400a204110a0802400912804000014120001000808202800200900010041010081060010c11001434422050102487220000000040a0c00200c003004100100000c0040000681020108610b5084452004000432804004820000020001000002200080060140018010300200a018204004c4a05300044014500020048000000000d8840038424800004020010a394c00a0c008019c002000a00249040942030180808468044800002c000460804005001409082009000c91000200084004250000828c1200060104028000000080005800180490301019a802103418120400402009010001280000a001002005228400001200002100020408201000020814001000008010c00800001100082002000002000001420500091002e92200900004c004000320c10000010004080202132008000408003a2b02000340400400002101010280000c00001000480000216010010a1a00503000000076202c30008104802080304900010000020100032204a84040900084a000000a0010080008310090463422080020000080000a08050050040981100004008000b062600000209010400802940900000000004008000020002080100000c035020100020000448000880000014114000220100580080402182980200010011000000482040010010000009400a000028402020004084868040460108110262020601862080000411084a8068020100005040600008020108000880198800018200102c290842008080004002190002210081461150188480008002041401405008080104800009320c208091204040020098064128000101246e124810200c002041800802020104700002402200800120000401056000008002400401000820000000100286050020000060c1600410110410c041000000050018226004400000020200000d404c01a0000000800010202800002002008014420400041000044030104204009000008a0000004100000801400882501002088020080120802040000a08302000004800010c880002050220410080002420010004020004102009010c100181080005a0020912040000015508050000800a44000c002402000000100480429210040080000038000004629a080000a0042500106000414620080000801c10000000010000030088020240001010e008ac218101000000082000140000000001011044000202003008a30a0a02100000400103200800c00002001004018002010010810020049803c0810c7031008110010402222041040002183024008004092009800c8000020c004001040040801000040004100c0d800005050000806000611408020c2090884800008084030401020080a81000000110000340480005040041821800c002200400408122449405442080400209210020080004a030061006060010004c0001230091002000002208000020042050004000401200120810200020020082404601c880008a0062920100210248304020119404a00080400c400000580504808240c6014011000008808c121012030221800c82082040088010048000a30800413000490080000140000010c0000800000c11660205048100204004009002000092880002000010400020418880c20001007008000e008308182c016100c0850140020000010004040801080480100100001c200206a140c9000540020804a120400005002020080008040080061000010801000400a4000804111082c002000011c2083044108080008000200084004800000810300648260402000012980000011202100310002c8208404808080400c0001030008000208004000208049204114c2204012090200400801c22000918200142208110000021403004008000200000400420201000001006008018004000080021802400080006000400200000008800c005000000006000040008500a000204600010c4018810001a306242040c81080800010100204000400120000862800200060100c00228000800800000008008110008010013020a10012000904890214040204000454018000412008a0040800086000000c00043040200002100404c4102020002004c0200100001240100008020004c010000405451803001250c8000000843800142001300100c000900108281406040040000006004101142c40004000000500d182007140000000020090000048040310008800000610001814104800040008088002d1010400024060410011844040021011050021a003800080000060140a20042084200110040089020080003c200c2204180840240a0082140262085820080c4020020014003000003200020248001a0880010000409100a000002000200081146004000102400028120014840823004104a09000405200000c0004a100086000a30003200000800840684110000000009218000801000a3a0000606442000b10204c8804400006008000219000c03040010208008202012401800008080c0000140040082000e084040004001004004100000002480282810000052a004120100002000820040000082004600000000040000000804028030101200050a32000004085008040050441021040140000000112210010c000a000004484020002010800825128280010000000004041004000200680001014041000000802242110540200803020040044080200048406a4400002009a000040e0048850000885c0180008c001201041800180102400030080020500002041802081208040490542210000045000000810004210407e0110400000908001840002400200124c0000002026400c84020006002800441080888008400010291421004304080414000000400880824840001000008602640214000c680c1100042028528106111008424028901105408004020081120000010081100800820080004883244080110018218204000810040240810129284200103c20004002002041010020c804092208c04044208060182800011000000223000000800400d20000800886840200964080041022810a10282300180800440482420008021030011108012210400088824081060040000000008091808000000c8044148044001004020200180a080800408004010025040400000300900448002022010000822001035304200c48020052000044000083000c000000a08422c208000200000883a220800004100202108d000002411000811820481000018004002320000000820403c1040408208032040400100300480900408100800040082004202000082130411200184240280000004250241908001082c001002001004000200c890140102000200008000002104008044c4000000a0010820000040000424080300800041500000412802680114002081020000022880304502200508000000210081300008400400208001441311000022804234008004041a00938000081200110008048042020000004000800401800c401400300110b0006000098000040104cb190050890001040504002040230190000e00000820000002032000000c024020080801040c0024098204400009000820100009220491200601000080044004100008208c8004000004c508040070000042c40003001805040100042024002c60041008000004040009284802502081000808400600000d280682000080148800002000404108010802048190002d54b8800000082021512084400640000c4103644140008004000030000044040100618004c5004200190000622400008000044010243000100902021800090000020110001440c000000000281010080100000200080138c0b0600040001402000114000004000020009820c020080201280c0a0800000b040803802901008800400001000000001020118000004c10000020080020200910013020210000401802001008010308000200124051020010084148204a81840100440100200020080a1001804000110600008100020024220008060842012000000600240281028080001030410a420804000001000006000821800a80a830000080821800240989007124418000400800a0014000040200000005404080000000104c80080501008900020220200220001060000100008200500860098020921011040004119001000c0000403003004800210001020148400100030020030008000c0804844028020910040010100180c21a0010081008403600102001a02080610c0500048012109003c02004020a40098032050108183004100420008000002080300280800011000050000034200000140002c01880c00020006040010304100400c0000740320500418c180020204004c6020000020012e1010000102004c232183a060110020a04820000460081a8000004100049200002204008c1000105201280008400c01020800005080000000c4c08802000180000440011180000000000001208008000080044082a014340008900000104500001a8002002005000202052020100040100094008000c802012208800002020020082208000880d90101a2041a00348200e400510802643d90943500040000412a008002420841024002009400000002a68a2225000608300441800421240800100044004100008001002c0004200001000002c0210008510020000084094000001000000210280844080000002008c00064402020880000000008000a80440100808000040004004009040400040002084040048108089a0400006004400000802d9800204408202700690004000108020020d00010020802401200000008000200108420120000106020224412000c00800c8200010008200023140040100040220000040610000080100000030089000c100008800480900048002002d0008001000000082000000810010042040202004020001020100c000c00002a00880001100050116428200000804050040200000005040011000000008001020000000002200821080003000024a500084830010800040000004940340501203820401500008040020084005008040802c34200000900302000230a010204002431060850200002004118100080800932000000000208200000090105002a041c800000000001010008020901104000c00022074091048002000008041900604000100100001188000904011880188204002240a040801010210800000500081800000000001022420010040400704081030100060100000430002108808006294800100a02114028490020821000002084100002a00404182020002400110040004001000400200c0800820110800000000004a0a028804c008821200000d412001211002a80084020000208004004800001400440100300220080100004000000224000000800082201000841000116280000000000184844430a84100100a0000101100400600001201c038c001320a11a444000021846440000410980080026420a02218040020044889009492200030104002121800800a000209060005001810010000010044000200008a0890000080800002000820a008003010048404000c41102d082008082070810040001082002000000100230000004000000210000204200005c0802200000051c0084482000004000000201000c404140020a008100000000108008122b108010008024040400040841000f0000000008a0a400014404100101802000008000808040000810800042003a8000004008004000009000000500020c208444810a088500810240001120822040100024000001521902005806200c0020488006000003c000600022028800840000000300800108118100800a300020801084024042008201404200229020801001001b000500040000821004008000006a4040008240020590820000806090c024220408800c2c04090200408c20cf0002100080000a801024411008501000e0144409240408100981000001021c2102000040c01500100004110484800090020084012000244040011001000c80021000004048008800401023141000001800000000200040400200002008804740800200b000101821020280980020020228000000000000004000000b0000008122009304000222c00040002860080014010009047440000040126201100020000040200001810021000013800c00000001080c00641320018098020205000000008020501208411000000810006800202110a0402080a80140408010050448080104082000010008240140050180000000240888020000280103000502000120400a42c900220c00020012008802210210008110000032285200058824004201408902c10940a20028000200100440000002000069800c4028100101000830c0000040900701000004000000200043180980204100448028014054c0102c401006144a0400000c12a4404156018108a00002080260040000102002100000010200928c1004000811000400511000000082200014000000010000001000002241310060082e0010008000000a62008820401000361016010860013002000002011444001f800209150060c9044101800608000400022900080283000140000010080040086006002201890600090a64010455000210010009c0044100200010608000401004000040200800480808c0004008800601b08800000043040100000022000401845002000000001c00108400800044000021053201010311220080000001b00000010010900011440282002191006402028031004072000420000004114831000880883400020011201000c330009440001004041009022000d08400000000023000014008018498400080040020000409008c84001004470002180044000000400210080440012000280000290008011c400008080020002001040180800408014101888800002422008000000000000202008134080010210100080a04080540110040a112000040000c104401000c0160088020400840c21a00802840080001218029808001001381000002400008800218084c000000810040602088044248000003000006b4800012040000081088800024124004411000040680110400000000120c100010f51049201004240008080400128012011c80048021000101002401100200000040008020080050805403802100212040100404030030892000100000100002804400800800040482200000404834012010240060000000211e2020b0001800001002260082140000039820050a2400010028004420000011008890004100000800001001081800008028011204c00026283100800a00002080000000820081802001300008020012020002000480220000400000504080205000080260021201218202021000022004010008000400040012000000004001009420844a000010801002000100028000020c01030002204108811008048000140020000060040104009024086008009000081000105400808000c82041002008022000202c1002018700002014001002c00200000d0038060402000102000500480020004420200990001000000000000200400004280221020020020418043080080012800011222802804080c9020200000003081088030420338450000201100099004000908400060802020000006022010110030000410c020401042680001080406908240810c0080044402030400800000140180040840212048400840010300080904200001090000020020180181000c0820803202007040000040000000100000080400020020000048020000004d04221400400880004001008040201036039008214003001020748140400010400028253000000001001601202420001002801008210200008001120c410010c04804082081c140184000148008402000000091040000000009240082043001000802204004000805038000000004005620000b00400400900000402204000000a4d280831040900202000000000000000021700008002002000810c0008680010a0c800790900000940688140918400020122801008002002461000c00200020008008000022000000430000400000080000010081020c60800041004182601081580a104c2000002088008000810200081a002008800002020a022001004043240a80c4045000081000000320029180400002042000018400b20408002480400009a00008248a004000810ac0100000240400002008206c0000110280050009010200068806221204800400220a100100400029c0006809000201000000040004e088010044182070000681010006030002406800000040002000008808440420100048211400006040102002000e04010008001050800404112603b00080040540000903000200e0211004b8000880102811115c1040012400110201200408020800004d0401008b000109444a8020002020000400018008420000002007200018002e40790401823002004400007000412082000080441801008c1060004004028000000408140048182098100000a34010a20604000020140080040180090010009a01039800200a06034800902020068000600300014008a0000081200084c81aa0011803003224cd0020100844c00000001000600220000200000560821006014001100510010421002003140402005100301048c00022881184020008011a00880021022840890204005088801050104000080204602010200800040042029200014005100b20c08800031080020600008820222010810200040004800048400c8294004000280b2004190010195411800c0400000080108800020048000101000002002180c22c00048000010500c01c10008008823080104200000e000848118002120069966080004400409001000090200020c84000228110000320000010144c4104001500840580b2600208402066200080040004010000000000003002a003007002001000810040100a8000b804332000981200822c009044040c01000002892100201001800020582281002848200001008c000210021008000000080004006001811283800100001000004000040020181020910021008008002804001020a904000400000900281e0000004400001800008002a0008405000084010000905b2040320c0020100042b0802000002000040010200400330180001da00a002a2001024017002000000800400040000480310909040014200c0000004044001000a8840000a00500080050206180420208840028002004840081202208504a080820d100000000000002040000880000c000200010000000444000000c2a82220400810040000080001000220401004040040001000004000000700004001100481004100280900a200000000020001000066800489004c0080a008080808000d0102400c06002840100401201040020018a020419013000000000380200401801048520888000200228000020680000800104801200800600202e40830091064400802005004012200500c28000200000044000a012080008040101010108000401820c10000801014040080002800518c090010c0002800100070010002000024c00012088000e31080020000240980020100000000100804802002811404486430020011046048002025240130e30000809a200400200118c084020109806408216048c001b04400300890800040902000002408200620854182060400040018404880200080040025280008aa0000170000cc80400400080004200000004000801844408400200100100030081478010000000000000209104c301100c210280000010001080000800000800c60002001090806400c02240800e4040006401000c0060001042000200250000050c46880004020600240000110000001000706008820001000800050080000001204090008020001004040000c802000010240102008c00480022803004000210040002800268000005402020000608080003001440006100308186c0408100c3100104020000010140204040120080500120040000081088200c0104440402110800110c48000000042002021008002018c26000c0080020032800b088060832018600004001002a004000008a0044180024910c00848401004000120004304018004400010812280140802010401800000280041000008a051000000040000000011004000404000000d0aa106111000002a0017008404004c0121082100032008253c1088440a00008a00a2000208108c04200140200068050048008000232880060010000042209080048028040019088100005000100a0140100008204048040242800480002020504081200403001800043001001000000010031031810044011488800000028010040c800800c00100208000152010000050000080002084000000000102260002000280440090001822600001000840082100011020410040080000040400002000c000004408c0020008300000010090a00a00200100200000800420460060100000d03220000000450200401208106040440025002208800400000028408091030c4006808300000200802556081500200000c84000202840612000100d8202021020008c048012204001045000300a0040002090034248820000806000007410140008130004200002028801200400000002600100080400000044022000800000803004000f8040008000000000b0000840000019400000911600000400808444a40084020188020010001800000e022000008000309240081c0002802004000000001400400000520000204000020000004083880109008400640380000081060a020080062088000100a0400200100108011220010200900804260001b00c004000000a20c020420010088800001291010002014034095004802242948800060000020148832000093002000000011001100ac20900a44100100042210b490028180000000000826c8900280110403021490102000105010500800402081080010000241080010041000008004142100021200440321000880080405b0800cc248005024212460804004142d083000a0020008004444006029003080021241004000a03910500893408920001000041620011000e056003024608c1cd000140800100a82300388000011020020000402c01202490a00204221a1016404038018a00800040121006080424044090400004c420800040122021321300806244200018020000020000286e00000000a048030406100021080001810000000020002151040015200128000102051000480c00004100000200001001c0200000000000008020008b104000000080000a1120004000200100200004004110802424003000880000240101013081906001000100000400024090000008240900000400001090800000000200850000104024800084000014c0000400002a100a600208000202984808100000030888c00801100082282000200010050002003400c48000800a034880004402001c00400480000120080220020000080006404300800018c4400000008003543004020c81420000008080004402400000002a000000088020082d002101c000028004884424800a080128c0880020104c080000050a0802004201018900200000253814c0000601b0510000000000008a000010020000040821500180080100480010001106400043000000c0000001002404020000000002001010222802600042000000004000012204088a04008040a0000001200099001305200c023009045004000084518888160010040040000814004e00000708200500000002010002000024001c2080400005022048040c0200209500405000090004000010010001c0000000180000000000c008010910033003000040d22000008100080000081004444000010004803002000008240200800011034400801088884000200080004c0000000080298220210000800102000101000808e408021000c900410111020004003223000042900800481000c410005004000082a0002001088040842690c0000040000010000000800400b400105000000000005000280120020600020009080002807500100040300610140000000c000004884140010000900010401800002c002080080040c0241006001000200400100800120600018002400010c000209010108011004a1082020120808040050024007000000100e000020402001818002090100040300080204000002000042101000000020009001120440000004004009902440001900200090100021648010124856000317200000990000400008004044002110000208020611081082064080030020008000010009085c004200000048004600200000c004020800004000100080200000002802022000124012000100000a2000910008c006001004000000408041004160500008000508012000001881004000100100806660002890004000090200c0002049000008000440124018820000014300100c006340400208c001400202000c00220002100400880100903000842091208100080c0020058000008000000010002000000a008a42004200008008438242802000800068900100006420030082400047010048080a00010048000088041030000800000030011000e031000a0300001540000080000009102110010301d2121c80004020240401080c000025201081002001308800204200040011000007080a20115050210804000080200000020061001a09a10201020080010108000101240040044012020181080c0200023048008000200008000003402040a010050401d00001002444000a148480c800110000091004338100400000000004802000000244600500800028013881004001000942160009012010882040044094001001482080000001182200400c008102700910a00082080e2008880610240080002c0081021820002400800000080a40040400080006114001800602d81250b000080000822100000288410128a8102010202100080020000099050000080005081401003100800d08010210108060820400040c8c0048102200809000069440800c00044060010002020104011000400482224080c09210008030008240000806022001a000000b40c0440824d80010206102010800820002d00000030000000418148000001000401c004001004010006400000002041000211200049222210800042024202104100040c000048080240080001104c2900e0080000000840010091080009a0310920844026020181005040000020200200008220080002000410002001000401208808080400f30000002220003060010048000d0000004000020209818845b000001000801800006025000604b0000000200d4020880000302110014004010400001043860018000819020081025802040004414000008822100120401004002004409824804209141180100900280008424404002000806004000008000000020203024134100002008004000812203000e000400000484300241440039000000904008044c0100244c920a801045a20024180082100090000000025001000002800800b4010006010980002404403408100242200138140000002402000002400c02208ba00c00004000208001020102180108200109808041480206044220080310440000000000025001008000080a088000000a080110000080100a000000000c00440188040f28080030000002000009000100500100010040081040082000026000400200c2042022058800451000009000102348009910100000020082003005110008c0040422200010008c22001000c080000031000100404000020020c48404004808840100001008005004000000004280001010010c2002200100a00040401016084240010008019100d000000002402802440420280000000040010048025020100a00808051400800c462a0042a8028808c02080104080f00009010010840001200000000110a090a000822034010c08002044120020002c082801b20480020001130004804121084404022020100c0000048000408000100020c00041012040804301080000203005006200080c21000cf61001000880c0210005001040042601040800088a000008340800641110411000000000040010002610411160c0000400800409b010000018824008801000301800480803908000023020010504000004010100510020010a2080e522002020ca1200000048000408200000006010007d80000000400d10200044801080340050000002000c4000c0000112c00806800010e901012080403201060440054180000000008019011024500004400088480000814800189000002006006200200000804400220004000910020950000002000081500d140280000e0901023040010142100520002000880004080220018028020480010800004000600800180000064811000202009811408c7262810201c0c244020800220000120000000a81400010100010042010023200000000001a000ac2000100104002000140020400c0080048000000a00240010000646212208812020a0004848619000000909952000004100080808a0085219090308e80b046004503400c001000800081020a0000240560401210005807300a0081161442020840104c1010048088008000401800c404801000000034003140100c10000514018800000d02002080800401000044c022803001800200280200018c042090160052488040060015104202000100ea000cc80020190508114100000020c02080a4180008030200005811002680880004cb00001020408210040020082500a28004000049900188000008b6042032801120400006412000c8000009000808c05400040904140182028002440800000010c40000100004000400c0020c13f411400020000400002400080800308600e9208800002010001204401400d280280100261020940044018004504208c0322000024000000010000011900000008980000c0200001104020411d84000000260100043200000022801410000284052200800812000000a8002a21b4008404c160900102789282c0001080040079000090028802200000300c8000000036440010002c4410080000020197004204408231a0000000a004e40000c408100880000660c1802058004e0111000004480012018000802202000084848080000024c20004800000800801802001000480240405100082210005010400c00081300180100020100880008080030100008901221602042010601000011048186800024071004600004100220040220c4040404210e103420008010020a00820008024381000002020c80801080005000104480c082020108201000624000040004221248000800400284020186448008900000000004410008005008400106b08c4020208018b000200018000c410014000000806800021180c044040300a00480c0040010088120c10101801010000020c0800400a0100834400200815a0208000020000c218000401060010020010002582040802200902004010040122080050002002005a0000211010020a000040010180cc020001041042010200108848040201001000c8000190080000060032020011000000008040800900004108000000010010001c40c0188044021031020020100114000404300020c00a84128b004100000010220002c0000140e0888000410000001082600110b284000689ea06001c088002808600100020500208c4040095020000802001608080050120648132054008000008010000022001002800008c981906080d00195020018200003000041000880004c204400000440000080020004140120208010410000088000c82000090808280000000074000004000400022000021440920000b044d0200000004081040400000110200020d200824410020001802854080180052000400000008c000840400000008080600060000a0000c03010000c03006001004a04204000020800800800000180000000000210000000000012c0020641400000000004101001008000620040000000004012408600040010004000004080005040cc220000000280e20c80000080040080080010008028008c000845800400080808107404509108040600220102010000402000c000400402091060820040201000a2002002400098222000001a90040440040000108184022000050000400020000240602130000018880800008008100011800004c0100000000000200000200000a08014004000c120309900280054400000818120404004000010421200200000041000840080000000102178300480040280840001008080008000a100200000000820842104840842000214002050020023001c02200000288004001020801828100200114019080021000a0008000020005882800200080420800a04000080980488400008000800003000000c009002400200000000000200002030006100100102048058800a010200410841000000000880006088000500a000000041051003200c1490004a02480024010004804100c93000990100080100010410000c40000200006000140020944201031400008120204014008c80400100400400008101009000800804085200040002201a00010000060200105048300918840000028420048101410a7220001008000008140040001201128000348001810009c00082028007030402008082098030000012449a0840012000440108002004008080004801280480040002820c31129408411800200009001000908900300122048008410004000021080000d004800402001004082200060010060000800202091001021009700c90000132121080160c1443d820048000011000480022114120011284102001108040300c00004000440060180019040026018c100a41001400100042000100106080c4011010002c408418000410481203411804c016001000180000000830004201a1010400808180c400008000a80060d201001c040401080400188000040110000002c047300008040400389840224401401100001000222080004004620410242002084200004000001018800080000003000094800003000000040002008012048220101000c44002011000a00000000424081000068015003000200029300800400020100c0400010c020888404000000800984000000000042108013000280220000028023880800000400000092440110040500080004040a004002204001220820140202100080081006008044000400811000082400005008220040c07001000080000480000800240000004008044000000004000400040354002220016028cd00c04000001002802002001004d0002040000004102010219010100080401800102200040010440040800000084000402109800a008800001a584d010012000802c6104004440014160462420147002c0040152049140008000018c204008008040402c820200000a1008d048600a0a008020098080000004182000080c08002d401040000300190a204002000920108400a2025001000104001202800200010004002048a42010240810105000000002000d40110400041006100008a82c004324115022080400c20142011210118028810002008000022001108000800400120000020000082008808020400401800808060000000080002002d1a08008200600000204002880020008000809000080011080042110088210009001000a024800000008002000200d000000087200d028120000010040006081000240000004010000020002000080000400600000010002048204018200a00040802020090012102008040010042001000c04400400005802160c4002000800000300808820580060003244000209b036012200404008008000081400040020805024000040464200000040020082004002000082288014008220021000001000080a8101183041002084000000a002121008d124d000140410010010401004000c408000406100002a2800100204010400810540001480980081161000100488b304010040000002810080404404006000001000000030180182420004412400080090049000188401010022049020800000002200020a008020102010c0801008002014001003300c02001100084004220440c50000129001000010802020202120002284010008000410200c8982408404108094080002012000094808000400880240360188000000916a002004000020c8900880000830b1800800154000900000200100001080898001008401040c40108000882e881000a800003002880202600a0029008008084801000800412400094000000016208150001024054202d0804000006089080000008800000c0412000200000b244010001880c4088028000108000000008200001010204340200410800902418004000930218c000529605a0040090500020408008a2800040d000703400300410001002001124060010010080148002441044800048100005410002000000004040000811900c424040e00400200201002b8000b000020510804040002084204100000102090002000205018000480040c132845800600062000488000124880020008020003000101001800304400404460090040062808010200012820912000000302012000044ac0c00002a820002000416008200460410011090000004110c9400060081904000008108010001042920081203442002221024c020aa02180080400100001488100808100081000055411013218880040101400240208000880088144004000a0280012002010010844108008000002001009100800d0020580109000420d090000100003400880081098000a1080107009080040204200200090410188026c0000802002445a04000106000000012420010000004000260000442008020020001e0080000010030a82010002001010000000002200880200100048000260064481804001004100100c02060030024111002100000000002c00028604000000100040811040010040000c00602400000100012020804028004080520801420402000d301001082400000022602e48000000020002000004804803600000182444000000000511010000002046400100288404880400021000006010208086a246010008005020502003120408200a00c240080080020891011400102003002000801400300040000180c8084400804121000080400010010205006006002448800201210001100030000100090000000221000100a100049000000100508122050228800900008044012080003120008400900000400020080000a20020102004000901200004000980a20080001000102000201a000004000002044400040100100000020000000001000400008c04201010010d008a0000000000200200003421800001000600a00000040020100086022008205802001800000800000040090040400c000204000320a100000000044032000002a10a040080004c000000010004405c4c0100801020003101002460008000020800000080009000004c80c0800020000020010040c040220800000880412280100010482250458001106a008880108024000000208800c21008811841500100000000202400000049206d22004400800141000800062002410318005800401440c800ca180380110c2002000100000000020010010420021002008080014200608180002200000220008000112004002a0800000400800040109088004000c00410000c0508220000030000011000008a483200040200080c2800800821004000000000020c201401210430a24080004800200011408004001106508080110a00022020140074204080200000801a000008030001101106000004002000014500b000c10010620020003041ca040c02162000204001001000616022000108000104808000880186806001000c04401400800402222001028008004001010002202400000004084048408440008060087100300004c4022281000010204000000120801c20100084000000000a100500302000000000010004204080010800001002421002002014640070488244002001000000108000000800a3000000000080200000000088008000003002101020052000960040000008c0004802208040000004600100080080358000419000003420000048096084001000000a011100020240000024390008800001008800816040a00100000020026003880800800501088a0040001002807200000201000008042008084284020020008c00001b210000000001103008040000a000082200a0425012208900020111001120c200402000040883648100918014000902041004080100108f4000000e000098080204010260408a80c02000a200002001800100a8224007001880000092201d280c0110000092084000000000040022844300000100cc80c1010068080203400000102280001804090068000800094005408001040a04400810000f400002000200638200200492081200098028008c2201024000000600004011100880100800040400800a2201008002000950000008000000000400304400005000021021000b800008000001900c800280100008800060000000002646002000000000262001000042209000aa00400400000840448042a42001001600c110000200404804400081004004021000409040000010000100000180110000010200802200800208018008800a02090001100020228000000000210010080d0200010408040064000108500c0000322100044400020000008800003a00480022620028108088002000006108200410342011903021000894040004000d0110800000040010048060000000101404011000908084200244202010302888020060000180000a02d809200280900108400400408150000001200800540c22203a00003044340000980004010100a01d43802200104380200040400048126400028098020e5306880830078110100084004803001244a004004000800200a31111000000a04212000000000002004cc890400000000010401000010604a0062041000120400d018148130020c0a8092404400d805000208001002000000004000e30011008082121000009800000a08004200844800098000100130000004182007800010000680c1000004000400340a049004400200021004100080280400000120601000800102108000800004070062001002240808000404001810000004001c001244040040272048111110012005202020520001001c02640000008100100104428b240010031001800c000401a810c100000110018c8000002004108480120010800080241401918040000080100000800002000000808082004000082000a42421c0208084100010a02090024011040812004000400c3800000004010c20100801810041a6609111800800082000000224000890008040800201b00200000000140011004800104001000002802810000100400000200008010010a8802102000000010008012000085400000005204000040040000800010000001808801844812208440a0861920006a04002020808630c03a4000009015e0080004008100a0601040002040000081990408040010200804008500000000000024000000200004022828400010801080114000010040020480408808000800000410210808480010000100004050201a91c600040210000000c40820204000186c0090029044438003106180410a01a0409040c900010002c421a8000704300010600000062022140920000042408a043011029010000005001000050002911404020000001004802008000280862040020080c02004812000800420800002100402140000028000050030181004082218401000c002400300004800000000010100090000084004812800000200802600014048003402004010100000028000000510001000200004020010401400000042010900c002406300100400000b000c404000c022080020000023403204402e201000090200000108080621840104010041002c0000082240000a80600008400002881910620021508f0800000008004009000000000082040000844012000c0014210000018420228080000042000000008850220011808c00220010080008800080549018a209000041260042200043800000400001000042400202200200000040001000498006122049000400022044900041000410109c00268020200804044c202008008000a1060080080044010025008840001040900800602000000408006001000004004100100e8104000201001128021040c0000000120010008008005402a40050420182200810004000400808018002095040004004110280012610001002000005902008000800260800020000024080204938001100620003881000c140000020040a4000188846800482100000128600000002014241110813010882020202100002008080209020302212081c04140200100200d080000000400c01800004022214004000101040882800080000000240110051004049002000000420402400800002004108040808000003010004204400401000000000002480000024000008000c100210008820410801003808000022016008048068010809000a042044008400002208a0080080008d2100102000080e24010006460007002000000000200200e000081008b200406000201108990004900001002000820009000002012200000c0ae0008101080820c802100118000001001100002004000048100240401080020408c03c4002c0814302000100820444182a8000009080000008100080200010408000845000400804000600208200420080a810882000000102280104000104040020090008802008400200010208020802000101000048018000810401a00c1008400024480100200001210020000048082810824000201e00000c0026005214042a0801026000000508218800201000401001888082600820400000208000000245084a00402020480101000488098408048001800801020348300000200032000081200010205000001602040040080200000120024606020000800094202700200412940112c00400006000082441020410080ce004050420019400c0000100020600060000120000800300200000420000b4218201001810582c410802111001110480200620000401210201044184444c0002021052000400001008408000308084002000000025c006408000090000000081411204020000040000902020000100080004004830801802011000088420080a200004021000401c80000028000c4080040000100008010000840008800005040040900480008000000840008000022400500200000820044000000310410028c91004000044000600810048122080c020880002002000000058000220101012000020002000500100020008000a220060070240000008000000030400800c0010008001c04044000408a12600601020000000040804022000a00801a14800104000148040aa05200200108008004060000083003860040010600200000080040204010418200002810000800500b8000101c028000000004004006402500800008832020080401002105418200004c02080000004004000014042400000004001004a4000040080004104000440200000248300040402918100400840400448c00020000080304080480200124981494002000481e200005010004814900011100a000000120020010040071003820000000880a08401c00110a145a026448041070c540110400020804002405000102080000000002400000040008000a000402001ca600200100400020400010040000128008c203480000200000000001240020004004430804010000c032021840802508120340410440020c108004010040000010000800401000c814010064000000001042080004200000110080060001200002108001008840c6602440800000020401201808804000003042010426120100000400322500820400000a808040800042026000104030824282000000241000000100658060008800482090010812080200410020410040800000480008001040806802002040100000002011000820005080000008040440c101000001c81400004002640200010002000802010160000000000108198200000060040004000004114000800000020080004020001000072180018000a00080600c401000200e000008010200000001002088000000204029240006808c004481002000002400a1090108400024099000044a02010100c820012000180010440158014201002043000018000040030800800020020028000004020c00020800000000000080600201420238081002040000c0000000400000a8481804100082000100020008060002010044000006108000081040410180010091426010204890040000000002440400088018000000204000080000088102400000000020008200812288001000006000804080204a131500410000820210000200100080100010800800002c40040002008800000050008010002000400001000000002000080300018045880c001800001240830403001a40b9288002408214404000208120400400040c0008000001120000010501114090008008010980241c020008000000084040200008045000000d90000082010904008800000020440102000000080001040020052060004252009010012000806021000808001d00060802001008008c000413400002900000020000000f00c04000108800000000000104002020290844000000019806002000121c00c000084008c180200830000020408014100008088000420000001008421000000004110004910408802c0008908c00e01820041024007082400006000001001a00d0002011060000480303203000081000014100010002015328801100800000008200003324100001000001840c80106410200ba000044002083004068080008800682040009001438004024000004001004308004080044508000d08001800080000020240000502081000000000008200000002083200406300b00e10000810802040026802110688000804001000040008014010010838012000805166404009004004400361880004000080080028e30580020a0a00400000008000480000000500402200100022c610421000003020058200080000000101a003800c0300050020000240028211004400000020200800040017000484000090000839804704310984a8000000052001206040328000100000000810080001400210410801c030408031400802001200280718130b9280009003c012104000e020001118001403000000e030400008000988241212090050038000200004004c0070101000086500020039000051400180080200200c12009308100006080000016200000400482055c2210000004000008080244088541040b000020210000008000003804003202400420000020000088404008000000001806001802080680640000008811000040c0090085a284400320880124800110180028300002c04204042d00100000800101000011a0101300530820001800000000102001000000000400a4208028028005018081c80000012210000440023100c900600000004004000000000808000002002104080000140070400048000800800000202400020002000000000082004001004004a10001000006008240024008000028413084802008014201110c0060098000808800682100800202220200000a488080448028001030000100000000000021c1004000120108004482029000100910000000c0283000104000000000022033800108804014010000924212010800044591206104008020204200840000021208010800400800000018002002040088820c00000924084000322018480800004000080208009008008000480a2080000022420401802000004040800008002513402000004812200000400100000100004224004809201000181002000040002128000020040400002400000100400800000c400200c1042242005090100000c2104182048000800020120010002030204002100000010680020080081040000400000140c8000630400401c0000300000001420002008080080108001408c001c0802082001000c02008801004010010080500020329020000000000001004062001201001c00010008848100008000000101000c800000025804200400080ca0802010a008800403000101080100010012004000102102048100200510080012040900001104808202200900011001000010404064002000c00861882080000410210002011012000001004004100200400000a00060000040004000000002a08402001000200088010100030080024008110000814400041400041000000010000004220018008c00800004180420c00044110204802020000880412200000870032400004280000408822410000c01800100044800080201000a0000000420100100200001060208004089105104002005201020020000220800421000460002000020500214000020801040040022100840c121004c5040d0000018236002008220080000010844400010200020020004880009060400116800100082004100010410020405008000004090108120000830040014100202208000882800c3040108209004804811000802000000094910000120081000204100012204000142000104a801000000a24040000a0081086488000980000400229060c9018104c0200200001030226410002006041d8028c8a6648022000004081000008010000a0040004000244010400002000200202000001000000208088088000041400004000200005000040a000080400200008810801400408261000104400180100593c2028003200000c0000400040e880480010000c02186020020002404000080000440110118540400006000a2c01000049100588000000b018104408402000000a2020304d00020021012002004240130200000010000004902000000801000804002401400042100600000000004000004080202300200002401000000000281210020050800a008860840001089020100010d08804040a000280c00000004105000020020308000200492000040484500000022008004002024209084e200008000a290284002a010020c01200244800400060800bd0c0001011842012002000004510040100620ac0000400000000c040200051000014002100200180648224a0001100020460a004010402000108480040000081078000010008001204200000485080110020141100044110010014105000000384804248118018000060448083008124442080880000010049860040109082004000000410001014000094004012110008030000011702002804010c450400624180242220005b906402080882600e10400100001040026000000204520060051030921000002004000481010608100881300090122000000008000000011002908080001800000000500002400401009c004010000005a000c2800204800002100008019028082004002083c00b00032400020080000408024492100000802040800084502040100000000010040001000b80000300a0140008206818084c80428020000610548020408060004004081000504002e00081800171180406180000800000010c01000202980140080000080088200000408000000000088800208070200000108000000058802401042108100280000100030201840000000400100002601000e8a0001451220081624000104284046008002000000002008100088002042000080204414188a0092043102000210011520008000c1004c00330001000006004802a1200020038000013000018000010009020a002000c100000800000004802000003040010000480204002004300040910000040400804094090008040110800060828010200818c009002880400000000340042002234002200822005082021104300b401010884580281000000059000240000200204002808820000040080e180802008204430060420000005000000001020a3080002481218004120c80601000c00330210100c04430011010008040003000c0d8282000898010820200002800404040201400018041010c041084000001011008a00000810000070202012400004410c08400040004008101000000c000430c1800002003300004004c4000002400200400000802400841001000c08014000041c009000000100000000810000100414400205b7008000600403c80080041080a18200808002401800803040809004080821200008040e022220900040444000080044003040001400100003628000010080101010001000080710800c0008508000008000020001a80082042040138060400490900001200000500800000400a601200909000010080002005202102008800c8084480001420020c0110000408a0000004006000000920a01002900102099004001200451844820011080048088300050010100000010088d004003008002000200200010c1000000021441a02083308000a04140080880040000049084008a03c00a0000802022202202100402050440004400004400c40080024002040080004c12310800041300040044084808080008900000002002910041000004028420008201903000090811404000042080001000040148250200000823021804404000000010010060008103113000490200800e0000014010011001201800000004000400049c008900009100810c0802a086182008400800000a22002002900048080820922000020002002448b108800800b00018806400024930440400010000114c00090a06402000400080100058040106408000087000100c0420022221004800004001a0009240c40010c1166040200030002048040001081a21400400400480c4002026000008c21010800004028390311411148000200480a0010ac00010001c000001200000444000042080008040020900210000001004840104108200890000012050012289400408440160000a0812a000040010020000800040004440010000330020044020830012000004804800c10041091040031420bb020080284081088000800810014000081008401904610400400680000000012040020038101408100800008000830000008140020000041001040c0021010000100020102000002000242081a0000201019001000102a122100010401010008000a0020202880209000400800009b004420040200280002018308100062040101006044010042c0000008024038000804042000200290008800400004020120002800b8400428070a88042010000204b04400040000180410318104008280005001020004016100800920000880414040020025a9000080742324200808484da001000004034021000008016031100004006686300c1022404000008400020000000280800404100029001030020048004c000040008148880e110080809204410002000000081044004418000062004042c024901003000200003e00010c000e006102000404800a00008000004341000000690200806040820e01804808820001000111040028060003850402006c0000402810000473008400000000182500c102000b00080008000100080200030000000400a2422082000800dc000200400000130002001400204000200000000080800890800000080000044800000000803000100200402042040500000044011408000200c02001000400401810230000220002002880180040100209004340031104204040202504004c208020008800c010110000004800000900200002400000400910008004000000404a00801840000080300010020021a100088450010400082144000041001145800000000900000000080200024a10808000a00000000020000000000094010080800c02000000a01800020380800000012001040000800000000480200080140040044024089011202000400820082080040400000004c02008462824004100082004280408028080010040100410204000089880400480020002000000000052c40800201100100900500040000980000000408080a00200008410020000a0090000000115000180042020000820003001112000080802a042008001aa2200000000a02200900180800044020081001042002009088000520110180000020002400080802430290a2000000010000047020c40100000008401000510048820024010831014800001087048442120000408008010005620020005010100020820011a0000004101201021020060000002008100018005040020002020081cc0084600010004000000009048200000926000010000000180000000010b105000260140000005801404008101e00000800002081c20000002800c03d000000114086000009024000000420030088041900044010121080400001858020100000004204302285c0a10080210000800009a104000440000484000408002c01000001114c00020101084002008028000c104a020010809010000802044008172010000c01000000080030100010a118022000206008000400804801008a0400080400048100110000b004414820000a0000084208020000002518604300000200040130009000000040040024400200001042081200082240004220011041006010000004000400028c014201390000000801000200000400004c018000a1300010302000000022000110000120048208110f004010000008004500009000410000000000818a44004000a0004b0021001008084220000c000201f4811044001005051400000001000100400000084020c22005000810800010608412281a0000002620000800190400010021008809201000000cc60648000011180049010300c000800020a100000203400880880000183010c1000002484204088400000010811061001040011006e00208000081010008490008202008910a0182080146110050200010208000000000081120c800200002001820040082102000000020a1b0000000001090041823019000c00880101204c01004010410002001c02250040280000000002100000014460090008201000008200000080080948c500005210085222008020040c4081200010028000045800019004080000081600280081000000d80002004838102c000b68c0000488800300100000060010005004305108001000000018208104414044080a10800000843240040200001200020082004060110810180012100a810801002410840200010040000c00420033002749a00203000110c004220000000c800200510018800061200000002010200819090020841511040a0000803008804004004001125003060000004408200108000800040400001000600200000042010140000110008804001300011100600009180044100018c00080220001001100040000200a30080002040002008210001812044840140000024298a0000000080351004000100001044013010000800a00788004000202082040008048020000000000000000200640018600000048844001800008000a0025080000024000400c058820000001400a800020c008010001c040080644c0803500200000c002820800180910004080001022211001104006c001902040040604000a000080c0004000020009048400a08001800020000300002204080002000006411000104000d00000500660827189880009000190200050001a008400840450000000a00450a2014001c000006001040820402c2100180020000010000440002a0200008010401100a00040000208900c000001005021128080000000428c20103004001005002009880200140018000010010410000001000201408040000400005000080000428a11810022009400e04000208220050030101106080804000a03000500c04000000000082100420000080021c88210140400080210000400042110000008e00100001000900040013080000202020002080042120000000800000800200140000006008881106010001200000040400004020421004001a0004080000000002000004118004006200120000840040100802900004100001000005000008600000208204082000000000000000000000200014000042890000480080010001002006002a001000d02000024080400701010020060313006101000882000491180800281180a20a10452818801000042000800008408880000000008024030000000024000200802090200300000804000010001000000400400010c0024000100000022040022000000441000301060080220003004021408000a00c808c003018110000105800000144000030040008000024000002d050000400822000504008220902008021000080048012a898310000012111204840000011200b8360000048002001400338100000480000180c8002400002000080098000010001008002000806a0000802002414a0a48a000004040020000240420008200016400042034042848448000000000400000044000440004000088000c22c002500400026082000b1004811820820085804004314408010000040780000000230003000040000182200000101000000000828420001084000001204000800041100105020240000008200000020811000400240580008c1400082a0c0000441000400000c4002000300009c4a21000c0110c22820000384484200120000400000010004002001220448012c8000000030a048040002020a81000100000000808481028482400000175004308002202020010000808100082454400000212a2902200200084210440004008064011100010000c8106280d47200000440230920040201ac025020002200001804100000024090020101380084008084c0004000081008020000808021803000100244014200080008904c8800000010040010820084012100181400002000000044000082420048004401b03063500408000aa012000200012a080120242030220000800406402d0408800020010000004080080082420312000000041022202014208a000410000028580800000001250000020000c4000001101809028000000000044000058008224800405020040100008104080012040000088120004000410000480201141000981208110004600000000020000000300112500140000040090008000500102c000510083301040a012002001c100220822001800000222680002844025012004008800012200000000000142009084000019180a40825000202084800084220861140006c0261000400000a020000d0052000810020004522200100b010200100200300040100228840622000000301083440c22800880024002088000002330011004880000080208000081220800080804104210800226002601800020200451020040160020144405c04e0220830442808040202004000023010a0000044000018000076006800110000800450000001048202001008000000c48000404020100008080050580a0600080600b200080000c0442000004052013400c2c81004120000008200800101a800800000001020000001001902a2004142200000400014b2081000000013001a0402000130421010ec3001220000002204100001008460800090104002010602050f000840200442c0a00000000002100001208c02080002190033591024001021000406410000a00084c4000400800040002020c0000060090200801004a0260002080481005004144000000200800202240004800400000100120821c0008001908009000005004003000100100020080840000380c06004020100200024800041880200201200088102207414001005020200a209104000110800a0040342020001428000c000400000405080001800400020400010480002010200428004400304804402300220900004080820842100020289100400212400020080180001014800404806000500000100020420098044010000013201000e000012800000601000800c000210040065000020000094000a00000140001007021200900000430000a200c0020080000c0002000100802000400100100000044042100200e5020004400940004010a119005008402008100080261040002020001000400000100800200004100000000080008048002080120000802041000080040200000311220012000880400800250080080000200100008040610216400000c004204002200001000108110300910020400040000b400010401010098285801000401020000a0010000001120280802000000041001030020000000d0000800004000108400048200000044052122045820281213b20020071004104001880284c0081810889020004004050c04802100d2810018000010240206450000144000000020050110464000280104820480000810080061181108280000010c000e028010008800c09404800002050020408000808000400000000008028000000c00800520a00800000020a02000a0400100444100000000041000080250510411000000010240100414000000000000087000000080101a202005204000e20000100c001000100100084200220002820122800090405002100010000490080008000040000000100a1c00100000104041040482009c0804008060380040088006411040040442040000822000308450000490204010001002222008100018040320130000820012010114001000841404802200202008010000034000000090810151030080208022040000040028080100040820043000002202200200c00208012904004068010304010140300810c22000200006000100320000220180580000220010880820094000608020400b800088000102400080a40062000834508044000000820010000400000080008058180430224a00080241a0440100004044004120000000022a010c0000183445404001880000000808008280c0010040008a00801012000800400a820c0282046098008240020000002042100000002509e0110101000504818c404000a08000840040004024098109508000022000080000802400010244010041000090001002010010800804a0004088084a000100401611448002404a00400702018e0040000401084000000080050101040040002008000010000c20000002000000200c000c0008b800021000180000004124470002008a000108000021000009000000010000800000000b4400000020009c221001000800141802100520000022c04001c26010404b0040001000000100142210201600024440022008001010060480604826000100009400208920008020222082400104c048200002e4802402280210001040000010001200046388100408a000510010c000015000000200880000890000280000099010800000101200004008100402024000104002048025008040009814008100180204802020038101102004002020200431240041000000014010404620208020c2080220080018010040e050000803842000001300000440002004000004082008000068011240020880000000905402064001001840000001200000000000150000040020400028c08014400040c8220300104000004800201000208000504410140010006211001000c0470080006054800400110028800000000000808020001880c0a030010104402404610000800500001220000204020010002100160c00100004b554000200880020020040801000000002180001000c002004020c00880024020400000220a000b0a45001002003204201c10d1000100424014040000000000086084310162288000028081c02804008002203b0000046014008084000402400030502102a000d0000000c300001008000822000004880000220000c100008221000402202120401008400264600004442440500800802200320042c4000a904088240200500080000c90020000205080664822000920009001010100c10200110500080040002a8800490001a0010400000000000120104205110008100a000200c102d40600000020001040414004008e00c0a2100800424400000800180001208000008300001000001120100001000083000080180028804031030c0800080080000000028380881400804044310008000080450080010040002c08010a81800220000202000010008803008020000210400700500020ac002004004818000c000019005c0142300012008000010806002c80014200010000041040010002002008010000802000200008003400308010454828000c86004041080118000400000001000802040a0000d0408000020408000800301200040040601120000201400002000000060200800040020154008190000020320400004c0800600100489080102004d8100050008810440002300010c009060000008e8028008022092012003028010800100210101804000610a0200001001000000a08460004100190d000608024828020400126800100008010281040401000a80040000004202800000600d02d00804001300040020818200104058000000081000010000000002000800000004008008000002000000404200004012000820009080208040520401c000500002841800002000060821011210021040100000d11000080008000420182000028006000610204a012892050400020005b80080004700150005240040042420106000008500200030080920008204000800800040803080418840400011010240900823200008050500201008061c03002008440002604023000d020910080000a04902604c0246c040008002000008104018400a22024015a4042008220002a848001004002040000400a0440842001202009005000000009a0480204001008800801610024300d2004202201002800608110004812400830000a4000000603e40000001100308089220081441a010048802805000000116041300c010411181800400258220000000218108000340020040001120110208112000190800800008114900220c0800404000208000801484230400b00208210002000048840080100008004400100080860080040a020049140008000000204013401000004883201100400000000080081806000008400a0080190080008000012000000894000000180e002008000e00200401002001018024040420640001203100108000040000180008220020c0100080840050001080240808120010000a1004012080001001100000023800014088004601844c00400810024001004900000020e2009008000010a80420000000842000040200000880040002002111221000a1800011003021000000208080001b00180220240308004224004000800802001000204026020060c8101040a000000060030002006000a80200200048030040820099020000000000220092200100081090040002002820000110040000000060204000240240002000000400c142808000000000500845881300000004134004004008000081002102808910080008c0814000004200101010003010400000010002001880002102204a080c400000009000200001080b014000001621000510840240008004400300c0002092008000008000002100009010004220000044440220200000008048201800000800000000081080520008000008800a0020204000040000080000042034214000000028100118880200018488080000101000104400100408a8482008080009308008800000100104022010000085026600010005002506000000a40a0004208000000220621000182042380050000440181410100800080080a2000008000100408101000000209002000000800008000100090040080040000002b0000010080280054005500224c100401804c0080800922080020801022004004480a2001200080005d003200008000480800000082420100002100250030400e00000002009100500401400620008000000006808602408500400240080a0000014000400401000088000110128801041028001005908300a160000410800410900044140000008008000200001c02000401000008010000031400808140821009000009040310200080040000200008000010888900000482300100500221810040180202314000201e04044c481000c00c00688100d000040a0008010480800005006849402000020100600080020940801428440008400000080820580800010808000512096002909610410e2041004004004128888000c011348804405008081000302240c20000000002302110885a8468000100140450202080208080880000240000208050001010040000844000000104000b20012600000001045100020400000800821001000080306024420080000409048800004400020900010000214000c025000003100120000000600800c8000804010009204003000190006500000020740001040091580000074001400040201300188200a00020000000000200001c0440080080005000025101010104424002000048000000420088004005000842400000c00220d000800030400200c801000801000006210142ca0000840060c8060901000000800040400001002112089000000826001000000c020080100120d040100410002100208022000892004000100400a0050140000095800000800220180001441000608011060016140004120400a20800c4021140110000928480102002004020304080a8000400000104200100000000cd8080001000400001c0000000080220000020002000800008080c04828000810001c1000008100400040000008080044000202000462002901000c411000080144902090020128440000000008204400e000100002002005801400004088106480088c8000050300080a204000200801400000088012204084011000412840a0100000800015000000000202200a008820002080000c0000018010058200c005008830000002001804080000008004410464020041000a000124482b00000200040104c802100880808004000600980c00800050001040020004b0010040208c22208011100a104008004c000081011801009800c0088110231820c200405d010100010008000212000200800000041008004282001300049020020830000166009258000000a40000200001803022001008c004164008000100001200000240280344820040840008910180104001008030000820000a200c02020000000190001000100800100000210000800400028040040020600206404000440a40830481002104992000e624220006063400003000004800400000900440400210088800a08010011080060000000000200000504210001062427010904c24000200100c404000000208ac000620000801000001000100000029344080081a20004808006000a0000000500004802c28602845c32000200000c84298000a1000051024403000040205011000000024002000004000006080002400d00090000080816032000002400404480880020010110100000102090008800a0010030100a0141800002800a002009020880512800821310024000000100484c081000004800600080010024000004010040040080004008002c206002204040022512004980005023100c122244120e80004040000100200450005600200020000800582006004202008021800000000144400404200000008441001000201300700293200400400000008105022101001004020922000120002a013202204e000080100a00c00840202000048000000020400022012000200000004220008400002030001000002427011104000061030000080000b021000081100010000040802008000180000000004000041020020040000002000004011090400001c8021c008040008048088004400040080200000010000008003001000488a02a11000040a4410000400024282280810108020434010090684000400000210410049880000482200b2000800400002104100108800204012200132000808004000400100401200000000080054430088a0000a80800008000030c50810820800102100404000080020091040084008010008000013002408006680900013504a1000001200020070241020080000001204901044b020480005000402000208806000040000000024000040008808208280008410008020102002040014004104800022800002482004010020400203010411001500003c20000c0844800080040002a120111001020803000000200204200090000830000a01002500421008c00400000104920208000108012000062001000008000088230051404000000090050005402304cc8512080000002001418008130004602000080320000200010440400008010c0f00c404240820004800000282108810020010409042180002080900c4021180010800000000100810100182300200008010008000001022001000084028c40100000000022004082004006200000040c80020010040002001200030000002800511080810010110081051020021134010444020048028c0500030000a80044021200800780200200420400201040c03040a00010100c1000410200000b040002401800008206481020400e002803009900a0804100050200104000804001000002000000100008012090019b020080010048240200a2008000001000081005000000000001900008220080404000851002089824000208300880230400008180020104008180020410008800481040080800c801000010000c0000410c080004000901000000010064082000080018120000800000001200880408000100902411440202008001c00610020100400020010004000004020002002000423000a0008000100890044104000904000128008804080000160000c000648104040091000922c801009000004803250102000080801100400002282004001200018080d9000400000080000004244080100002008000000500005300180000440014111040088c6080830009004001060086000000784901400000010104092000203c480001802400011800000401202300010a00811000800002800080030840c01048000040000080000188000c080100004000110000082800000820080889040000006000000802040c1041200260107408004640000280402049100000208001060001001036028200020c0000011008000c0009200104040000006800000a440011213001d202020008844000020011828400000081000101000000050400c0016d805000080144810144001260000000800c040000109104000000020c04800000000212000000000000038000012f504000000004011204010308800080000012012011040406240800280308844100000021480022008c000041000300001800602120200008000104280010006000819840800000003142b0000483008208012002600080462262301200414028800288802800001004300000010600000c4001210008014c00c001001008100000080100001000000008900012021000101110041080008000000210180404c0002880140080000000200022001182040004000000210050021210041010000040a40040410120088040c0a0000044000000060040921e0080208000410021001265009004004006a020208108c81080420000ac00000001004000200000020000000c20210084000800814001c0202000005808060410c000000051001401e100080002000008090a202200450808440000080080008202800000040741228044020101000480010060260011000000100000001820000000000402001008000220002030000184020044010008040800040000a000003000082004800600000300000000100000020400020481800800004088000002000131d20000044142004001404810040008002240491108002024040000020c1100200010800021000220288000c4010080080020200410410001401003040002080110010008040012080000000000010000010020000084080204010004000082122c4000040040021000024a22401800900a0008000701000012094318c0080020118829104040c0220098000000020004080402400010040f00454030008050380210401208000202840024000440309a80002008000408881008028901120800040a30104000826006018000000000000800840a0014012800000081010088090400821000440002008004a0200042010088008440000000000404006001400802000221000080024000000110100003200102000000080120400842010800003c00014402084400040000122084094090108810000401000340100000000110400032002023000022400000882080414000010441080426421002060202000100844452380000290020160000000000008110003000400320044044222002018004c0040000c302210420020200000060c22201100000300011824c020008405c000020004a80c0884200040000120080242280000090450000000000001004004200004040020014cca0441080ad50c00026208000500b002208a008002000050020000180140084000208200190c0005046012000029000000040011000000208100080421080008200100000400064200c10000080004080214108401001000000800085480000802482400042003480300018180040020000800860022000002084000008004008080006200014000c1100000000040004010008010450040000000228400a34000084204200040880e40428020004040800080401000100c1100011008001106000060001043400008800008020080200000000081a6c0802010040004482000014080082000304040540001108001104000000080420a020000c008088000a002108004201000c20180080010800004a6000000288004002a60050050044004091100610000001040804210118008902100000062000cc0000401010000100420020800040400018008008020100032000900201024800a2200200000a0008070000000000000040200000080409101882000200024004000044000110e0090032820006100022000000cc504000400000100000000008000404180108000200001a21002000000080814120200000020980008800000410000860000040080022241004010a00019024a0400001001030002088400002004020004801009904100e822890044400000080000421021000144000800000208300900002002200480000818000021005002000100202404000080050061013008000040a80200800049a020000000080044180028400040000001042202100008000520600000008000002004008008610800042060480002800204000004e0000900004008694000212020416400104800001000000300205200488000000d10000005000d00000104002060220010280810320000011030000000000c0000001040000e00010000d0002000c24092000023441a910158100002420200040080204c4010080000100108321200112018810040048080a80000000a084201006000011080900001003100004408011221040812020400a0000409010001088005280005000404000081144000b2480220002400000000808000084000022004886100000210880001112000000001216100200800e010021c083000100208200000000180184004072050440240008000000048a02001041110140080044010040cb00009800010a01003000106000400d0008090004a004000442006012410c0000440000010034000000011008101008000500048428038121045000004c0020000200200100008029082800480405043100000400001038000041040003000844600119080011080022220004004004000800065804010100c0000000900409000001001001020a5004800030400002800200084408500200810021025040000000a0041022588000022000090002420100000004000005008c0020000000000980400002000180040102100000c008a02004401040000003800800080000340000000200002000803244800620004480080001000400005210601100802000040080c403028018040d0004010080000100840002000000000000140000014680002800000089000a0090808022000080000e00c000804000008600100002000108000424004024000094000800030100206280503028180000c00000004007e000104014405430321444810044022400400808000001400002280002700c000210240080c8008002800001a00201000420000402180100022000006800208844000400820c1010000000000001400000080402400000010888028010000800000000302400a00018121c80808000080000309c004480000023400011200008008012200020000a2000001c0400000012004008400802180928000400000812408464c200400000001064010004406002000001081020008400800220102001000002002000002408000000038015020820008021004440000000048001120802010005600020000c00842322080206018008a0004000284509188010e3210080410000001200000400c6200800402a01401004000ac0148210000020000000090200860440410000802000340008804001003009801000002440010010000022008088040000080822000000011002c0004810000102801c000015004000202024000800200020080400020104814081200000800915080020040112888004808000004000201a88100000001944000040424003000040221800420050802300600000218200000002000002000408000000408560280085124024194000000843020a0422240100005802440244000304081202011120c882080000000006400022092004400400400000008860000000a00000060003004800c0080089010800044018004402001201000084080000824001020101024844040a91040280000000050cd200007000802200400210200148442200030044005480004800100c101001101200000001062001040000000038020000400802000401080100000c010101200010009001000c8000c000501800214a080c101408a480013408009000a2020c1044009200600204004000010020002a1000000000040002000100101000040000400006000200488140810a010400200100240040800000400110000040c0040010200a8800040000a000800000080100000220930000440000000010480608000222801801440000080090006020002004202c040800000204002168081c4004000100005a00020000e000400000200c0008000900101800200000011200400444100500880008034c10a001100400010000004810000000e020020a01b00044500a0000200100802c080001020400020402144044104000008810010010004002102200010000408060100044e00000099008160803000800002100008009000050000001000080041420000c008010000050000420008110060006010000049802001800084200010048000040052000054048000001080184428080801001040008421406044c0000000090011221042000120208800000a00040120000160408024038004000c00c120c0120000080610290041000282001c0800045044940018000000000800400200c0022208060480000100808011480100220820c4001800040600345c80840240260004040801002015800480800000a02008440011404430201102002000c80e28000020052040240401800008422803000089040100300080e002002300013521001d0030042041001000cc000000400001001001400080004500108e00000805002098000004800100000b80080004004082044000100040000000000008510248000002004000010044000081006c511000002401802ab080200032008004000001200000004100000060480001100004210009000041800000044080200000020810802000400005080900001040000020080140000010020400400000000402480004010c080200000a0000042100304080800000440900058002100050044c004008803000000006220d241000006081004000400800808402024102000018420c004810000804020000004880200080010000008820000800000000000100002000002000001054020008010401803001500080420124200008080000209010000200300800401062002a020080209a000001044200200480004020011c020049482018200297022008200c28430041102003028020100000201820000210000040008304a0864004010418210c800000211000800800022054010400000009404001000000c0800000220008330100000a8000100000018194001000000000501000000100981004030000100024002040098000c1000013004006600c0082298090001004000001800100400200100000140800960410004000004d0088820000006004020001a0080004010080240000024002000006000004208e50090800450068000020012014600481840080000008000088480020420900000004020000c0800630200000001000001001100040040009020100020810a100001450861008000400000001000881200000004000218232000900008902111310e102002a020008000000000000400000000001050042000417004004800001a08a004012022002040120109004080127080a01104104200300b008004c0044100040420808000a00001040080010000c2010000002002002c08c8000040000412400004410240800180100140000048082c00000000006501202280202000140c04060804000008001122d400800008804401001104040200020000c0906818210000294c8014010204001424a009124802200d000049000058200084080e81420000004800004011a00002c098088808004000040180000520001090000010804084000907491a24880000403000110086202102102000c000000001081004803208081108420400826200820ce0024044002111080103920800210140084002400914140a404c808100c004000001800150010008008004802a080004804020450200d000080010001a00400200000100044004006040000002020060000000000800000000202300000c48a050000801c000011400001004006004002080810201010900000009240000000804200d02000000340020020008000806105100022022200000410260900020120100010008104610030080000040c0020002641000000300000008c800104410000000080020040000043109600000d0068000000140260081048000000380200004ea0822118000000100010041002410400000000500070a502a004880408000400810100422080000214000001020400000002000c06000100408008040500041002200300000001480228000000288010000000004c0200000c00024000810002820002240000400000000080030200304040008004012000000000000048000800020811040040020010200100080500000002008220401000a001000002000004080d024000008400123022000c001000100c180108010a01010000200002088088206600400080000001600900c001102000004200102a41018000000902440000400c220081440144c018006008925240100080094201070020040000802000004004040121020542088004000280000130102104108008002309020400001041824810022412000a0a0482a80000004280500451002401040008080002804400030002418908400900040020081200420004404000880030000002900000102008088020021000021000100008004088000080000820200c40600214020042080a8084080041000a0808040150008010c6130040200000889000000c2420020002010000080310080480110000841000100000000000404240020404062000821509208800040800040280048002420018204000010104000200000100010080001014000004a020000208013226000800885003010004480a8113000800000a102009040040420210000000a0400002c0100a202000120200082a110220210c0000000007200600028a210c00d24001d20801000100114408000400801802000000680080101400350100000204004080014400809a080001011063009202400200580080089008022008001044094000000400000288882480380018000400804405040100000080f40180081200022001401004a110c100140008320030c20050008043082084a001200100c005003100010400200011900081104000006000308b080318090c000041401500c02404200000a800001000000c400420220400408150001000400120208089001006a0220000050000000803044008008080984000054120040800000230001000c010020082000020202234000406312210000312001048100804c000040000008850c90040000010200200000400000065801080004080005480400130060220440102144010800000008820100102c05110081005a02000400008802405000040084402020004144000020400000400884001002410461020000010000003000800001800000100808040881044000204a2002810804c1008010264c0100101110410080030208800410014200808c0002108800000820a4800014080840002001820a0208294002000044001910009804002000849e2002000401010800000800808108281240110800000002009000080000210000020040440040110004012008014441012080490002200800168450502028148008000000a1000a50040001018c44000000441000008240300000c1040002001200048242000000020000182000030002820201800e80002100100090104a000008012064882040005000a00d5a00008022010006088020002000b000000000000004c012008000060000000a2080800000400480020002060100308000094000488480211032008940c0021482000040000081208000088040100180020080100000000e001000010000440242020002400200020050024000034000204202401040c002400401041800000010209000004020002086000804021000800000800010042440000018220814c20009400000100208100004000000a2009300400021410042400060060003020040902041a004c00200000000983210100002000000000008209010000200801402040004080110248020018010010800000880c00301200000001428410008000001410200e0000124010082008800101000046108600101000802040106048a06c04108600200510440000005020000804009103401800090000105602022000308041800000010901000000410520a00444004010002000000800000201482004000180418100200238021000089000c000000200001000001800400004004000040008000040020004200000120090202100020108028384010002006802001900888c42080000000800010000006000001010620c0260004080008804000811304400048000102020400b0045000200224088208000040010800400102582201a20440020844002000000400030000000402000100002021000401a58000001000014010040200000c10000004182060002000001401800000200000004108120000000000000110020a880000000400020012000880104440000000008000831800a8000600020008440202100480001a400101000a2d212401000000304084000800000010001000000300000d14000400000000d11001008020009020c0004000094004124000400000020001600920c0000120401004100000010400002c09000000000220223221000441207200a000004a40800100a2005900000000004002009005802300020000504000810000420c038020010840800291202000d0000102208002100012000830081201000000504820c210018050001261000024000020a00805840000033000099a00200400000004800000860603200221002049038010000002004010508800800084407100000140010a88809000003481304000012040010080040800000010004008010050441000080910000100000001000002001008c08000000020001100002002050240410001100000800042318310a002000308291400109009000404001002100600000415004080401000000020002100000a218000020040004180414000040002210202008006208240018000454080001300002040000024801000000200104a205040280221010020620a200600480620804012000000104400880000801000086000000080231800664902002002001004000806680200121000098800010100883104002200000008040000880840004000188004000000000c00850420000190008110004088a00000b0110a18001820402010100201100404100c484404020008800205210188080204012209040a80000000004100209031108808041106180204000204000000144220100130014440000411001880288288000422340059000008448000001112000a00060102001010280116100020100000000000080002000808010050190a00008028020058220000100084006002080020c0120206202402000610810519021080000089284044000428820c00800000004113000000000240480080000000080300010080e4114010001a000c04085200800900021004010000c100008002a60420022008000001000000000880341100065004604302801080001001f40208808044442c0049000090300180200cc002808000000420001008800005102000020008a22a28804000680000000000000600000020040011004001060000001202001000020040000000041042000000800000280488020000082008024001000200002800500080004000200000030110041083c02884601800c8900008006008004000400c005001808702100000820508204510008240020000c4024240001128c0012042140000004100108180049010040072140802e0040080000421002402080000002900000000010001800080000010000000020242000884448690000700080020010198c01002000001a884400a100111000b8420a228100040240020083030a408000911008024013018844804409600001000042024120010000010808020282000121800100510001800000001000011800010020000880909450220089000008000011000c02001041000002540010480000740800082300801608848004d000400040084a003002104082084010400900001000104008408404010020500000420b040800040000181808052a18010000000900000100020002a001008820810490000001006030004000000102004004880500000208100c0000000220000800891a02000840083106000208800468018040000008180018021012071081041000000001640480040881000004020201880e2c21080008124440200002898400000000100000d0000000100008001000410420120044001080040002c20020020322005000220020040220000808009106402010108a001010a004000014080c1010043000008024000074088320003000940000210042022051b0010810041004480000001000051000100112088804402a15c40808000640700050040200800c0001008020004050040010801000003903080d00016030000000040404004801004000200060020400200000680001004006419040a0120000f32c44020000501c42100040020900020001028010000104101100a440040a01000002004801204860848000020010009024002810000500000800080041000218101008101440000000002010303108080c21000880000006008880000000400000008426100401030000000000020000492004100200001142000001402104200000208800066800020802220d100801204000028001060002400001000010018b008000800c330001000000802201000400080180a2000090c000000402400e000001010400c1000102000002010100d009000301000004001000001300408c20014020000000080018000008020041000000002200000008a2000000000300140128680022842026000000100001000180a82000282020600020020012000002000005200d000000018000400040048022004022080520004000051001c0000004000008000880001100180400000200000084084102840086080010000220100202488022081248231000910802004200004c00000061800081002002100c8100062000000000050840001020100102140002000420420101098060200008001800a03100006421001000000000000030011185004002290208c000200008300080020012000700c08000000004014606012000400008020011008028003040045008000000000400000002200105004000208800c0300000110200000410880811c030200000082b008100908000600000001120000040800002400000002000050000206810100000000090000840a4c102000004406010201000042040040000158000012001002380000242400410c21080910040002000000400403400200c408404020800200808100010010110054001108180082010281204e104080800460801084000230000400011008003002002800240400000000100001000000002a08240080006800184200040080410020132a00800400000000080801830810812088048010110c000064011010820000042c000000040000400000800c000004018c0002102109000200460001620483080002080200000000001004000040000008080000000010020020000001000640c412000004c10020140000002000030010001840810000006000401c0000028040000000018400000800081100000308020004011400a22404a020200000011104080088a004004200801001041200b8000001000001000800901032000810480960101000000904c001480006104880240012800104100000000200401100080c010cb0280002000202001a3008a040000140008008300008880d0041020590418020000000002004002000800c044d00001880082220080000407020002200801040c0064018020040002000080904408300400080000012400040044000988004000a110021800800000000400c8041002000000002000000020808a0012000014008048000000808024100100408014028400110000281000009800000010080844200410092208a08049015d0000008810001800040022101008180004420440012020406208105006a11200054000400144020010412030001084000000001000600a4010008210000101840891cd340020000001820411000a04002482010000080600003010081002000c008002c200011004020800400500c4200004004018000580000000800480220110050c2106200224000240000800b02049020001009c00200004240188124500800042000001040180008000010800400800080020100800401160804020802000080300888100000810190084300019280100c000200008c00210002140003d4b000818002061400023400800000000581e000200225500400c20242000048242004000600002421102008000441000060800401000090000820400200004b4000010404800010020000000080000200000800040000008000000180000200c408200041100000040000000080001000002420000040510c0408006902108100001080000020000080008920248900400010a200620018044800801012208810108240000c520c800002400100050ac01210100e204800021100840000a006080800801000040048002104408011042400c818600000081082c00380481020000000400040002044800088120204800001121001000000014008004800400000000281022010900c2000900800840208200120820500020080008200000000000002000680020001400c20210001801040000000010000020800880000042020000410842001a0048110000210003080040000001080010000000541042000222000018000000008990412000409210009020001808000000000041900480000000000000844010110a40000c0202000010c18310030006141002001080000201000090088404010c0700000a20000100000010000050000040400600000020c8040000400080000100400a0040002014080c00401010841080020000000004204028010001804002084810248100c0001004806010000010062608900000000a0910209b0018020400010840804022200800044070220000044044402010020028441004000020400000000020850221021044002400100000800048321000000040006019008402200000004000000340030000000802009003000842e004004008a200010840800981c02000513080202020020b20000000180106080000000100050414140230420008010000898001e200801e0442825440290008121a202081103081000058204002a08501800082340010000460000008000020440019480058028a400404720c286201808c9002052200005240d010288a0048302000100001064400048008000001000c08c000200201100c08120001a045085004008020012c0480000004814140200010000194010023800806c102001000000000200820040000220020048000410062000b060100010201006200002200a00c6005110010d04411000000042010420892408210001011010a0684222000000001001108048200001001a004024808c2080840840442440001002002100100000620070034082006490208024444811200a000820024003001000600000080200004818049000900500004000940808102000020048201090003541011000800014270010220002010000000886006810600940800300080100008480003208000202022048100000540220000488040022902013c041000004006000c0201080008080400031080a0240000328024001802401002101002100800018200c204900022800120008082402000400040000414281100000c400600c88014e000411008200228002084008005410000030000812100a044400806180a0000002020004400824000221811006008060c02000100030841020d204040003840000a00001381c110400000102000020000040008000024040a210000020c180040004001880200044600200008000080440000200000090400200413081302c000824101080084006000400080600822c404082880008000081082204c80100001c8014408a0000810100800150034000004400101aca000001220c90000181000080000122000020488008009100000210060020e0004000404000242500020001000010200000004000010820940a4002000409a200022013200480080211898c000042000001000800011000080008000010000001002140c000840440002200900008000220000420024003000402000800001001084810318002000c22010001000002488002080000400300482000a400020400088000002210000002041100892080000000002000120590000400002401000a093000080000008c4802030800c08a6400480410124000000840000000c00110810880244008000002000000200000801006003008100244010028040420000000088001a2050080088020a2800c00a000000200c050064080404000240400108820061100008004000200810000c800040202000000480241008100008000028020803046400001000a0020040008008000200111080002010110044200242080409040040040202100010400040000140021021109404000c012010000041012008008010240204010000020050100088904200000428020002001080022082200000404400a0108000080908001000000004010240890000000000000040884900010040200009200020144884200500000014030880800802003204448000290001080004408102000b41001401001088100200208801800800020002804912201000400b804482000040050042004180100000230008804006142243200000011000b1280002208210210400440130080040060352480904002003280002084104a100082010405100010400040802588204000e00800841880008000000116000000011844c00185002980000e1201019000000403b00000800880340280800000041000080042000080101200901004100140862000828000c046102000a000402414601a0840000040000108800820004004002202280000020c02621800020008284110000000022040280000401002040200205004001000080000000004460001020808094004000409000000000c9282028800050000800000000808100080450040120080102c1100002000060140800004c2000089800010480c080000120c0803000000004000208110401000560000080000820408000020800322190080100000110040022000006800022000200800c204842008a0000314030101081120001002080008808140130040002004016000004020000468040100480001005008220180010000083121100000470013212000050d00019240000a4062130880404840000052400c0120590000000002080000000800601c802000202000801060440020008028110000408010840410004000250000004210a0c0040000031000a01009209048200c900008000400006401100002002c002008400800001008004882010001a00200e0000202049244000010409044002008101000000000884849002000181040500800000a004008a1004000000001000011008100007101000400810030408284113c028210c8002440002a040405820245108280412910800a00800002026008004800400a9800080214003200a00208000004c000260400001080000220100200090008800402922604d010004000100000002802702024000048010020011001100480000c8000a001304000000020000101000204200001800000000000008004000002008000408e000000000042080240008040032001820000100800b1004001048240084210400002008024000080100200488300000500000049010308005601000000100840000008206000010000802040000000004080209020000011048800000122001800010000102400012000211040100006280000000010001288400402040080002000102208004800c0004880410010a0104010804104002000040819110840818002400068b000000a000a6c20404005000000408004113000400400102088020800020040100040040401280500022002201080200001208008024040421030000014c129000000400420200004411680000080400226820000000001c00020400004210040010088012000400080800410008880400001000318008020016001420112040208000000010301008004000160030808002240008044902800100000000002000081002002480001200000e28081280080040000000100085100455280081000090060008040300200c008460800002201030001400002000400000060200000801008000404001989800080000000108018900022046000510100010020801000000000282228001000030400a008000000800002800c0012100000202000008100248000000030800900400004000201001000400101800f20000054000404030001000a001022934280400000402009820c400801000004402700916000006408002008309008000414000c8062886000600044800ac001108000000401061022000040000b8000000104000000100800060c08880001082408000052018a51c00008001c30000300328120001000044000008a000020181804000820000804240012000008040360000800021300410000408820c2208008008000200c00000000041140005010000048003040880001000020040240020800022240020901002410404a11820080040104084800040420001406828202001082c01800000080d110000000000026a4110244182488242200000001020800c20d00022100201000008410259a003c0448080100080c10412021021080400008092040a200400420cc0046112207018008800018800000803011110080002002010868640000200000080c00000200000000008104000900011000000068a001640001a0430010001440ca5440108020080001020c00300540000001a440950480aa02008000014080000001c2220190400008c440000000020822008845004004040000010c0320100200a0020100000028400c8c200842044000001d20000008001050481010000000860404c5004a80010030000810c410200a2000600000c0923812002001200701a008426400000008282041302911085000010200040504b0130010c10000032200280080001440120000200088000080204814240000420003061100040420009430404060160804481a0000020040004000400010140001020000060402200022080000000028408000000000030040c40000b8500428400020000080060400400118048200002000001842040580000a00210044082400844020201000000080040800900200112120000020010001006000000000b20000804000002044202010014c0080240400108c2020c081002002066400008080500703021090088204008008484042421440008004200200000200800010902604100000380d00402400000080200224002001044800010000800100206200000040062010000008100a010800080316010200a0001000100200004920402040084600220110000040400015001004003200600000800061048188008204320000020c204200085020c00012900f0018000010000101004c0002000100016010041004000800000a4010010020008010a00002000006080104010c000880000002181004004020090004000046101800002008010000298012002080884808082bd108040000000000088402010002501000004100102050400044010100128000100000c10200072000480080000405004a20e831000402000402000000400000000400000060846024000204a00201c1098089008183005032e3200000090000009084002204003000050000002041902201a440014004002000310010a0100010000020000003402100044000000404100e04000000020048000008510000a0209010094004040610400200410000040000401000c10200088a54000101a0e048a100000100010003002000840000200230028202000000010404000201180cb0040c20804080068000180004000400200000008208010010000104826080207400004920090868000204900788220000000800c400100000000000008088000c00420000160008300101201000240488010080404260010014020000018001801484000200400200211020840088148000010a1024044020080080088038410050e212401002050400401041200480030068000041804600203000000401400440000600a240004200200088000000a04008100808100000c08004a0244000000040c02202001100101201010121c00060116000044401a80013ca0000600000008090a800241011010644128491000000220800488880201a120000e0000100001000808210422000800100000028400000822009c0100200020000428200012000404002000112000040ec80000800000200010110102a00010002048400000100989c80000000800040040010000009000002441112042000ba1010400810c9800c000006103a08000001021700112240002001010020800c00000840100000200080000020000407000000802200240000000030100018002000401000920201810002410044101020915004000008004400a28009000402008000080000000a01211201040002001420009050034000002240030008000008320010201002180341002400220c00000010000180000940054400100010008300004002108006411000001e0408016008048400010083000c8800420818448800292241102512500200b000900040d80440400008000c00007054083001102108500000032041021830100200004800008810e000046401045c5000034008040200400280100110008040038420064011d0000c0848000009800018812100200c9528040000400000200902304000458062490004023042009244112501a012200000406420800230180004508080490c29800002a826000080000002090449822c0441108221408821000070401112000204100004003010021000c00000600400a00460a200468008000000180000200000000000a02880102289180483100008004010004010008890000900c02001900108554200010862c1180010000018028480224032000000046200408100040c8804008001c06100083e8008000000008040004002408104000200000040081000a002481b410002468102400020011001002420023b07080000424040281470000080081402400000000010502a006a00800000000020080209000010000400407001b098410118000829920446240055000086200810240814006000141204000008030020008200020010008000404200a000201808029020800040a060000002000108100420440004000800022000a10080c0406010038008014000008884088123210910200024000010080c46000108000d0000004011000400208010000c010800412885022000000c88844041401023a40080201008200090082a00082080000002003000000a00b00010100000102088000008100000001a0200321804448004012002040400e01000424800302000300048120401000004806009210418089400020180120206022000000200a010000040822010050000000008501000000a001019100108060086000000004022a0000028000240008040828002100c028044000308004250ac10018300400200100080008024000010020c0040080084288032020800008b06000000c288002500004000ea81012400040c022001000200046409100000010180619001200000004010510c02640030040000410022091000400460000480000600102081008024810d00004c401005685000208280200800080080110020008490220000246802008001d0400404000200180020080200800a804804002300c0208001208000c0000120808000040000008000000002e0820001086011004008424200e100004000442882004284020020000000200033084a000048802894080804001001020002000000090008000000018009014000204000821010000418240042100002000000a000000201002248000cc004ac40120100004002014081408080001388040c80040801482030000116000000800400010000000540211010000000203043100011220008b246000000400a80002000202000000006008009000811000004004004c400300808000090021000008002004120004000201000080328010120010000001044008001004004000806c020a001002412604021a408200002440ac1000c821801100100004000008018052910220080000002400c02000880a81020c04000080018011004802008010300018010821040822000880122200000400200420c802e406009000006183800024022c00200800001024800001818602020800002c0004000008024800400000640006490260288810240102100800000248010140000040b1040160540002100801002101000018004044c400050008060a01000a009000114010002400000110020000304318480000246000888008000000509010280009c21060001040104041009204c008000000002002021240084001a008881002ab030000000180200001000800000180200038020010091801860002502008008200000510c200608000840124050020010008801268c10000a800002300c042044002480902004010004800848404032402000002000000110140160204002048100a000904c8002002a100010400c0100c000408626001000204082001000000000800220480080202000010060020001a00002005042080a0000084002810001800000042000002174302888810608001080804000100200004c0000141008008108400005806044443040004044120000809c0102800042402008000061280400800300000000c0080080000040001011000000404c040000110000500000888009000000009408028080000020c8064402408900090082080841000401118000000040202082006102000208000000400040109800000002002000502021011a80000088040320000060015298004004094c00040450004000840008420002608010c40006000000480028410000840a142000088080044018482000000c011010010000000400c081020801000001a40100280200048a2100a010004300c0410008908c0000040100084004c0090005205a07000180100015244609040038020081000000001000a209002800008a108c00010000a054800000000610a200001000000b0001180510c0041000000100000404218000001000911800388000400b1c000000000002006042080010400890d4204002000220100018001140484600c200100001421030188400962009082084c00400005000004009142888000040400010004c2022000002081020800160400100000620800da406000000400820001100000092d013600500500000000000040020000a300080264420004000400420200000410100284040000060000024009880901c00000040c472810001c06400050100002004040000088200840400100c1002230000900024002222800c0000005008208204800401801816044102000100008012000900000202001004c022200101000a8c06092808000400a20008000a64004001180010460400041400144001400184600040a4110140000209e3404044224004800041028000040000202424a8000040000401110980040840020048140044126130808c0008b240010401000100100044462020041128400301800810c2002100004000004001240000c000102c000002000601203000722404004040008008804004088008041000811a0380010400000082007098040040204200800010048000100010040728600100409200400082450000005018400400003000800444328220000044060065008081000a061188b032028821008004100022003b000200401205480080044102410000800820103004846418200e00034500b100808820380020b108300208000520068c0060000800c08002023588448228260012008020e00820120017000000000008016006080848002106000810a0006000104007008000211021c0042f20830009004401a807908000200848980400050200980481022034200104002010280800040051134000484041021900101000800000a106000100001000a820040201082482040000205210040131060044040002210320c003005020b080a000013808010480a842001000108520c004101c04042004188404c800008a80c481000101220414a02281084282240000098978a446003009001420008000000000020020000040062003292000082402612a00808104020100080208880800024040210000000088000000018c002a01040808a00250000020040002018001401000200014000060040000140000080300400000000200200000040000012800100824002001000440000540600002202800080500000000220211c0018010000818800000000001000100000088004814822089081100031105000430208102080026001100410000852084990000010428000000c040020000c54080026020010052080400200581c41641182180100208000022024c0b000001400104100100a414432040220221000001000000000800003886000000240012014001040220002004904000800000088c701500011863c00200080050528401a0152804008030080298c419204180000000202882624100000100640000c8010088601c842470108801800401508004600040269080000000100010000c0200010100088004030000200408811000000482480208170040140042891004000002a00000000000001030008021038004800018000200040a20800310000000442000000244020400a0000003244108409a01004c110812800c501001020008806681011928a008000459000480000000000140024020401000002002009100540002100100803224003008004a88288800880802400024800000a2000002104520340200201d000400200850840000003310810000010a10a0004420000032000a004842001824000142100300c006406200280010490040040180100000e112000016000000108001022008100cc0904004190080214302100004c00000000c0002030020400c4440226008100420a0209a00883000310200140024042000001008c044017084000400180000c0080012a095122084004200c80008000144100010110000000000040804100080040830002020060182080000200130400102803008040394203002000260808000208108040088000420100001040100200400050418a405010008040040100010208e02000d324008400801005d210484102208100d0001001002c100004033000001280203048100400f80048024410006110120448002c000600082c80088001a00910a30060020040142004004010c007000082800200c030202208822048080690004c0013001040004082419c00408008a120988a001803404c0224200412012004882880000044000000030808102008004082020004410000004880000812400410620000401000880882088300080442a00920090060243800800000a0040000241402020000000034005100080400800018010800080006011008000080a000100000182021900120001205000000000008010008000050000400000880100800500202200c00801900000000089082002000030000410008023004802882100000200000200450022000000080284400011000800410008000010808040800001018008200241008c0002018008000844400088980140100100410000024a2000200230239080a90000800006014004901020401040440180000004000c008000120100000004003000082002504a009200118020c008800800031000888a02008080000420024002808044000009000a007820000111000608060180140028104c100680201010c10004881800000000130209080810ac40cd22620802c000a44c0000409026030000801005444048c00220000000892418840000800280104410000400eec0010c0800200004833012c40844601040402002000a008040240000270020080002400104112c400010619040c022822000800800c00000840110440024104140000020002400082000080180800000190000088440052d00a0440200280c1002806000000800804001800008002208010410004c202030200083116c00000480022000000008000001004110a0c304408018600a820430000883046810004060440c40000010000005081948080285010c0020000020600130104c0708802008000094008080304a002000c000041104000000008610401118480000081332081010c000000c0004084008010040011042000014204000104010404c802200820808000060904a90018000004080400e20320080000002280200000002204010000000a00010200a01080022910094000a0880144144200400108027808000088100080404000000000c00019280088008068200000808423090201000080018270000000003000800211301400508000000800000010204001000010020204000000380080000a300040e010c1020080000c82204000029000201401000000448600000020041002084048000a01110204080000090088280000080100008a000040010001c100013008448000a1020880000000628000000030a8911251180040020010200401800081780400230090004000880001008800008000509800080420082400008004001011410000811201008010000000080003020040308040006110200500020088802042a8001002000b082000006000511dc402102001040100218140100422a410e00e0000000008420000440c0280800008035001000102840a00200080c680902001024410000200220454024004800c0b0220103089d00601801008900040260020020290220107200000800c8244080005064000420000040580611c80080c7000409200606800001120400060150000142020000009020080023002a8088820002c418010020420003100200010000a006008300000000002068120000150040804058142400000009300c808408031020000200090004000084228008021400002851082980000100844950440020008c044012c25106800104041800c11900000020000042004028081508902026148a88900208002160951002104004006402000002c008000c4080000408404002a00002480011240300510200860400400040022008400002020091c2044004020000848003010182208010480252c180400200101000800200000008848016800000120000180020102001000000290480904040000000e0000080009006008900001011180040018042824008078410800880040180401000020960060000002020000400189200011900420224021010090104918020800880052000084c000006251200100060012901040000040430100404006b803804800400490059010000280080044040200280608c046000020208d0010000082102004001011062421002480004000228920204266000000408800a0140108192400009430010480022083000000000500004010002000154011005180201910000000043922000044180110000000c04008001384040202002000248063001000202000200600020040180140200041000106001a48203006208004002440010408c01044003201020a009201001800c800458000001814041540040400d0122884080c02112000804080061080808044209120000e0008100140000449218422c00000100201000810400048020c04028382130000800020409002000500000013100000000100840005000210000000504e5104006384008420840404040100040008008210008800c280244016009040004000008200400000020008010006000001000840840001180400200190920040020020804008a00e0090880010000814001440842001000000100020000010020000048002000000008100900002a0012008800100c00410000440000084001008010100000000000000a00300a1400004001004020426e00000840243088220444000002102002000040900308100008100020003002804008020c000405104108042840020100180606070009004002000000420004008000000ca200013021029000810210800080080600044e0822000100c001008000109200102810080080880002002209200c004508000040800602448000428410c2000601802010204000400d000460804040020208082611004010108442c208013489401804000080a000406480008a40a80040a401000d00088164d0000490243000800100160002609048220000088044004090009200100049000a208000001106108020000223010804c01004280600002c4000008100010002010c204812602000000a801d21423040800000180000c10400100008100004600085018c200010202100d0010006480a08400200a00120881208100010002e08010009006002000250010000400048880000204220090106082822180128204400100c280a000000060108080008000020000040000b30008002001040880000000014100084204044001044800220124008c0002022009004201c4000146448001008052800020040000b100000010001100001c0120400000120300100441080061c00001004000120030000c020400000042106002004000428088800000041000004410000001006180800004400020080000000000004000044801000082b0064002808022a20801080100001000140110
private def highMask : ℕ := 0xffffffffbffffffffffffffffffffffffffffefffffffffffffefff7fffffffffffffffffbffffffffffffeffffffffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffff7ffffffffffffffffbfffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffeffffffdfffffffffffff7ffffffbffdfffffbfffbffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffbffffff7ffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff77fffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffdffff7fffbfffffffffff77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffff7ffffffffdffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffefffffffdffffffffdfffffffffffffffbffffffffffffff7ffffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffdfbfffffeffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffdfffffffbffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffdfff7fffffffffffffffffffdfffffffffffffeffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffdfffffffffffffffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffeffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffefffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffdfffffffeffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffe7fffffffffffffffffffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffff7fffffffffbfffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffff7ffeffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffefffffffffffffffdffffffffffffffffffffffffffbfffffdfffffffffffffffffffffffffefbfffffffffffffffffefffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffffefffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfbfffffffffffffffffffffff7ffffffffffffffffdfffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffffefbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffdffffffffffffffffffffffeffffffffbfffffeffffffffffffffff7dff7ffffffffffffffdffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffefffffffffffdfffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffeffff7fffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdfffffffffffffffefffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfefffffffffffffeffffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7bfffeffffffffffffffffefffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffff7fffefffffffffbfffffffeffff7ffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffbffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdffffffffffffffffbfffffffffffffffffffbfffffffffffffdfffdffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7fffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffefdffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffefffff7ffffffffffffffffffffffffffffffffffffffffbfffdffffffffbffffffffffffffffffffffffffffdfffffff7fffffffffff6bffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbfffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffbffffffffffeffffffffffffeffbfffffffffff7ffffeffffffffffffbffffffffffffffffffffdffffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7ff7fffffffffffffffffffffbffffffffffffffffffdffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffbffffffffffffefbffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffbfffffefffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffdfffffffffffffffffffffdffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7ffffffefffffffffffffbf7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffefff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7fffffffff7ffffffffbffffffffffff7ffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfff7fffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffefffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffbfffffffffffffbffffffffffffffffffffffffff7feffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffeffffffffffffffffffffb7ffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffeff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffdffffefffffffbffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdfff7ffffffffffffefffffffffffffffffffffffffffefff7ffffffffffffffff7fffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffeffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffefffffffffffffffffffffffffffffffffffffffbffffbfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffefffffffbffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffeffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffefffffffffeffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffeffffffffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffdffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffbfffff7ffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffffffffffffffffdfffffffffffffffffffeffffffffffffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffffffffeffffff7ffffffffffffffffffffffdffffffffffffffffff7ffffff7fffffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffdffffffbffffffefffdf7ffffffbeffffffffffffffffffffeffffffffffffffffffffffefffffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffdfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffbffbffffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffdffffffffbfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffff7fffff7ff7ffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdffffffffffffdfffffffffdfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbf7fffffffffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdfeffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffbfffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77fffffefffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffefffffffffffffffffffffdffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffdfffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffdffffffffffffffffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffff7ffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffff7fffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffffffeffbfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdffbfffffffffffffffffffff7ffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffffbbffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7fffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffefbdffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffdfffffffffff7fffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffbffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffbf7ffffffffffffffffffffffffffffffffffffffffffdffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffbfbfffffffffffffffffffffff7fffffffffffffffffffffffdfffffffefffffff7fffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffbfffdffffffffffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdffffffff7ffffffffffffffffefdffffffffffffffffffffffffffffffff7ffffffffffffffffeffffffffffbffffffff7fffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffff77fffffffdffff7ffffeffffffffffffffffffffffffffffffffffffffffffbfffffeffffdffffffffdfffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffffdfff7fffffffffffffffffffffffffffbffffffffffffffffefffffffffefffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdffffffffffffffffbffffffffffffffffffffefbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdffffffe7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffcfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffffff7ffffdfffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffffffffdefffffffffff7ffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffffffffbffffffffdffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffeff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbfffffffffffffffdffffffffffbffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffffff7dffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffff7fffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffddfffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffbfff7ffffffffffffffffffffffffffffffffffffbfffffffeffff7fffff7ffffffffffffdffbffffffffffffbfffffffffffffffffffffffffffffffffffffefeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffeffffffffff7ffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffff7effffffffffffffff7efffffffffffffffffffffffffdffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7ffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffff7fffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffbffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffefffffffffffffffffffffffffffffffffffffffffffeffefffffffffdffff7ffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffdfffffffffff7fffdfffffffffdeffeffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbfffefffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffeffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7f7ffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffff7fffffffffffffffffffffffffffffefffffffff7ffffffffffffffffffdffff7fffffeffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffeffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffbffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffefffffffffffffffd7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffff7fffffffdfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffffffffffffffffff7fffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffeffffffffffffffeffffffdfffffffbfffffffffffffffffff7ffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffffdfffffbfffffffdfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffeffffffffdff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffff7fffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7ffffffffffffffffeffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffefffffefffffffffefbfffffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffcfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefff7ffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffffffffffffffffffebffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7fffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffdf7ffffffffffffffdfffffeffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffeffffffff7fffffff7fffffffffbfffffffefffffdfffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdffffdffffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffdffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffff7efffffffffffffffffffffffffffffdfffffffffefffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffefffeffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7fffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffb77fffffffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffffdff7fffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdfff7ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffdff7ffffffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffefffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffbffffffffffffffffffefffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffffffffffffffff7fffffffffffffffdfffffffffffbffffefffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffff7ffffffffffffffffffbffffffffffdffffffffffffbffffbfffffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7fffff7ffffffeffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffffeffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffbffffffffffffffffffeffffffffffffdffffffffffdffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffefffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbffdfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff77fffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff9ffbfffffffffdffffffbffbfffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffff7ffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffbfffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffff7fffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdfffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffdeffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbfffff7fffbffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdfffffffffffffffffff7efffffffffffffffbbffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfbfffffffffffffffffffffffffffff7fdfffffffffffffff7fffffffff7fffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffbbfffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdff7fffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbfffff7fffffffffffffffffffffffffffbeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffdffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffefffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffff7ffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffdff7fff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7fffdfffefffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffff7fffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffbffffffffffffffffffffffffffffffffffffffffeffffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffefffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffefffffffffffffffffffffffdffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffffffeffff7ffffffffffffffff7fffffefffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfff7fffffffeffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffff7ffffffefffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffdffffffffefffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffe7ffffffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffff7fefffffffffffffffdffffffdfff7ffffffffffffffbfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffff7fffffffffffffffffffffffffffffffffefffffffffffeffffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffff7fffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffeffffffeffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf75fffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffeffffffffffffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffb7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdfffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffefffffffffffffffffffffffffbffdfffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffefffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7fffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffffffdfffffff7fffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffeffefbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffff7ffbffffffffffffffffffeffffffffffdfffffffffffffffffffffffffbfffffffffffffdffff7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffeffffffffffffffffff9ffffffff7fffbfffff7ffffffffffffffffffffffffffffefffffffeffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbffdfff7ffff7bfffffffffbfffffffffffffffffffffffefffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffffffffffefffffbffffffffffffbfffffffefffffffffffefffffffffffffeffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffdfffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffef9ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffdfffffbffffffffffff7fefffffffdffffffffffffffffffffffffffffffefffffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffbfffffffffffffff9ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7bffffffffffffffbfffffffffffbffffffffffffffdfffffffffffffffffffffffffbfffffffffffffbfffffff7fffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7dfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbfffffffffffdfffffffffffffffffffffffff7ffffffeffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffdffffffffffffeffffffbffffffffffffffffffffffffffffffffff7fffffffffffffffffffbfffffffffffffffffefffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff77fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffff7ffffffbffffffffffffffef7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffbfffffffffffffffffffdfffffdff7fefffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdfffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffefff7ffffffffffffffdfffffffffffffffffffbffffffffffffffffffdfbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffb7ffffffffffffffffbfffffffffffffff7fffffffffffff7fffffffffffffffffffffefffffffffffffeffffffff7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffffffffbffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffff7fff7fefffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffbffffffffffdfffffffffefffffffffffffffffffffffff7fffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdffffdffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffeffffffffff7fffffbfffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffedffffffffffffffffffbfefffffffffffbffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffff7fffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdfffffffffff7ffffff7fffffffffffffffffffffffdfffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbfffffffffffffffffffffffffdfffeffffffffbffffffffffffffffbffffffffffffffffffffbfffefffffffffffffdfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffefffffffffffffffffffffffbfffffffffffffffffffffdffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffefffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefdfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffefbffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffefffffffff7fffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffffffdfffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffdfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffd97ffffffffffffffffffffffffdfffffffff7ff7ffffffffffffffffff6fbf7ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffffbfffffff7fffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfffff7fffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffffdf7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fdffffffffffffffeffffffffffffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffeeffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffff7fffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffeffffffffffffffffffffffdffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffbffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffefffffffffff7ffffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffefffffffffffdfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffbffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffbffffffffffffffffffefffffffff7fffffffffffbffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffbfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffff7ffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffff3fffffbfffffffffffffffddffffffffffffffffffffffffffff7fffffffffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffefffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffdffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffff3ffffffeffff7fffffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffddffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffffefffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdfdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7ffffffffffffffffffffbffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffbfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbfb7fdffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffdff7ffffffffffff7fbffffffffffffff7fff7ffffff7fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffefffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffbffffffffefffffbffbfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffbffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7effffffff7fffdfffffff7ffffffffbffffffffffdffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffbffffffffffffeffffff7fffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffeffffffffffff7fffffffffffffef7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffdfff7fffff7dfffffffffffffff7fdffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffeffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffff7ffffffddffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffefffffffffffdffffffffffffffffffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffff7fffffff7fffffffffffffffffffdfffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffff7ffffffffffffffffffffffffffff7fffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdbfffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffff7fffffdffff7fffffffffffffffffffffefffffffffff7fffffffffffffffffffffffffffeffff7ffffffffffffffffffdffffffffffffffffffffffdffbfffff7fffbffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffffffffffbfffdfbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffcfffffffffdffffffeffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffffffffffffdfff7ffffffffffbfffffffffbffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffff7ffffffffffffffffbffffefffffffffffffffffffffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffcffffffffffffffffffffffffffffffffffffffdffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffff7ffffffffffffffffffeffffff7ffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffdffbfffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7dfffffffffffffffffdfffffffffffffffffffffffffeffbfffffffffffff7fffffffffffffbfffffffeffffbfffdffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdfffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffbffdfffffffffffffffffffffffffbffffffffffffffffbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfffffbfffff7ffffffffffffffbfffffffffffffffffffffffefffffffefffffffbffffffffffffffffffeffff7ffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffdfffffffffffffffffffffffbfffffbfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffbfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffefffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffdffffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffff7fdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffbffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffff7fffffffffffff7ffffffeffff7fdfffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffeffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdfffffffffffefffffff7ffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7efffffffffffffffffdffffffffffffbfffffbffffffffffffffdfffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffbeffffffffffffffffffffff7fffffffffffefffffefffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffdffffffffffffffffff77fffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffdfffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbffffffffffffffffffffeffffffffffffffffffffbfefffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffeffffffffffffddfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffddffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffbfffbffffffffffffbffffffffffbfffffffeffffffffff7fffffffffffefffffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffeffffffffffffffffffffffdffffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffeffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffffeffffffdffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffff7fffeffffffffffffffffbfffffffffffffffdff7ffffffffffffffff7ffffffffffeffffffff7ffffffffffffffdfff7fffffffffffffffbffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffeffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffeffffffffbffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffefffffdffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffbfffffffffffffffffffeffffffffff7ffff7fffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffdffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff77ffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffff7fffffffffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffbfffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7bffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7fffffffffffbffefffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffefbffffffbfffffffffffffffffeffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffddfffffffffffffffffff7fffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffeefffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffdfffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffff7ffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffbf7fffdfffffffffffffffffdfffffffffffffffffffff7ffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffff7fffffffffffeffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7fffffffffffffbffffffffffffffffffffffffffffbfffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffdffffffffbfffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffefdf7fffffffffffffffffffffffffffffffffffffffff7dfffeffffffdfffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffbfeffffffffffffffbfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffdfffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffeffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefdfffffffffbfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffeffffdffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffffffefffffffbfffffffdfff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdfefffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdfffffffffffffffffffffffdfffeffffffffff7fff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffff7ffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffeffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffdffbfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffefffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffffffffffffffbfeffffffffffffffffffbffffffdffffffffffdfffffff7ffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffdfefffffffffffdffffffffffffffffffffffffdfbffffffffffffffffbfffffffffffffffffffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbfffffffffffdffffffffffffffffffbffffffffffffffffdffffffdffffffffffffffffffffdfbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffff7ffffffffffffffbffffffffffffbff7ffefffffffffffffffffffffffffffffffffffffffefffffbffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffafffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffbffffffffdfffffedfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffefffdffffffffffffffff7ffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdffffefffffffffefffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffbffffffffeffffffffeffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdfffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffefffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffffffeefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffbfffffffffffffeffffffffffffffffffffffffffffffbffffffffffffdfffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffdffffeffffffffff7fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdffeffbfffffffffffffffffffffffffffff7ffffffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7ffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffedfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffdfffffffffffffffffffeffffffff7ffffffffeffffffffffffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffdffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffdffffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffffefffffffffefffffdfffffffffffffffffffffffffffffffff7ffffffffffff7ffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7ffffffffffffffffffffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffffff7ffffffffdffffffffffffffdffffffffffffff7fffffffffffffffffbffffffffffffdfffffdffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfeffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbffffffffffdfffffffffbfffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffdfffefffffffffffffffffffffffffffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdffeffffffffffffffffffffffffffffffffefffffffffffff7fffffffbfffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffdfffffffffffffff6ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffbffffffbffffffffbfffbffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffddffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffbfffdffffffffebffffffffffffffffffffffffffffffffffffffedffffffffffffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffff7fffffffffffffffffffbfefff7ffffffffeffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebffffffffefffffffffffffdfffffffffffffffffffeffffffffffffffbfffffffffffff7fdfffffffffffffffffffffffffffffffff7fffffffffffbffffffffffffffdfbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffff7ffffffffffffffff7fffffffeffbff7ffffffffffffffffffffffdffffffffffffffffffbffffffffffffbfefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffdffffffffffbfffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffeffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7bfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffbffffffffffffffffffffdffffffffffffffffdfffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffd7ffffffffffffffffffefffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffbffffdfffdffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbeffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffefffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffffffffffbfffffffffffffffbfff7ffffffffeffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffeeffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffeffffffffffffffdfffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffff7effffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefffffff7ffffffffffffffffffffffffefffefffffffffffffffdfffffffffffffffffffffffffffffbfffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffdffeefffffffff77fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdfffffffffffffffffffffffffdffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffefffffffffffffeffffffffffffffffffbffffffffffbfffff7fffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffefffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffbffffffefffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffefffeffffffffdffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfffffbffefffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7ffffffffffffffff7fffffffffffffdfffeffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffebfffffffffffffffffbffffffefffffffffffffffff7ffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffddffffff7fffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fdeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff9fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffff7ffffffffffffffffffe7fffffffffffffffffffffffffffffffdffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbbffffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffff77fffffdfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ff7fffffffffffffffffffffffffeffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffff7effffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffdffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffefbffffffdfffffffffffffffffffffffdffffffffffff7ffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7ffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdffefbff7ffffffffffffffffffff7fffffffffffffffffffffffffffff77ffffefffffffffffffffff7fffffffffffffffffffffdeffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffff7fffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffbfffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffbfffffffffefffffffffffffffffffffffffbfffffffffbfffffffffffffffffffeffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffdfdfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffbfeffffffffbffffffffffffffdffffffffffffff7ffff6ffffffffdff7ffff7fffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7fffffffefffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffffffffffffffff7fdffffefffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffff7ffffbffdffffffffbffffffffffffffffffffffffffffffffffffff7fffffffeffff7ffffffffffffffffffffedfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffedffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffbbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffefffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffefffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbfffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdfffdfffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffffffffffff

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1286078464+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1286078464+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 3588 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1286078464+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1286078464+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1286078464 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
