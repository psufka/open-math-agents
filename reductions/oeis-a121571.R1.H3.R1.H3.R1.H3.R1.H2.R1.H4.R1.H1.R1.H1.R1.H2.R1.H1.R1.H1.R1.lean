import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x8000823143080000000420000071043030880000201000c20201100583040148080008014001008a20008004008040a0006800080008082401000080060000004184608000040282004106411000008080418026011090004c01080206080308000500002420002080200418200010008803200300000ca04c021184000002202141000180240111580841004070085042000801168000a000044640000441250849002004000382228100040010c09180042100500038050424101610908200002008004452000000004040100010000000810220029802320000008100080e600035894405040c0824008800008802c0000006005401002802108010118280410100011000440804000140c800000110a40c020401000c0400002006083105cb0020000220001200210040451046000003008800800000041c5060088000002428e0022081018408004801000001000004884080020a0000004040a003010000400800800040a80000200018090240800000040082000000100c00180421068150082080014140228621244220c100272000020a802401c40300002000100210004833000018408122008340c009c86410141802101481000000008434000002481142800030010204520164001000c2222000008010064000000200100200012000004880608400000264028009040826120084040244810040120800242800400050000800001000804000401212802020025080000b005002800aa021001850801000000202008084040c310821410001012141000014402288b02600690210010018200092004000044800a6c0900cc006430003000000402004080102004000100544060200048240000400214090000003301404440202040000689042183010040000410320420c00608b50050b0002242000002080002100000490004058008000000108000015804a1000110400120e10000ea01004400110004004600040c80080400400280401004030001cc0280052000128008400010400144040003002080a00500260438040413228108000124411180008a2400022200802001800800200400604031000000062010a80000000440014190404102200940148622000200028002010000c0000084003012100082000001808860448080081204020200080108080050a010c0b40000040040002401020000040c410000800180002e401002006040100003006105200220004000400022188081800c00c1801801400340106004020040000600000401182008410600031400a240000000001200910000300020d0024018c001980048030188002801420082840c00014002090010000c0068000c000081c01100014000e0a00400241802040d000c23062000208000200412380040040402108a80004000000000c810000101301002c25010100800000c04800f8004840100010c0410110e00040000c421000810308000124000400020000000041820000080040200e4005c04004000000400000008460001032208040000a280000888a301101400000002014000000403200a10001800462008080406001004208000c010000100a20001c8c0a010c00004000240800200a00204840001030800100202220103060801642104180180204084000831401012000004100200000000802430323008020c100000100020010009000844004001409300902664000920008050104109604800008c1018080020002204001c2101040080050020a24810004002a00800008110000080010102800000040210c1020400200048818038040000484183009180000400092821040040040018019c224020000004802302881808c182000800020020404100c0244144248410000800120020140188020c040080000a44112000c6041600600100000004009002000000408004c840205000440000200082081010004662010211000000000000180280185020002010044500001204c0204242008000020008c804000008190001844020108908a4c0080d022a8030000101048110050c0009108000880040010801000020420440008022020309a000120618040a000640120220200d8141204410800020442400141000000210800404020006000141880280420008000080100194220028200011044848e00114002102408008040a8c47080020410de14223201020088042100200000085010480c4c8000420203004010404904418080800020190250000000208440810250802028044c0031101408082e022008000008020000410c500145040000400c610060d900c6800080100000222024360000a4248000023110001002050008800a000012414800a20112180140004180050824c0482050010088020209c020100000400000088080200011000010c408430a4016000290c884810080001810000008000013101406290346040002400320018040004120021800002800001000010040c110408201d50130001000900006010a081680400044a31022042100204002020000a000800400021142100a00214080304409018e800200d0024000000000020c100000060056004400000004602418000408010222080891000004088809204800040a02c002101002a1000040031002a4820000242014141000418010008000021900000042488322000000018203008000086058801108a00009122000a0d00400140010040200082400148010004019011c8004200462008a288022002141044009000208800810003108000400080820044010000015049080041710098004488a000000038024002002428268008008001088402245102214800000200088020800008041181100200800002019060421680048049003400106403024200800100860001080044006004210120010400030002c000000c208c14402881101408244000200400a000a11088302060102001100c04c000010041022000000c002000a08100800100008300c420c0020004080000080081a00804040200020d00c0884044000004400080000008c400083020010400880004010305102010021020300442944580200000229131400802005021680082280904480094440201085001000040011800000200700002000200102001002048020480100018040210024443064801a107106400020008006c810001018008200003940010022008a0002006069000029200818044130100084040832200028000802040000600a14800001011c4852100a0083044080410009800040100300002044011460084008a2400900044222082180000002400b0894400200090400100000002001840c200000400000080407115000808608100024000062800001842024416400080910c5000008008001a000801240183000002a10002000040064080004900402b0c001060a010202130201802008020300202000000100100400040400400200100c00080101004080000400011008400a200010005400810000080200290000201408022003080000022602800180004000100100000400828003009002400100200002000020085033000124084004004200000004c8100100400401002002020001c0008000000004c0a7a102006008220102008002420400a431000900301104200000000200010808080001083100010000a0080400228018148404c200000080001420800808100240000018080191101003000004400028028b01482040001054200004e81011005404482006280000024030430001020800000080020001000a000a848020001020c030040000420404001804480400100020090008102048181008008610100400000282120208000101002110104003000980380010900108008080013002508808200400101c0084000080628000002800000100040a000000008c002409200080800001006080044800102882044000802181124402300000000404040800003122200182009004d00020001040c20005200000008101030a80c200400001000200448080000000000240202000124820022080001020050108661084108220400805810000280042c0400031000480a80000004c0040008000080b008904010401040084002200000000000220c004408203003040040014800318009040c2000282208441000009000402401081000100400000120040440301000a0048100004100080a0105816800102040100000000900100080002006402405380008480110188c08008004085208001a000018c04080000b2001000840011001204482aa0004a00c20600a0000008820411000080a204002000018000000010000a31020848001104000000418081400484000002088010010006008040012001100040211152044041000100000248002411422000020200020900040022000400808002004108002a0060102400064001b0000820108000008140219400001000c00480040000890058001000408001006000000044000040100000180200008010248006421800000000081030000008062011000044000000301208420000030001100408004018c00000400980004404000400041088804000000922c02000000200c00422120980012105016010801801000001000400000060020090200002008087a0200041200040820070008000806c548000000174001008084280000001080009022000004018104041024860842a0014101000000204840360010220000019082441010090090006000030a0404040020014000000c0000490080412c108000004a228030000000660121000204a044020001040a040008000004008740000048002020020008088048004101c000002200040000000400210801204003010102040000600050000002009200080000018260008048801140080108412002200001020800c0000820440200808000080a00000008002040000002190000890020820420440040280190226030500800046201401900400818060a1000000202501009010000410080000000000048020000210001020480080b30002800840102088020000020200000422410300028000080903050008035812001108181024020422804000825200000104802204010040484020880040000810208481000082002c0c2c4040220001040022000210004000000210c2180001140410800004c0a042004010004000408201020012181000c0311000108000040048a28000320940000892a400200241100104200200010084000000040088080420100110200088001200010004000039000004000108000000400000800000424084014000004400010010004c11a00022c80402300802800002480000002a0005202002c54000004000a00a4024000208e00800012a00082008104000090400008030823080800002048c000009006000400000221010040004040310628000682801004800604000000004040c66008012080900808000010002400000010010150000008145c0210001100014010020213808008000804000008040000000000414009400008c039000801000422041020100504010120020008041020000650000b0004102009000000024800800800128000a0801440001000209000180a0040000012000200202000201a4404048c02000488024401400840080210700018000000040000022806000801040000200080408a000006301000008400000014009000000a008000300100400100080815010100400062089000000a0400224402000030006001840002000300a0041020000220002424080000010400000a04000442024029200401000100100095004041015810005060008000002824020001804840141280080058000030980041044800200008000400000000200806004480800002820002008910210024c080c00000030012000000001100201006000000000820805a80010200000511483008800403141800000400200090120454000000008080030200010000241100100420440004009a420800a508038001040021000040044110010a208000000021000060041020080410010024a12004000000a00114008000000000008000002080818404100400882640002000100808924818841400004103408800840002000881640020000000708c200000004401004000441104000090811908c20000402000000200e04180810040202040310080004c120120820c0021004182400040004080051020010a840008028422020800000020200104000504000100600000c000210008800012400000c84210500000c00004001110400048005008001c08002c058000084e802d02800000490124602620000220001000044000010b0c8020000c10200000a010000402800001200202008000883000082088090008000000020021200001244500104288500801049c00000501080100000024240800c810020a20000040000900008010000112000a820020000000202c82200240041909004000080105006800100881885020000222400040832040e00a882034000820000401800200002001000024008200312103100001400800220100044000442424400800000091840002100902a020a000001000000222008080980004100280a080100500000011000400000002000000400200500000008000081004508702008104011000d084018020001a00801c4020208004008d417004000233c2200191000004208880841041800000080800550100022241000009183080820001002c1012848200429008400080000840000c000000000802000800414480000110010000100400800000002000300000002420000009000460200380002c000918a00200a902001020000020140104180080400240085602802241210010040401008008048000001181028802649004080880081110004502000008055004513000408200d202001020010008400014800009020200080000124441800088000009120310008000004100008021040400241410400090080000000102000080001e002a148016044800400a840010200054000080006050500c80051100d80090309418009000000804040210001018000008012064002060000420000a0008004094a20291008a0002000160020020010400101080220401120c08802200040011444096500904054d1014102088804c0081100086881000801000000022000504004002409080c10040001080080009100014258000004041900000071010001410000008001205000400820900920230a0c01204000e020000c90800c900100020000003b010044080001ccc080040040028200080000004010048000001000040080010010000020440030080006100102080020810400010200880080002400008043000020000820000001821844004403000805005011000004a1680301010408002000a080020002001200080008264041002018082008002104000420000800020410000100004810000d8100880000302048010044800098000000000700300004400ba000804404000080a001040110180000c0018001013000300401008018a20008320040242009024110008003001104020a102801040100000000000020000a220030000082004088250024041820001800000004000010048420c1038140100000200810070002028090004106000001c80802008000000000242120008000802005080204804001401040040280184500808840202c081800005004000000102008a601000020808021090400022441000000002081000231420880208a000080080000a00408020000002000004002048479008024849102800804013084c008208016741000448001c10110440208020008149060926001008048124200804980441020100028028000400000020c200040080048c4008419580026010000040400042300808a80000040480008406020421400a060c09087c80800203200990010280200000c108000000100024000210022010020912001008408000620c210000000000092000060042082808408000020009442001020000018208011441000404020411020100004001204080408111001090020000800023a80260700000010a002081210021040000041c1a00e200100304000805400208018200072000000ac08020009000500200008000180840020010008006080008200004c00040900810025208004100208220291000008020410002500820a200004420040020088008658030093020001400410104100000a00108001004820001802100000440010040040001842010250830008800000010047080c80600840008240404000003048900600281810100001000504440004010000409220802408024480002000910049800000012408200400c080800c04800440c200c010102810001a510406020010062080000104890800040080018104030020c9a008400000002860002100990028001020002c41000004011510004840200100040000020002009100401023800901240044484000a00820003c0800092000070010060101010004004000000c1889410000000000205002b00202d052080080480000140000000040a0a088000480000a01040a8000502810450842400481000200080080100121880084022404000014000010804c0024008010000044841000300448800301110180082104002001002002140040180020008080404510082800404100040100000400420000c01450040030810006000b000000a0800240080011000200200028860045000a80008004421331080100018004008200800008a100420040400a00000102408100208a00010118000080002c00411e008900010500100204340090008009834000012048004247004020200a004008000000080011004281804202100008200401844800c40080200100040022074000840000402800c088204c800000000202021401100801180080050010220012400040002b0040800089200000200a0050000100108042224906000800000008001004000208001424883008000080000212010062000040200190008080024010030b0000020080119408222000010000900c0808000c9005e00000000000000000010008008000004801c0000834800400000010001044010001600408120080230005100000655001008007801100080080a4013020018004108600050040010060810069140004010008205010240a008000000000000800000200844000000880000040006000d01c04000480208100000200009010000004012000400240100220108641022002040980800000420088504400400000000004000190820000001005f025000002200504608000002000118280100028c00004411003880d000005800100140a0021004010100010000a0080000000280206002001021000808084900080002100820800800000202058008a00600471000480104000004900014000009d00200400140040028010012008004080102334100010001040020011024000a1a4000600104409001004c0000198000010804009001002002000421022c20100120004080000030c40064002201088080000200412088640020601204000004020008002020b00200100002202200004c044400700000808021000814100000b200094008400100090042440002200249204015640980080200000188444031400020088040000410f004204400400200020102000800400004410020000041410040188001211220810008104210001000200011010000544023000000002400204800000820000800001002413200030880000282401840004c2d0008c10001021001080082190010010200000924022026000208104008c0002124001000600000080300941400888a20000024002080088407023400e00800840000420041460001008044000000c00980001286282160498110013108480200010005c11008410230001230a0a0001000022200101414201ac1001802880100420410008410004004080080806010e1030000c0000420104a440032800200100c8600000302004802181314010c0084080110040200010800a800c004001000240a000901000b02811008600020242040800060000400002081c20e014000400100002000880080048100028200800400012040022501108200008c010400800000102480114080816001002002010c036210800224620000800440080200000060004104004e01e20040010000000042212100400a2000004b90440001020819144000004002009010420ba9808890080020009000450000458001209001010200500a700200210a04040030000180030028010809c0004000020088020080010080400402000040a0000001001005200419004800042000000082000842000042040003001020040030c11224900420082000003004000400201201000008308408000890020000000000200001044000020c000981070401000014000022800081020000201200000404c400102b80000a400800a0000062008112805002c00000000000cc0004008889000030014000a0404008210c442a011704500c01200000000048042800012008800101100100040002200000202080418084008080401010000200008020080101096200880000882420800010088000000008000000800800208000200400440680080308800602000000c10009500602200140200216110004484440057000022200c02f201000102400b01480c9a000102890000460200c0000480701200480090064010000008000082000a2214400000100040c1208002180050261002009000020c44400108440244821018000008842000004000000411001140202600000000124000209610800400308a00004380010a0088006b001006800428c00210000008000100320001070024040040b020004081880284082140c000008012120c008805f0200004000000111c000024052000c1286800220419000c0b040400242c000001132011040802887102240005042000008084000102000040002500000314d00001000000080000010129008a2014200810445004a122a148000001a0004920000000620900844040040100005205405620001020000048000004010221008080800120000080002a1100200048606040009820002841010188000400000008004009003108004003600104000800441020440c800420000000004400234c110040000200a050070820003002008410008000038080001440012010000000050040041000020009000010086000100004005010008822810000880060006200000040100010000c01000c050020001846000200004608040000020088020000100083022000144810060882000034441200000003080080c0000010000000101081100080000081020081040020240080080300000904020a06401300c400e4030008400028098088010204821201c020c0050e0a108408100000000880800001000000c008810438000000040202801080028c800100084400024008204442040000220410800104821004040020080084000a0a00180280402488100401800403448020180220108100000060000042004080a28000700060009000066284500020801080c0300006198830068026808004818200e1140000b04800208100001c0b100020c8400001000000a000002801008020000400080000000800001040433400010104c00449c00400842009204088008c0000500994400000030114000001000480100000220400904070200340200004020020000000008000040280a0022022000304004400000100001440004c0000800d30208904000010040200040000218200002008012801a00486020315142000000000000c4822108022010002120023101104800000102008802002010c030204080010800600202080812008802001008c000401001041080010002020b60000305000880000882e0024108410804000001842d222810980000080000200a10230000040092000000000012404022600040000e00248040808000008032200240512020401842b000041a08430080800310380088044008001811000801002900104200080810040011240004c00022201320001130000520080000004314011864032004881108122728024c081600400a0008000c00001b098c008000206400841040800000b001000104608000380000489800004403103020040105504200904080240500414091002c000088440000030001010100000008020020040c800a00003001040210400000000808240080a4004000408064830000800000204200880e0110200014042000201000000000200010800400c120ab0003140400000010448685d00010c110a8011020100000080030001040800000200040000040200800800800001500a0d100000200002a002c0020048c0802820018804800000b80041001020023010c020002000010204003206ca00000a02002110200182008024000000c00020040206004000000000c1000102c00800008000021800000000020000008000111000000004082400000400810088004001000002004800022900208884080400004110840f0c0048050c0316411220240000408000000060002001209008824010000804502208040118008001410003020194202000000080b001104000c0008060410a000014000800008c02841001a80d0000004051408000a02004088000200010890058200900073001001021000000100420080020090004800000c0090000004180002800204094448802d480200001906000300832440b00440100608004080018001828081201090421490180102000010000a020040000410c04840080080208000a012004000100000682000010000001812008c01010a034080002002842283080200048110880040000030008001c80220010100000000000014140000000404084c0207200b228480820a00140060002412a4a20d4008005090028810201c002001004004080400140200314010080020001001008c0081980540010cc400402800040000280920448100030c0446012200510004000000025c82c0605040a001400000010000300008020400020800006100200202080e4003002000800800210a800401a0000092080000200050c40800400a200000004c00000804000081000300048200100030000a00000140101001080300790000004000001800002041000110020000100100008004100001090804401084010200d082000180400029080810040004002811800506008000802002009010110400004080802004101201020005040801108038c4e0424300080088805005002002200c410001000404000800620001200080902042005c40008008040812208430400240160124208024208000006a00811204886180320040088044000628000000100101008000106090640402040020880002008404010210c108086b02008140400101810086081044002044408060482428020000013028188008100201014840000000908002002042112080206002000400004c0042000822281018800000040a02004008428a0000001001008200400821c0080280012001000010800880000002200020058810080023001054000210008102151840008004000002220003000800400e01184800044000020810024080008000044002700200401903040008000004010200801803801000020080040028000058101408440080100c00101c001a00900440802080100301108202014011000080842001010003d06040100810084012002008208200002010080140000500111224c200910820010080086008008000100040004c000c009108044000030000004800000010102400140010000b00100012020a00b0000303180000a0000281000008800010a0100c026000000a602c041a02804060400200601204a012208400001522000062018080410190409040882100001004a0020060009880222000a0000240008108891041a0000410000090840000084c0100014121000000000046840001800510000508c0005020210400802000200840044009100108080011006009000e09800200020800241192000000200016148000480080804106108004c80800c001040050040011060303000804008802d00a461021a00003080104080000002010022080503108006400010404bc010d002080c400690300c94004000002311040c1020200164a190228a20098008026002d0444400052071080111014014000a02d02000041c004c200010112c04001091002c3001040004008042c83830811000c00024082038000200800408406000000c11020404620000041404002003008800010210b82000a000002805400108222010a10041400028880124144309988000490220030922080204020039801000002000004201200030000e880400031080040104082804000460400410820006480000604008040101601041000002008004e000e000200040201681400840020041ac00100081004000104042002808040001c262040881e9780080072020000104022008004820000000d04006300201000040d280828440090024803009100140300080608c802220841800882020f00400080300100041a208c880210028044046000090200008c10200400840482000100088070038000028802061008200000408094428400000032010004400001012408c020240500000004008140000400000001002404080600400004119242a0180084444800803002080040900800000424008088020a432826103804000100010100403024002080040000004004002104000001040162048101008000048001000004002800000140c90000083020082044014008d00042400041000100102100100855044820000020000a03150000e000023c0910080030180110400003a00200110c4002034108084080000300208c124000100a0018002000009000800808000208000040340204c8000002400000400020089010010002002100a8c10041112680020040401020828002041080100084440a210808302044020908000050044280809811440054c8000400000038820045402000280000929010132809270190008108c0480051040504000006031000080a9120008000040060403040101000101800110048020200080402118208a09800101009100800000008010800040260024009001400a008b000027104811610030ac80000003440000a000a01007600020100c4200004400a1020100000082200020128000a4080220000108010004801188002004000004000c082100008020880024401040080164901a20904000c0268058040a02028000c8010448000400090000160818006c00020049a020c004002018008800102200811000204202102000080019004008044082000921080126610110008425c33014410904042201101200000a00400008400020004000a306c320071098200a034044848009839c021081000042000080014001200104214621024010358200040810000c0048082000418208020000000029400010000040a20e0108004002600a0082000c6400c0000088100450129600008000000090b8045110059044400000001800808a00802004440004010410000400a0034902a010a0008021050014401e02208000000101004000002800602044200040200c200000092040c004003946081110009600405841480024200000100024002c8182000120010200a09800000a0040100024a00280106000300027000c80102802098138038806058a8846080204021400a3021500400800200830894080080020958000600a400010000000401010800000000224010888040000010010e82000d850088422010201000804443020288024004088081000090003280280718408411490002202004206000002204a1189042205892019300451020000026420110250300010000000044050020c10288884840500010152818000410420420400102008120dc40404200000100200000200044020001010000010200400020000000060164404024029001cc1000100200a002004200001a000004c030003008200401a180406d400012400200000401008340080730120401002006002215404c4a000a00740803000018208820608108000012820010002000c422200410c941a04c0000490862018000009000100802800e008200a031401009a000102014125200202100250080c0100008008a022802848001006402804100080400a100200c004400220008000e211600930812180060182400000400218001001012010800240000300190008000104000040400400304801800000300010100040016004080204080008000ac204020a8203580021485a82c720c0000800402840000500804448000a0821002030000000280052460020850d80844101000000408200811100015000a1200061426011000d101488400008100d8002101000002804c200000804400400020380000040800030e2002280042400008000020400480010000182008044420000040801a5420010c000206126001400010c2000048001150100052004aa04002018100021a50000800816000040000290000212100820800400d04100f00220311000000046812602808000c004088008400206801200100b0d90800020506412e01a00194020088122401222048010800804010100c82000100208002058030884000000002010a40040a0002144240000c004600c40000c020480000008401400001000404004020000008040900002108204004200000222040244c880088180000030008024060484006006042300c308400000a200040814000210848a2000100018004000050200800000220000000090020010001014004000200c400c2002404100048280408011001082c0100080000021000081060026021140520010800100468024800000490000422000080084008400d08000484020030080004114200e000000202684200004800080020809090000400500001800008001600980000a222c0220010002100904000600011d284a802420004001112002809400204640202120020014044602000808101004012000600284000140040201069009022002005690200200008092001c0a000022080802000220000c100c8000080040004100018004980001001000590040105000958050001800004c0882200881008804400840001801220a00080628010c80108442206053200000100482700860008000364140200000800c18c490420c120042000610002005084580a080000004100a48101060c8204108c0a0004010000480200000202400004012269201940040c000001800460021000014000a06c010302000200000011880048308218004863122040000800006200504000000000010090085400000116840902001000090300040104090080080000800288000400a0101002144012200000400800044000040400000000040044002040004000410210c0110000b000120002020400012080000110020c000001902600404609200a00069080000007008308400060c082240085012000c4040040410000001004020240800000160260520008044000200886860809228a100081892801b00400380010180000202103200004020022000820010000002b0004000401105000042008100010880000100403140224440908008040040102a0090000002040000a4441024c134464821031c000008a0150a000020104880630040500080000020000028086000004400406210080040008033179300040002840962c008012011200818000003b4004400010228800000002008d800000402040104c128604010011000000000080010008020001000664018003124008c400200ac04002b02200900080520016102081250460a00400001403800800a24284000100200800a041100080060001008104242000245830400010080800180044200040c81000000000009004520008c184c00c00030204130000002021000200a0404008c8104c81600408044001008e04890081272401000800c000010701802004082041903008128010304860002901200800001140400c04020900140120040002028000000022628420490540001104000000800011000484101200100010600001010100046800080a014044000000200c41000000000001448100000010000100402404080000c818208004000101800802444180411400208000008042812201002004088440200800241008420001004500001421900000000200010080400c124009000400001800054c01000400014c002801008c400808000000400c8012000801016002400000000104a11069130100091004400200000010010840020c020000044000031305122544005800804801114102040a0002061042000008080310a802510a00880000040020000200030060000065019010800001180003002200004021086828000018c0001003081808000004100040400000800141000140a01050100688442021000840811410000c021002801001201000080800110080000012087108a20086500000d6220180c95400c002802020000822042600400100c4440101080800100400020a212008000800008000941810200200b082180408002420008001000010001020008400070004400408038182000400200020980102002304210c0902b000002018c0500130001804001104092006810001090020c82004322400c001109590801002000000c0240001020209000080024001200000000a01a8000000100010001040002000000200300040080100000023002500008004601a01010040028800002288040000031003800008000000014202220804220000020011800000204085100420201110404080010082000080001100008040000040049800400000018000008200c004100c000020028110021402001007000000a01020038400400000083084800c0810014040208000060052e44230021104280200000024cc8004512004000c04a002008800c00200002a0000002c00402001802100040001108410000510006040280102093900580e4018124022301018408c200084018000020c812800880004001400004000000020100080044480124049000e012011801000403200902204004000404049443010100100000003000004400220200000084000000010a4050005000588000020422910100000410000000480000300000080050020030000c040400824068020680100110140400300010010000100a80100000200221c005000008200802800048300100808022400082000820002100000040280100000040000000104008000800000281a8402011009080806082000014c104604000440800200080058404120016898204097438001140001048500008000c6000a410080048808001228c000600021000a4044100818005800800405000c08040800c20840000102009080000200600f100008400009180082000129001006081b00110050c42000000800000000000c140400242820180000410031400920a1004000120008212009420808448110608500280069020004420204030080082420804031000400000014010010001064002a04800811000010000003001002800804044090018a024008004400224880200100244212010030041000000080400818601200000020040044000260110000905008001000000824000001200980804c8100000020210000800400180000232400800001802a000028002480000881000301000080000420024004000000000810000400020000000000008000a808a4c00142009004020a420010008000400aa001108022001002fe20088602003080000a0d001000410440a02001000c05410409819000061040001040424102089004000001f4100080c00001002104104101000800400003120800806020004000000050240020150012290100000062400e209810020008400012008000800381410100000000004000400220020c001820234860003008000000901c0c1400080a000d02010b008700800221c20802602000a0110000811004280004101841040400040000003004800004c020811000082000040200008010220808098000000800080400082048004804001010041001c04000088026100040001000000000100110080002000085002080a021812108088421400a8200200500110000a80c000010240003801001cc0800650092008010110022400000410300280920003340008080210a020200008044020020000800804201500000140040020150041820122010021000020208440516e4810800c800000021001106a0208000b110400a43010000802016000880002001802200300000100200828881102002000009c44000000080c4080040010214100000000000460004008020a18022220002044080411080020200144090408800800200000020c194220a008000005405010001105802208800454106059006040010b04108000820c100211000810000000080000001048000008084018209101004400400000240001000000089020602000000010001008088404a00841810004a22020780100b04501a004802010800020c0104004440410000880010101100000740110088080861420080a0881008000000006000030208001020081006800a124004041e84520400802050a44040064002b048000200001640804040020004300488220080000c80020010088518220912200000460000000000108082400004c00030040082180048100108084010400021408100208401200c200400800000410400120000000000422010000420207480044800001212040002000002008004000010800080810044100040084224002080000000400000000220300841000010200202183100000002010820860080080080001810810204808000800400380602000200182008050002002008220890001c00084082011110a0000041010200c0972012002100012220400408001440020400084204608208cc46000202401806c20000800010410010400060080000002004000400000009028810080210100400200010004800240050201400e00420020902089000004004488102220100200010400000100008222044409000002010100040000b00083401040000300000000480010050840201a001040108008411000120001804002000004400501482100000440100080408000000008800000080c00000400440220000060030010000a081024088100048a08000060204083000000090040160024002080084307201000a100403004000480020410082008140087010500c0010020080000020a1009004400820000000011420030700020001801a009004802a024190011000000000300c4025043008101000112c01300000048001101344002800205000004012c21920184220c1000200404000a04000201210240090802008400401001420000900000804000300000108820000001004800200404049a009002600100008024008030209204011001040c0280200000004264830040040001100000920000000830401002080230050201000a00080904010440010038000220004280008000c81a0402000000004000e2400540180100408028000001005402000000004c840c00040014889008000100004100828289004080c2a2204004026009005a0408020860301000850c1080160000000012042000000001000080180000300000210000101000c8010601010008a4104402000a1400000008034009040200000200140080001810800003900000060802001040200c00440140100008210020458402c024001021c4102040540000000404000181020a01508008008fa04080000400300001000192201224240010c008060401001001008c004801006000010011584000000208a00080230000012c04042080000180080010080180442020041002440000202300000008000060382400401428000248082001c004001080033800110f000100080001000202000890104000004002001c0010110060404420400000009182013100900040001200020000106020000000020201102380880088028104840410070000003400000808400c102824208000d11100000808208046004001000440848080a00011000120000068022008092000020410220000800100026090000400202c10c4180100010100010040802004800408c024050248012402400100800000020020e9002400000800000000324008048038012002009020022008c0000008104000000002c80084000400404082438010001002007001400004000208c01220004040d10204010000800414c820c08800c0040a0404008004830200100a200124c000000002003340180000000920000038000231018040420080004000440004100280000004000002014010a000010204b9044080110408222025001200064002601000000000000140081804808010400003411220082002a00604400404c00440000080b00021200280000040000000100000006004208c418202000a01800c011000007042700200000840300000000020804208200001400003040280080422012000208100000000100000010002880101010e6013004010000a6000000004806210009026820001000000100080000401000080010002a040006002000c2000100808820000110824008c040022011040040001008204421200a00000088007106000000400c114081008808402c10904082328000200800084003008100086000000020840280601084000122062089480020021800002002420110001408024000043000202a0020413008000004092208021020000009a00088320008800020008002150004801118000060040100080088014800009004018042131044500000800480614040848409000000c208002000000026820000000000080814001211490101a0040000008004002820000010108000800000d004480000001002801800300024008204003008008004000390800400000a6002308200441a91002d001e0022a1002881a1000014000020110046000680082004180441020400224205002020011c4022240002010400000122080000000080000004510488100011004008000010300010000140100400b0011000003000002080880084000390c800c0002000005909100000000e62824102040804244220020010001c000400230004100000100048401e002c11880c0004041d00004004c00168400000a0102078000406401000300080400300000004005020080004802200008002400800082000098040018008020086000083380000000120000000020080810000200c100a08484000c803008409802221201000000408000031020c0040000000c006201d000604064432000205000080300810400045010088000120000000088000080020001040010000081006040481c110000a000113001001012801000200000000000800068000901000100200400840b010400431000002000408030000800000090000088450000002400c0100000091800801c018109c000018014c01084000000301280c0040010011001000240048000180210000100400604010208004640011000c0000000260802840b02600410000402a208810c200440010000800000200208158088120010080c8002040105040004009002c0c0020004002008005000042400c0020000108019484080000040800600240002000150000004288040410a0803002008002808102444044004240b00884100040010469800004000004020010010080c07088021082010108000000082c0048c000888c8048032000a00010040000000860424180400802208130010006c80000100500002000010048000820001000000008900401100c80200082180048110020080d4000000060944140004202003200c8202080900440264084822001400c00449800201021010000004044010200801000582100880608c000800a010100002231400f2024000280804840400108872a082001204100c0000002010100c248010000000006000248100102044003100010028010001022a040020c00248002404004618f88002140900000804120c0100050e00004008040466c100080030004012009008006016d11084520928100800880002910200000240e000408001101804002000100200002060001009002401900402000411020900020a0040881000401000100401882210120401080c010080022004020000008244c210020200080000501004c000083080082502400030001408882000804004800200000000000540000000000040112000040400004208200000010014010088060887240000020000080000500040000004004a4081220000a16414540840c002010150060002824120848000200100248008a00a2018400000802801030000e0060110400144000000601a00c9004002c104402000010058040000000002188000000340020028022220002005100000a400004481e0100826450040000000400402000480000480010100802c1a13400004000010450022051022200020008800020000081040000201a1008013002100a4410010802004118000100208001982180600200000004000000000040910a01082004b002005800182200041041401242048006400401200e41400205000000014000200080000000008000a0082020021044002200000000000000000c0000240000000000610004820020872104010004008004102004802400008040180089010100028010100801001c02040a0028020022940000810700030001800a00080406834400001001000c0082200020088000040000858222100200000304820050000100800004416000800002100011ac00880141020008884000142000400850006808209800200110200000080100318200450000009000060500000800000000110500400044a0401c00051b0100010008802200900000000541620018000502084c000000800402006100026000002148104401040001208008210009805100000000000e4481a20080800002002001000c0004100310418060c00244102000000032008024000820041000802001b0810416420204088200000e02800004800000120200280249010040000000201040002c0022080020029000c1008048100000004021400e41c00183008f820441184c0420c00002002014108062008030580210081002a00a0082020a0080430050400080494643400100400000800488c000002820182000004005000604aa4c1902000000088020008036200200101000222160100060000000908280002000000402c040c221240012001002894811000030000020114004000200401a00122000008000800cc11401804086bc82800100d0920002214002002202240040840200100000059040000400440000300020401020000100000414001201101a008111080204000801005602c3044200024030000e4300280000088230400a0300000010020203000020002000004a00411808020000400124004000084068c11048a206008082000800c11400100012411020100004000b4030a2045000a008004c900000000028102050800840080004000900480480040050401000008000020200013401100000000200d8000020800402000100100200020800041008010084000006020000180940800000100008030080000004004000300200010000041000009008200c8c00000000141180000020000042040840801008040000000000c0040400200200040000081100080440000c0001100000a403002208500200a000a0008800006008200020c09011000080000110000044030008000a0000240200400080804000400000600400208080200c04004000048000000021008420032040180440e400b813107000000400e00310444810004000a00000001060130000002480400000000402014040c220000042000020000c8011020010000010600030824020001c0020080080a104001000440032810000000400205400810600000401180003000201000011a208010009800800001000880010a4016000208000000220150000c02322180040a6201400008000008220000030010812a1100620641020000104a0080800c004402600621080480000000220680620020000080080000101002244054b2040040001000800002000404002002010044810008000200082280208000200040002802044300200100804010000900040020100100c0002484000018004000000008042001002010004b00600042c8000052010200009200202080000000d00090000014080030000002180000004480008042a00920504000005000840000010001b006082100000000010000100801000060800008000802602000802000014600320400000140400400000000044106040010100d000020a200101400090000224080006006051000000010000120008c000000010920050000202180208045110011400020002001800002022204008200010080000840a00040480204410049220800000840320008000002034200280480450046008000440402800110c04003618204d0000060005c0880040014080614028822488a058000018802c8912200220010028a800004001062006004000040000500000000040040c040080000420000004400028020804000a00818020800a0a01a1801124080000030084040826210051004000481300100440010011020000245005000004408c5200a100000a0002008121400200008404010062808280080008016008802000002010b0180100000404400442000004c8008440004000000801402112009802200000000000040012030a1000040000904240000000088808000002000080448440200409000006000008400040801001100401544200002044002000030040160000809080c00c500028d31c001100000020880060080001002000270540001000080000024000400000008000008803000004e12020441000080000200000048a00023000001a0004044110044000001020000084411c000008020000320905002c02300810400912006000080002080015008000a100801900400a020403100000324000088010006104c40006000081208080000300010010020024080082000008a0202090035044001c00040062c020a8180832440200890000102045198200000680033010c8448120000a408060040051040004211000100c024202000504804c00006011001232440028204004448301c84080049261081a7041202008004500428040034084028126001000040003201102000100000102018a61052000004008400000090030c2000000814202200001600820040014041840000200809000020002102d00000008f30184080104400008040228601808004880281a04200001604800800828006302000b2600094805010a820001222004092000010000800c0800000010400800003008080c00400020020000002060004020006a408000040000c010210000c00002c01024080c040100000000008060c200e204200228a0020000034002000404441020200084000000180800042011010000004000910000080040201000004020000500000800040290000080000108090010026002001044202002005000001440100804081200200000000404800000000004124010000011000010040000204000b4101009000020810408003008000000841000224488000040021980800204500000408810000000802000000000401400a042000000018a224000000001650001004884000100041000040950011264b0400084000488000000812810004023002211104880c00030210000000004000100e400000008800000c021008c1080061000010010240000000c4cc0101009000080020022008000020480623c0400021021201c01606004100183024088020008442025110086020000014c010208008003001829100030208011210a260130300090080492401801000412000100e0004420064200000010020404544002170800020040000008980ca040040113a45044000000928020001300003000600000218014008000000000c0401040180000820104880000406200000000004001020c080000000000030081540821112002008411040412000038c021810008c52400800200004010010800c040000280082000802101189490445018000890a0400400001004101040030418400000000000040081810000108200aa00800840001521842488202282000100100c020000000094806401100000000000000000008021004001000880400424180400a24100000004020400801082221000800120014a000520000a00020040188040026001024600800441900480300208020000420403801004084018100120020020931d0008000000221000c00208120200004088a00201000004640000a0802004002090002200404440818420010050018008800200054000044420a0800400840020083640004e2410828091000064100312000130d100000800c003229029802000604000044202100491040088106002004a0250008092480042008400000211001020106000082004080408029800491080008800808104000222000100000084010440000040080000b0928a5002188221008260000a848c1020120110002064000011100101400000188500008021491480000800210080800201000840088000000008004004010200030008000000000048c6004000100010400300100014001000001404804300010820480080202088004200124030004044000001004400080060858828026000108100004016000820008000020000294000022800800104089040884408201020022040006280120008204280128081980400012938004002002000001d00000020008048401040030400080010000001000000100280880008311100008010022801000c1030018080082024001120014000c00200264082400120000108200084011801440100800203188080000000461814408000004000400040c000081200040180004a009100000500420021a1804000000400280020420044810010048094001001002080000c820404202841300c008000000605440152220040000010200480028221046200000100004080028002220030008800000102c0c00084122100a01018000010000800540409000002008a00105000008100006000100420402004000180022002310008000008004880004b14120100000828004010086000000100080000068000808814051030c00004000006009104400000118a0400400011208000800801224004060004200000440000000840c0008004220009200808040100080000008110020000008022290102004800102314008101300068070000120001082021c1168410040060009a00000c00010a00e40040482060000040030000123011313000022a88102000100030000c050000100080c040181004020100000004c40241880001800004010400a3048000004208010210010080010000000000000044000010000cc084000b004100860804864880044082000000000102040000000221882020200e01c18200101020092000011000882000810008000004100100a008103000140000480080004080004240000081000c020002a0000800250000088002008000050000400020045580400240000029200020c041008012000020010000405240100004180800090084000022024002000021400001084126400814040000c0002442100c00001800000006100001008004404c02080b808020b22010104601026000010000000008001004000023240404400442040000084028819070065000090100010604100000000108a080040020084440902008000800010800404002000000109000000000210080000c000008004028400818000502000004002000008500051044c03020000100c802040888000000004100000400408002288404b00200001c000900201020000080000324098c0200000008100198241212100082804000048008282211200a20001441100041420048138000808800021050800200000228804100002410000000400001400090c8220220000004825000300080c00001820000080044102008004804010c000044200401120c000802090301b40000043000103006202000200000004002b018010408400001080008010004300088620800001800000c022001144c024003088001000080200400a00228000006004000d0001224000400600000000020801004000405000240980000a00a701000080040000081080008004420080004402010100000d010212000000000164008000010020010000420000001828080000200018000a9a00308800001200021000402004400618080010042b069010c4100000410000020021801400c02000000200220141a000100001288051000000200020000000000406143800082000020a08208020004100880000001200101045201200000000000040000280010023010080000210030008082040080410144800000000000c00480200080880021200001209004000000080100290001842882042000000044100400080000800004101120400000a30010002400142020206400f401508008930201230c48044100890209028000408210004000588000820c8000000000100000001440111080020400208208020003205082044000600030004000010003840006080401002a002100010411c008460000804812080043000000000000009000880020028188c0022000100408004000000000222000080004018001020011001802008004d0420420025823080080200100020488040030002088000042009000400000000000580440010110450064141002810004810000800ec00000008200080600000040010808007090000001213501400082030020000000000000080000500080401012906000000820088000000091041028441288ae084040101080000c10402160048000450010c0000088400008008000100000008008204401208004000090411081010100800000009000021604000a400003002000000000001b0000040a10015800082022211088820110424080008044401000000000100200180000d021400008200428000010000006000000008000200420e80080180080198240428040004040004401000118804000100182161000020001882806289000204000620000840000000000400000004086141120c48000000080010802000010000000800201000102608100014800020a2048810c800002c8010040000211006008400810020002044020280080204060840113050800005101010001400020040000046000098008100a0002308001600842088000484401101100c0002210358088004601000a004508000009000041200011a00608000000402802020c140081010102200309022000400121002d8000401020800080031208092048030014400002002000200900a000400000c002d000006018200c20000000000200300110108014800020012040104200001001000041080880044032024080000c8002080400c18170011001002006100400b0060040080003040900400000880402000300088090000220601000010220080100080000800008062006000000000000042281a2088020010000000020082208100180000000808040000206000001048011302020a044800001820012400480000211000413000003041c00200032200a220000000440001801000824900003000000800001040140c0011008000000004c01b0001a0000000400001408440541816007020005200a810200132003008000042000215008080830040044040010020000002a1206008000022c1080c000092c4080c00a480002300010008024422002002801420040084008000d30000c0002c00080a00000420018000000000015060048320102200010004020001080004000004224001c600b0001886000440120120400108002004080002498600040004008140000200020000130001000080000180c0023000001024080300281809000240023000020002000004884001001201804008204020000010008821004820002000608100ac081000000000c00018100100200400000400020040060083305000000000220910480200080400a04080001000800401e02002002000160081044040000001004801000200080080060000000b00002000008021840012000184190081512024400020042000010004200508200800220030800092000310040000201041000000080402030090400b2010400810800040130000000048800001000001002000c0c808040001010480040023002800000f00000104088020484005042200082438000000400100184000208000180418200901011028002e00808804000052a00200098130400c00a0024009310091004010006022a000260022000800202010200da0404800302100000110000090000002400830a040204002100d00000020048100058002200040081a4420204280600820020211a04c00000001180800220501080a018102042040001000212001038840092c00802000140100120088000000001002020000201800804610010180000800000099000820100001010090024004000108801022001000c028040000008b1402850000840208840001020801003705000580202000100450100001100808340220201014088840004000100002000000080400402008d41088800100a00440000010082001020000001c000400800000100404280601118088000008082801000a00200001800160200030001000014010008802000104b00550108000101048820002100000801042200400000100008040004302008002002980420240c05000288100000004040004000080802c00200180004440320011000040800291240c086106000480004002000040044819000410081002003042004c20421001000082006001000009000028c08802c060008000000802201002800140240240128040001110a0300c81260b8c144090220002141802000c040003000110000000a080000400000220a020e280000404800000041006101000101018098400804000303018000061000004040801024080229012600020000044803040600308ca100005000080e00008000001061121d084120a4104000400c40002800880043000400042002000000181004008000020880040022010810000021000c1040100010010488020011001800200104200010400000a10200000048002084008c020001200100601020008800090000420000891000003800000404000611820011a800890400082000420cc000000e102040100c0214009000085824803100000020800000010200441040880050820020510a8048008000000800000002088000000000202500c0000900100908006c008409450000121021004080064000080008804805004088e010012004102008201001020400000881038082420803040020000005198008041054a400280800280000200814280200201064000200800004000c60384120020400012000004080218840000000002012080030668810000800404000000024081000040024080042002000041000c00000c204a006218008504020a21001430940420000100108000020080084100000000060cc448000048400000422001100c005202a08200080004104008030420808888042008201700800ec1800803004080040036028900000000041001000a0436003020140402010828260500010012140060204000614001484801284300000304000020040b4a2911484b0600200a008a18612001c4454348000048800d11044000010000106110480000000002c8a002a000000092000080200c0284401408003200000044822040202285006800198008014801002889002800600880800812000a4008c00400808000a1740800108001008a04280100c1004210012000120000908890800490000840028250038050000820000200300044080100020020002000080200c8040050001084407014080000a0000280040070080010a000004208512321882504000e100000a48c02400811020044040080040a400900400400008220011445800000099200905009130080000030424440000e020040001000842c01000284000508024000410081004118004010200009400080880008180004002802003000800e00080100980800040c3008040101800880c000400200e0000000000044900040c812801200000002088b08000644042000800071000004800000a10a401004803020880088000180082201040000020800801082218000100405060020000044010002002800805000801200100012200100018c461088118020041000008a00001020200c0412124000200024002411200000800082408011440020011000000004081400400420000044400010001400802008000261002888300488a00000020a4520459050e00040a881140090016750000348400030410800b2004830018000000403000480880c242188249000180091000841065400c00902002201408001040000e0442040000000515400100400020a180500010009022001008201100000201038010000000410200d0042600264002008000801c818048002041502820120000008004000040001011000404450204000400140000800004124180100401800202803001200040002009204022010011008002400219080120040140081000048500801404006401f4014080002000002c0000410022400010011804112009002700812088580080005041000000000019006106a00200200c802040140108080650110010000060020410000020000804000a8005210201008018102b40a840410283800300c0006006000004208000040804441004136000350200050a49448400402000402fc040001180000100840200020806001a0220200200000a802c20c0002000011011040081002018040400200a1840209080010104871439008000042040a08088000208402011010100a804004004000010200021000010246000000400012c32041002101102c0050000040000100005000008808510068000003005220100000400046800001000000900004008810034002004000020411010610180022180086000000053040841a2000020001090588023000810e006190044201008120e4808002000004018600824c21880284000204084110830808000409004040c00043100c0a0000002001000501100008024041002001020098620000120019a0801000002020280810130400240001100008124000400800000002800980b000620180014c000200402000120200020040a2000400080100048800202480401422800002840006d160401000104100a0144500042010112011c0000228000018400020011200a8200080020000040002045081204302001004024200c002900480100135080005040c064080004000800800000c0108008000001482090000002000680000420480000100000080000118201002406000100902404862400000009804004400800200800001000000000201018008000010005202004088100c00042e00201101140000004119000802001000800a00010024080800622822003184181010044101c0084010003108011a30201808400456000211008200214000810480000800100000040200122080406001210108a0481102180002000a120110040c0040280060a0040014008180000c114c880062010000008004830c00100000084088104d02000002420108000000002380004a000800100400244c00100582404854250001c808004c012020020042800003001104608031100b8020104a001004a01220508119145810021202810222000000000044000080000084000400200500066894000010300c002000808610000000801184000008008001700c8000880000400280808000480440020008a06025814800c42003a0208004044022000000880040001900096040195000000000000001004002482000000090000208010000080800018000000a10404800413171008208008006010000800000411101084140800820a308000220090810080050082220000060004040822002181800984000000010250801a0428400001800080000010000002602811008002020180028010000003801240002002100010900004220481504060002200000812020202800c000402801100404084002889000000012408806000001001009a000800224081140040004088418000a028020019624210002001081002a01100000022100000885006200406000220200000c108e400200401240800000000000000001800004080844004020000080082401a184820001021500820008200040a2400040090228402020020140040004106008181400a0000992600820400009041210240800000180099000802000002000000184000011e0120200001008100200400400020000200000000900040000140004220010400000940100240a80006080008028008400800840000100040600181002418842810c000000020102e00800a00092002800002a0048000400802802a412002121080048400400400420c400c9000000200d909018000400001440000001a4090300834281204800000000880c0001100010010400a0800030004214000001000920920080c8060080225884400902001018000000000020000040091029211000010a0100a0020400401120010b8000800004002000010388a0880202800004c012200001002800c04040288100190000000290543448000009040404420398800082cc0040020380804001400000020003200100648080106002040818023000008812c0000050410644800600000280c850080000020011424e8000270000001004400214e21200040010c400c00000181000121c24012011010200004400001026c022808004000a0020102140014008622a0012008208022802080e06802004200400111208098082006814202000820101a041388034010000000082442300020000040060002081080401182900806c00202833400200100208c8c0204300018002000800701102d020010008004000a2623041480c01212008a084030c0810060000200c004000080400012000808104207a00000090400010500008300022013004000400000211141482002002004001200a0c000800a0020180002122820100400040e00021000d005811080200020024100020a0001080000200180040120d010b0080014880008042020010320080401100000018040ac20011428c00084008004402220200208a004410a010240400414400000c200000180088104040220000800400001049008e0600000882000820008000008004c90248e00000200201100000400146044401012000300c4489000016008004000003c4004000000002010c0060098154110200804c0241806440201110100088043220020409714820000000468b000100000098020200218000005000000200000000601000010441002048090000100108104801000000044cc3140000800188125400098088020088020846a40000000000080040050021040a0200124808280820204003849c02001280004000440010250004000210080004000010040000184004008008002000060280000404810000c8040024000000800042803460900020010204102200000488100048140000320001c00020000100020090002008808000410a020000020002884488800430000800002084030000000e00001280800080000005190000004008c8044080090000010801000000084802008002600000c00010000002080000110002105802021c0810410240200000002000080048920000011020402000802015400c0011082100080000005118402040c40200000004402220020840480000022810001000010040080002240c00804080040200430001044120000a534008001600280808223040900080045013800a0042001024080000018000002081844012004c910c824402080000002a01580200180440201098400000212108800c12004a099022080801111024c20410b22000248088222000001030204c201a000404001540e011410026001004801010408320c0044000100040102000000888204040000080440821821c000081048002000005320800000010000024000022002202000028002000040020000e4880010003005904602800a808124c0040890c0000012205840882080008000403030000010480444100040800000a200000024000400803204000004081524000004000209000080000220020800004042042820000020a08000480004040004004600000030000448910002082040000c0080240004001080000d52640024000020008000801800802000004000800008080000048000800081004806000000804800440000004890009000600200440200000100080100048800450241012003004000100000000040404240910002040400009001c00021000900181000050000088e290040000000085680100025000e0010101000004000100c018b0040002000600008100088000010020280000000200000510002080000008a200000200000280020800002009c42040000000204c8101004000098622080044584664100000000006030000409040102084420000000598d0041002001700120000002044000000022038001408802400004a20040e1020000204480410402000041c008a009000030981800409005000044011089140024800800046000200001000000000000a044020040024108268000800000044220420000ca008d00008080402020403800090000291508482100040038072001020c01284800000004000e100000000100108022004090027110008101400042080080102800050030010841010228100000a000410100048400120a41801008132038188c100220401010400020052280088000000000800000020183042042004001700060c48284000010000020049a09008004000203085000020000100200042088008040102210b1000000004800400800000004000210040210000081c4002040000600800c010084400404204280020089001011000890000025081850004a201840004000003100001000044082000008024002210000cd0a00360000c00000020210040920082000900420000040104828002061100000aa0002200400100888602110004020021040a001002002081102844005e0380030048014044200c0040884008102220002011040800880000144500e0210212c81084058002820a20640100190148800111208400b0200c202004804000020841001023004300040804629010610124800600010440000304410040100080400006400000908000880048007400702000002a010c4c42e20000200fb00022104019c020002400000084042000002a100000002040401100000200800000620088000009460000001040004880100000440c103000100461a20480148050010000009020200020218000081000000000840000401098c024001022008114c010080001800520801100080008140044020a80d10040110000a0140080024045024180400980044000401810a00000611200000040029242190041002208800080030061020000008085810000022420a110000004040801200004000010020910c0090108003c402e00a008818c802000a00000804001803080220000110018400060220803004a02201b0000002000830000091400020000004004404000000446084000200000008203001010048001000800051024414000909100d80000080000003200000019000000014830004c001000a0040c400000020000420000800000200504008c00a44001000000203100000020240000481205008446490041812c44000108100148005608000040000000000014202240005c10440441019092000800200204200800080100000000010400191102000004410180c1261004048902000000209000800c202208a0190000210000040128002244001000220008000400004082111118080800000800c4002020880008800048001000002001180008080004011400002006201000004020000840004000040110000d00000000001100606200888020000021402c000090000082000004d0044001000000004400020001020090208000084400810000000000001000010000e02640908040001002000280220440000208402000104b000804480010980040081041808200040004201018008400041084040200404000409815201810000020810220488004000020048004106100001000000c810818800400002084110020480000014410042008002000008040100080444020a141000c15040312000008000030291082821002202080042102000080088024112200800020002042e00014200400190204022230002008004020800001008040082111000104a24400819800400e8100010008800000000001800000902012000810119088026000049225000c1200088088000410000401403881a0008040840041220000402208140880c405600200104020082120008124000200011880c0400a88702008842011000403004300400000008000010006480600428081801000400240400084810800c01490028103800000a0048040100008000025411000c000000000a009000200001804042000508100410c300040000032400004010000110000000008408205001000081e20610020000266403008000008500001102040020001100400004800009404000c0300818004020a110080040000084100500000411000010100c800381000000004100080008400822410004820082000001c002020609601020000060740404100000204040805027008104400000010000028100002080044204050000210480124801050000002080000880000812300180004400260120006080182181080020400002011042043040010008000008000014802d000200000022000000b400000c08110000000100020000010200d0000a204004407008000c0200820840080124000000d008140822600a40c0002300a00400008a010a000412024018000900800002c003000002000220c04408040006120000000001010000480561a600000010200010080a400206000000001608000000483004012004a8020081000100024080000009004406202084880000200000000004040000400008102002150980884000200100000020810420008000000001121c1002020000008026041002508100018100090c0000242002000088510120814090c434a010800400809000060000000208000121128e8004092040040602402008808001000a40802204280000140405000200110000000200401c0a02000200000004081202008080000200100008012000000405080001401010008001000880001041040010801807000100100008a080208001000028000080008040081000000000623020900e0000202011000480002100420000450030a0023204600420000820080000006000260402000408000005201aa01005000201000044402254000800000134089080040d800008218050400000000988464090000130028002400000c850002100000d004000020000402c400008820c0140420490600810020884042b00010208400800000020406002002020022262c0c04000308041b04050001000c10a0210010401042107004200100002020810008002004480008000020016a42c020902300800040005444a0e4088a0210100408c0420000006000804144000088202820000e800102040082800022840200080000000028000081020000410009002101800001180010000800048485660088100002480888088202041262090000001100401000000042003280100210001088480026002101a804010004003200000040401001800040102084009808010c212000a41802020c200601014001100400480200000410200110104010450002000010050411000180050400c0001000800000881000000201000904020000100001268005002a900800900002010180004401000080200042044380484004000000401034440100009004000600400081c000200004800105010030041204c901208960050060210180080700031810040820c400840040402808108200110008040000008041002180001020002d0a0408001000c141001000001008001040000020120805009004509200910000221a0300202028008806840822509800d826483000000200000010040100842002240000c042112080a0080200400004028040002010800802012010000c005a00021102800200040084098400004410a2400481000000408020c130100020000041a030008081804000000504080121040200080220190051080910490040030000008560808040000c01004008822080b02010000041180c10000056108092010537021800082140014a01000009060011004095100010022c0004024010642050004510400a0041000001000400020888000001400a218000504a01200140c000401060000042082008808002a8010000000810600a20c000001c4020401020848a208902000100c400800000400911000108080404240000010000800080200000020204010030410080429000091038011020800008000006008188020004044000044088700e1240081030008004102000000410a0214208680020008a0086008008150470108c81000000001201600880200000860000008090028410883020400144000100088500820012110040002400000002410058000001810080050408005000402100028081208100e010002001000000000c540001022200100182000000001801000800800000200020001820010842000006002008000020e0000400030004440000400001001000084002140000180010008081051000401014082840200004010008804040a2142d00000100800068000014001043002200813000c3000008a04080000c400008000014000000100200200000200012004083006006080009000a09090088080001202000000012011100080040820c001012410280400080251000000060080208f0249000000001408004221000041882c01208040802409021038008410002a0200c100044802000c00608010088000018412004000004401400801500010204000880403003110000684200d020044a60002000108120000002100214220820019008000004147518041051001082040000000012808000008080a0000040420002000000091060504084010249091000306001100010042480800102104081008040000220001102009400802080080a204000600108800023001100280002009023440002002402d000080001481200040440098000000800102040010092420400400802040000000008000702000004007802100000080440000002041000240218008c0020104618014140a58a8020000002611090000120008400001800400040c8120042024012204200000000000106080030010000012c018000440060100102a080000012009000009000008020450800000084c800060002008008004800008040106000001000008210180104008004100308000020080049000400004240000010004001400400808400400060002042004000000224410008000800a0200008700450041c080450a0500101000800100020a0000120206080880c0002a0148020488208220050019441842000204202000080a00010008922000040040008600100a00812240020508100800000482220400912804001e802018004412402400220001200104080102010520001800060001000000008200200040480104003001000000428608110804080000008450020010a000c82060430404408201000003000011000041140080205004008870052001a43900000206100010098008501008200004026b41a000200000c000a080416502100404102c9001400005800030081040408003012208040040020004110100000098400c00608410a00080080008000088020000002000100d002000080004800200060220058200080044801011000400102080808000102a000210000c00040000080064002000008a000000048004c00000000020140084401080800048004011120080100210100402000044184000000401018001420042002200000000f2000a8070a0060005a82084200081000288a40081002001094008040000000010000008088100020000c01801248002000210000242422200050048100000080000124000841c94040208824000231025102080004012000014020100000020e8021210080041006091810004000011000104002000002108088200051010000022058120040c82000028801900e1002190002088402001555004c250002c18600002400000000090100004010290000820000041002010000008010200000a000100048051800000001021012d50002104202540c0100410941808c0c800008000680000000550060044000000004804001202098082000000c0001800100002308000020000020010000014009010004440000a004c007008000001800a8060000000c0040200130480400000908010022000218210020a120000009040000208208800050000049000010000441004032000010068000040000100050080400400000000500080100080c481000080880808211520814010000010008800000408004800042100000221240004051080000a02010000001420440044008200d01840000000811a0020220008100e120008048000401001000200040114300000408101002008003005000420012800888000000010890401024014220000826402000000800002204000046082121000004060001422080100001014002050400000031008081204080a2883000006100108000201000a420810023009200100210009020084040000040000810010401200c92800a00294108004008c018108100890481000020400004100106000220011c000408102000440000400008e080000000001400004041200002200000000100085003a114010000006002109000084000000c8210024800810040480c0220040a2800002000000088208440001405a06130104000021c01021444040102100000118004000202845212080002000a800008220800000080041000088012001088011043c05000880024140604040019c67801005000004408000200440000208082004980c000a1048020008008081080000120070040040004001000000240160c400810000003880242402080310c010000200000400000500000000288012200822000000000080441000802006001000800020101200000004000100000000080004000c00220c11040080001800044182a2801400c00b2030040083000004410a00002120004900141012108390100040e4040000090a3070020100008080200804010040000600a10000100201004400500020000000020001002000820000000887000400008860044824000108000102009220b80000620003200040002201020040040080004040100a8000082004808100480200010220001000840044000009400408012050004008050000000000200000008008804c00200204500c012008c0010044280008804404f402c403010010002c00408a012200008040d00083000100a8a8802000000cc026088000080402c212200042c05904400140e000004511208000400831020800400002a1802002041200008020024400a000802864000010880002000610008408c80884d200001003601000010460020080020004412010224408240440025040206000080000400200001000800400000010008200008000021024c8a208000886c01040801010020400210801021403201d800100102003000000000100000001800000044008502202604080040040280022000000112200000400000660480680000181000004024081104007000202000c00800184104818000a000020010219e000100010020094800005000000200100200000001300000cb00040020001000000202010000002000000080000041591000884000203f01204008601000000000008812208080070001000140094442000440080800038050400108394006008108010011811400084104262004060a5000a880000082900310004220032020050018004500028002030000000040004004000008020041180089222000200011201020040000280a02030010081800081010544080003000000000438010002105080000b80604908008002000008012100080904820e0c8041010840450014180a400000340200240810048000040200002112400201c084008a100001000010040001000080100000400004000804000806001006008a26c0802200000120008008000410004b0400c108030000400160a042060040044001c08188010440401100410500111002020100c2010800c00050200000260468000802024404404c04000880241002050010410431410000081400011080190a000200000006041001000080822020411604000a0000102020020010000000006082800040408a144010288002004008000000011000000028a20441000040000148300104001c0801010104c08000440010060110005000084000400802c0012012a0211144400508000040080040100040048000010000000804028c441d0101000802100021600002440880480022c0100280100206001008004440100100000010008018204042413013c000008603800004800481002080000300280401004202280a10600220040040001020000002842002000003004200882a662010508000c400000e009800040400820880040200104000008800010000a60041100108000b601000000082101000804004a00003000000022842801a81950403040800400080032400080400000491b80580001000124100020800040004000a06200800080400c408100002601800800001000022001024208280401102c80041014001a0020093a0008808240069000001100000520208d00040004000000048000000001a400200a0000802020800080850001004010008000000000424002020110040800200830033803400200040010088200300100008004122202000001000200a00c010000023a0401044000201c002a280100000100024102100000010802020004120c401220a000240a0220080000a00008838001000200100180900650410010000106010008200830000419d0008004100040400200102080800240024010200c4102810000080a0044007001524008804000000000020a00100000144800060900201c000009001087000300200120048030040004041040101100c00202080304880280b01400c0802c002002080900020408028000040400083080000081108010000006200a0428800041009100204008600084600200000802800000062010000000408002040100000290000220350122081800016000000420000000201002000000010000004000010a000048041c0580000000400430080108008000001000902020810808840204410001060400001a000441000082021000300025204000860440120910202480004060200000000000080000000000001000042100a8d00a40090069000000010b8004008008000110109100010420840044132400304000000000826418010062080022080c4000000088004100601000080060008000030818010071008407000000004520c642112008114049020084044081244010200548200483201da00045802188104410045060024080a40c00800084000422000108008010808000004228a8300098000e00224820004000184080000000428025001000001020490100028220009024401030010a880140040000410000003000400004000000810000000409000184080300200000a004020240864400010020014000000018400408180224400010828002000014805220480001200080000410080080002000001000800540500028a00241040000004854220008440c008000090000080000a008800001820204800c820810200404840048180020000030015000001085183058300482100022000018000084008000010002000e188005011000808aa00002104140e4400100051844010000009320c000200031504004042401280000005000d100200000000008000000248000109000d40101001022002020100000000421000068a8048860000800000482009404080009100c800000002004900000808613e88201c204300001802030a004000000004800200089000144030020080004000200850208600080002060024240000e08844118082000005301300808a0000034002304004063004000002120000000004040010000024400002a008804000280110010200000001400802000200488200002801081004002a080004088000000000000440800000001040440421000140d301401280000806a410280840088000a210080d066005000000028001088000029004024200000006400850401000a010000000000080c01120001000052000000007001522cc084022006508000000400401480800001048689000000001a800000000020080000016400100080040000210080808000208604b0409041288000080004000002004004020000000c0000420090009210003140000cc40e0080010020400c100000000011015402088001050081c082000000001010000000180280088004880000000000000000000088208620020100000101102600200800500101204180020000040210000899200082088000008808020140000002020c0001280080800000000004240000018410202000401010c0000000000600000e200100040004822003805800020008024018214200140000008100e082000004211108210c1006010000805204980500080a00900044811088820600004000080404a20400a2404110014204a0000002900a00090408000c90a000031902105001003010140410040004800510048000800404042802000000008000100010012020020000080100080e00008020403241010010002144012041000401442030080000010010408018010220005202001000c0000000001890806001080601040089305000400005018a1041104220000a040608e8000001801991000110000c308c00a10001000880020000020080004801000080000c020010808009008c0010000004402008010202803001082864401000180004020060a208004804000000002200500012a118400b0000101040802c0010084180690020280020061200400c0008000001010400004000288106004021208c124030500100084000120021040081000030000000a02012008000c004200334000800000230000100208080008004001000101800204670220880080044000019010c11100408002081041200010080421021040005c01002780088802380210090000044002000190080541a000004a0000001200088030102002000220080020000024861010081200800000b9480080000100000054008020410e4048200401604040010001001a84004100200100040120020241448002328022809020001480800004800118000000026050010800020400209801202400042100510000120688040c12000080408000400200c88040040002018080c842140001009008120041800cc0008210059040004260020040400003120000100d010201800c04020006140080004080000700220222041180448020009800800040001240800000400080010020010002110288900100410408800400100080820481000010040000200000080880440000888880005000100004404020010043080004000000400660020000002040000c880000c04008004048e0221010109008048010000040004200010200088000032000450272800000110000806008010441022210000080724002000401a0008920081000201100a002840300008000000000010084800000000044000400000003002041204400000600054100040100080900000020648100005110130000000000010a0a40900800aa4a000200400c02812e00034000084800000c80000c00800b040009a220011c030000000c04412d0e20010000130480a802042241099805882420004a210000010004cc04102801000802000200004440560a00084040000604002600500100144140002000280000000800230090001022002130020002830100005000000044408000002c020000800880007001000020900010500060006c580004050024894000819020080009c00040044000101208000000004011002c0c111098020200001002000110200000005000000004004000400240000088848000000080202000009200cc0400110a820000d0020110009d0000080a104900300220118002000100298112080204610004000158100002000004010200000080000000d0800020048a030000061000004800080000000011000010240000009300012820001c00881001102000104220010040062018424012104001800808000008100023800030002023c028000800a00220042104100800040800020100040000001042018004000001d006c0921024011028830470000240040280200c00080481160800040100000111084000500000000112049100008000000c20810040000402101404003000140000004208c2e41c81000220202110049000000480100a0680020800442000019802008d0000888080200000000000800000800405384004020400450408006080816081044000100a0120050000003081082c00008040000440180104008002000081100102010218000500240021004888400100009200800a2210210022200220080021020400c0c90100003042000109004022910000800000220050024000032022040822002100aa802080001101884800000490100480000000080e4084401800800b244000200900444290020000480140004000900001005260000a0240040818800401000001100000028000008040209002000440400022210170800404040046848009021008a8804420000008040820021000020002883210200820203800810008084000900a01c240440000844800140000080000030220410000026010002048004800000100d4200008e02401201420000085800000880000005040410002004808204200020a300201010000000840304008000040802f010800404048418004000000a02020600040020000801004020188400002802000c8000440070059848800000000000000320090400028006402200101221200261120ec400000810148c42000000040080600030010002002480c10211180c5200102006004010008008a108840000002400005011280140300011088c081022230491068000004802700c01632902081800000a08000310012003014800000001c4000084004000250008c0081000220010020210081040000040800081280640400882850822201002040194400020c0080044006100008006c27480b000480120902380c90260028000004090060800204908021800000880060200100428044220000880444880000000800040510100080024001016010808020a03000c0080605210800100407000b80022804000110102ea4004090008006840000040300d4004000100480020001200c0018ca101004c02021280080141008040c00020802c00401000088220001268018000200200801200000c11880040003558022001040105408164e201206580005001c0083108402200115800400421000218100c0084200040000830228141400100400110082a00215020001044800a000010001a0460200000000400000000000804820300020800000f0108041004081101000447200424004040007167400814200e20340300064000220802c48000000080008082800000080204048140431c2088a00000805c104400801008080801220432008800200005011800480108200000001020028406040344082800008811080008462008804068010008022400058001104c090c4000620000822888005000208010103000002800010c4004005000a00001040200804240000a00420000000001004180a080128800006083005900240c1020083006180000008000090440030400800085000009010402c002d8bc088000100000005140000000410a810a0000800002160100000008404480108000c0800028000001900048a0020100040001000000004001000000400100021110000340004404000000400284100003088600280020020180100011000020000108040000000010008824002800043002044212080060448300408488000200801040000600000804090230320005809185814011004804a010084e00008000c0a0a00020612000480840a2000001001001a80532400e000515000a4340050000099804803245004044000008820040880040202400004200000400310485050a20008050008c008000830200000008488102800920410020c40020000000002002010808800402420180880240040680092020818210240044522c4090040802003a1040d8043021010a0890000000110002031000830000002000201a802280000401940000382088a0040234201000151080000104130000a40002003085482100000200c00600128080114048004c000088012008800002800021200241000010000000104820000000024448000a6044188200200010005020201011804080204000000800000000884000004600080800804000a00010088a00188000801c06000085010400000000918040000044000100800300200300140400120080050012010c0000008108010128810828010000800814020000500c050442400040080dc10120a00046640004002001808002006002000203014200000310860183001324000123464000c00c100000800800000300000000600009040812001100800000061204900422008000128106450012002042507040108a084080a40208200012a000100200ac42600810000000040a0008803804200580100080060080120c902001402a800220040040009084400048007400002400001441010a81200500019001004003042104000100000c8104110080000002e00a6890004008140010008810700d02a4690008012008100890400500b081010800c11060420080380408010428020018000000824000008000680910080040054002021000284229000081990040034040412040134410144000000080900000610000020808002082200002600a222030005410220801000080028080008080041050008140080204180a80080c000a0060408002120020007070400020100000010000482080044405400108005100600a0114006008000e00002001100080180240000000204401820000041c1001010000010024002001000220a0004880008000000004000100000240020400410000c2001084011000100c0000000001080a000010000404c2000200000410021000810080000101210d01200211004080844030000400008010c01100080366441000884004830026080000908c004806000100408300802220000102100000216011502400012880180428480020040850003240006018000000011200420840400111008204055124491321842042020080180408380010002032003008000610800b3020000218200020101240199929500c0212200000008800640880701090008820000084018600008000c0000820300008420010020c25004000218184000008500030000084101800a8f0010100002100054000040000002a046101088800000001200028844312080906011402800140000440184008084008804a1080280009288b0044400000400008000c400b208048240800000804800026600b0000800a249180000004800200004084c0808801004800200002200000001200000c1c50002200100402100818100001404030424884500d0001c0200000000280a0042200a24008440206004090900000000100c0008400460100109000a480001200a4000008310210902004380600b022d4125080100621804490002004c00000000410c242031000008000000080148208020001021ca21040000040cc20000401103004000251100008052000b02004008090042800042002200008000409068020002200011004008002200300000001001002000008000018003040005401000008080440005900020100200814000020200300a001920002000800140142000194008438004080805006080b0003000008012010308201810640000881429200000004c0402040086000b8022018204002048300420000148000000080108120414304801001000040800000900230400042022000200008200e0301008021020210200004827c20900040400200828004008120048800006001001810000001000022a1002043001000882080040400110004038001000408a02100a300c0820111805000004000000000000022060010040002011008048500038c0301a0800220090080200680489104002000080108000220502201004200200201200010000200840022242011000100a08010b401200004822021000882400c0b012008009842011002002600688104000800240064402000081200604400070010802a4080038030015a00602820109000c4000180844000000100504c41044024000008000023004000c00051000105040000100a014000000440060090000250210002820070101000486300420000008000034002080004000201184010040a500a880344000004c2300008000080a280010000013c50d008000000051020041102002000000200020002000001000408100400000020080001000010e01200080800002004000228114420a410200108608000000000048106050010100100c0120010408c0400200a244000180408240030440a3214004000420005921020000400a00195000001002c80c00000a00138080800240000512180902002400400200c200801400c001208040220002040440108400028850062140020808021408400401040882080100004090240198408812001000680400c002648403600d10240021050020100a048210424105028003805800810010202220011000010008080002000000323002303001000400200402100080800001001080000000000000000010800100000a0402500040040000100049602050201408040001208080104000098010041044801008010804200081101000a0400103004021040000804040008100090890c08022180342201c0045800000322001004201000400009800cc00941200020001000010100010024192803800002400600900010046800122044010000009801802c021080000402200001200848400140040089003800208002806800240002c01720700210814028800802020001000200301c800808415310101400030000c000040280000210000000400000402242400008880400010001004001120018200420002401020c02400220018202224c028011608041832c0230180050a3008010c000002600004808040209000802020082000008804002a0804c044208201000000142e0001088802040931080003010124000000008020000010001002002200100008100080000040802418004000020201020088040040004a040084908000042000004010188008203000801d0004000004021a006000421100c32806001141100230600000800080000080004000400210180020080400280210800810000000c02042020900080400440028108000003000808404000000080c822001418140002000200000188000000000080000c010080000004400108b00800803000000008002100a010008106001800002c2224200008860200900000002000a10a00180400240402100099010121008302100a2020000018024022080000002801208000040082020020040000000000000824110040809004080004000c140508250890008c004040000480000810004000010810240010c50020908100e00000002000060b060c04805005805101408650c00000180002490004000208020844011041004000002240008080020c01012000000408208000000011000000050204000000820000022000202000000200002000128400002244008400018010001000100081050000300c102008651000200800004280140024240431820a00000220120002205200a91e0080102000022001a080020002000040080011000018040241000010042080200c01008800001001020820080128000000041230080020800a0001000000046033482000000410040084000180300000000404101088000220002100188a20a3106c00806883c01210000210022000000204600080002000009000080020400049401000842000004004000000000801a0200000411200001008012280011008002008d004020000400000020020001008201020002040010000300008100010084810020000000200008884600600070010201808000808802000a200ca00014021430411400402245112040010040010008100040100410004002402400004000044100080040220024408205005800a0800401010000857020000400200a0000200100008001845204100004000000034060c08025026040000003622010018000a2080006001001002600141406504040690204000000002802c226100001801002200300097c6088000200000a1060000aa80100040200980088c440200802c400000092004080308218000500400132048c8880104011910000000000188800000610030100941012102020000510000000a4008448030080001020800000a0000e00040800040300881000a088004100040424a110c00061001000201188002058241002180044500000001000020321241080020000080000100c210132809800804040001080006008320100200450020004042040008100000000200810000002000030000c400118a04000040000620001004800001a2000000214810008311052202000020050024001300848402001008908b000000400000080020c2080001808400010000d010020200000c001042002002100088100008810402032000010000600000221000040000140004104000400010800002080080800800010400010000018000080004000000000c0001002810225800401000200900280020000400020004002006080000580120800020000100000000c20409824204002089804800041020300002021020001048080212214020800200040042000258812200c01100000800140680500a400100c00608101000104000021810008900000041000e001400180188802000508010c0006004000148480040809006c0100c58009008c2088514a01004c028439200000000202000800240001204910a7188000041a00000200012900000244000420804000082000984004200008022a100c002400084a000c0004004000048102180080110000a1000920200802500801100044005004480440000200100024812100010d00af0041800182002a001049046201520050000004306800000000a02400000800020000027000000030001201085800484004c02020a90064400004002000100026880241180082000040180000004000c240010405000000a0400600300010c4105000000108000010202000200014489010404d0024000010008040430000814000008700d000882210500020c10400000004202300900240240404001c4000000000000000040802042001080040800201600000000000010240000000100015104640020110c244000020000082004001018001011101000a418c008400e090048000828018c400000802810180000000209110001a805501a00080040118280800848012018000416003004088408410004018018060040022804004000000000010081200001443220028001c0844c0020001024004300000284020e40049002408228050036100008820000000480224004101043024410200080006082a009004080000001040020260a004800100403060040085202003009044080003a0510090040010104102040000001021520000000022180200008000000440003001b000a8504020990401a4004549108400200301040032440004000d00000000000000010200000010a20020080181204084812401080d10320000100080010100001002004020000180080700040000000000010802081000390000100020000040000080200030200800000d00040800000000020110008240080000000020401280510a2404800010820c060080001001002000900c4000020002018002002000200220402020080080000000044000004000000882101089000300c1800402200000090c804500509080000420040100148220d000080088220210001000100010808024080004000c601100662242080020008008000008c0000040300190000000000c2900009100880014424103138000003060200800006000000000c1501062200000120004100828080000031000080044201245400000022200100188822a480084000060008503800002000800204001000241030002008004080000000120253880291080a020404002200040081010421000002006400002000000c90000080000314004014001400a04010001000082000010000000280821002000018800029104000001ad808481800a00885a0220008800010082082001000000408c20430029c262010008000042000200090208044000088201100000002001010020020008400000020080a20010000810004801500800400080044002041000000602480010442040820102900000580080c004400400840840800044249008100001022000040800102000968402000a200000804011026101020000000050000280000008400d04000220020008010001103002042202200000804040000001120050200008080845902c00902000010000001080004000001000100010000200d80000001004200204010a2004100400000088000a1082404200890000c00000008004006010200420811400100080002210000000000041041882d084002280041000011010000050000028064500084020a042058000040000006451008108200000200030019080420004c00000000820021c0042480400020000000001184090540c002080200500400002880000240810200002010c040c098104011000001040204400000008040044000000200066000218200c012001500048002611220000d0001021002000000001100388000000200905000021000010000c002100180000010a4020008482260000001080004012248092209000010060084066112010000004200000040000000000018000020061002040000000120084800012080000090204010b802080088010008015020820401008094203a9000004020c0020000012000000480040408a014010288900800502885000000000010800102002800224882f8000400808004180009400421018051a004418822102144088048020451014410012081004400200000a00400040000100000248110039800412a02421004050000300081418010813000c1002020000001000002048100c0c0002100115018806000000882104010618000000020080b000000254104015098040002084200006000008100010b000000000000000003010120188200005008003220000800004044000008008004c0010182004820010000003082400140009202c01000002000412222089004000408040094ba00010000102804000400000000020004800210200800400c800e0880280410049024208800208020041050400910a0810001108202200009004012400000010004000202000802c1020030030000800004101280100408000004800540210000029000002009000c808208010c01064001040002800328020800001002181802692400002800800440080100096009802400038200800401308240028c0022000802040000000000c089001901101080040002a000200120064000048820420001000000100302600200c114007030002020c9804b04004448200181840048200010200c2000228200800a004000000020081012900812040204018000800040001200180024004088000c4000001000808240050a00006000220000000c4040206080000100010081008408a009a40848064400400000200000000480060002120005009a02040002800364000224100000000008090084d00000010010020000c000220000040020900080000024000201000c014002000806080200120a0100007110008002480021c518820802405482500008000801288220440100840088091100040204800040020241000018000200988c40100c80100200004808004c002800002000164028004400004410420880000481007920800100000a3c0422024182008004104000001000800142200000840000010200001e224000008404100023409500c0c60440888102004c010000804000012020800830004880180018001010200401060010040000280100000408000830100001089000840001c00800019204482000408000800408a800c0000c8402008000212004401400100400900214020b01100402010088000000801000804000424424818000180092400800000010600a4021002004000008c006200000800003103b4118000002c24000201c004070011800000800400110100000108000024004400410081140100200000000000030000040000642081000000521010000180000300c8004202801200100000000008410080000100020000000a043000000c300022010004800200103000004000000004020c9420001000810c5000004c3480040052080044120000000080e00040440000000640000d480b000800002400000440808806000000110000000800400820890002000100400004410041001000008880080320200000044000010004000000024020c40100080080000004000a60800010012204100020001040002000002000000204020050002401420800c2010140810400908000500200000000084420020011000009008008840626000000000142008800008420004101809000000210204c000312028140a080630402200082049a0005820002000060120085cd4110020058101008000409420480020c104200000000002000090208010020060070200060000020a48400800a9304002009014018800100000042100010000800024000004400001001100600000800208848400007210200c00a004000020500c0080440802800011011080800404201108100018d3084003004811a100200000a01401020000864009000420a8008410884060021a308882600840040c00000620012410004a000000210000c600200030800040400d000000010020008902000482240022000801202014000c000114000000000001000208400000608822400400084010000020110000c040c0200024010000000c018000020008002040100440084208008200000201020020000200008285040008405800000502041110040020410002804201005104300400801024882200004200000000104001800004300861230008100a1000200300004040000000008020022010490401a0004180000000201010448022040a06080080400101880000020000911240012048a0014000040000000a0000022009012040a012010000040020090002002104022600a00010000042186002020022000000004083040904414008401800000002003200000044090a0000a00010000012088943600d042000207000105804840900025880000420104001200001500a000040a6081802000040000e02400009822811008082002060200044808400006080201800060000020882000110028408008000040884002200088040c100080000600908251801101004020006210008400102000240800104100421a00020001080084006104000c080801000200040200040b00200004109000420241001021000284101004a8803880405001000000000010080880400112022002080c040040480086044800085000410e0020302008220000000400000080240010000022061000080402002200080000600020810000000000000000c0c00400110110000010040000200021a0100208250c0088004000008204801000c40060010000000020002001000050300042006000039400880844005225020000642070c20880208002088c01c00020000022001020200114c03000003400001000000020b086200c004081004400060000000880000000082000008022100000004003200d0080040018800003008400c0000090004060400000800000a00a4008600a0a0280b54418200080404103048300240000011120400040000044000800012894141182482004a0400402000004009100010001062002040042121001218004980001a010824a0100812040d2601041000800202014011a0005030000000c0101000000108802520801480c040080004494c44400214000000108011001800004c0010011004000200010000c2004084800c804240102208810419832a0800000120018001000018003100800000001002000080011000900400003000811040026084a2040120010100e1b00a0014010008004132002900820004888000006000c10006000400002001000000228000000080021020010744100400001001207d8004040060000c0088a008b00180206400880000048000140400810060008000880004048080214a0010080200e08000910040c1008a018000100000205c0100a040441000905008410020898021489800319000c88020a10830080044000708000000800000000108123008042c180004100001004002600044804880041418000800a41a1008a09804c02240103c404440400104000164004000401060011000080200c20001850c001100000124002000000882010000012008404400002610200c0084001000080004000000000064140308110080700420027008120883000010090411024008820043002000094000000000590b130040000121620082000c0c04084000010200080000c10100020000184008921c0000030002291000804200080e0040000012080c00000000004202200080280840448a60090010504024009800100400008000480111001050080040002001026000300002042500020080002000000188018010000101000024140010080204c0005000000040000401140090000904028010808002400030889906400210980000000022016000c0400c001420442600100402004241022410000000319008141440640000c8804c0009100800848040004000604000009001000180410900180000424a04181002c0100000006000020008004080004000009000440240801024ec800210a314010082000800804040400000021000002002002202004410200cc18000208009884c422c1111110210800028204007040000200000440800249010028200001104200811a5520128010000420c010044100200000048142420300000100040002cb008180000408208420142022241010000a304010040000180400040001000a0900890020055208120000001001a004403000804081400200010110020042002840200002000001820e04200010010100246000000000000414401180048200000024010000800202828c01004201a00c010a00000046802004080208018004002090842047a8010020800a000100c04000024140009a04400010000a00882800000004840000410000000402011001020001000100088080200600000633020c8102282414120422419000000008900000400340000108041012000001002088002021004880080190000808000124009024000082000000000400000810000200002200010000224008800c702a201880008d8024120800004480006001104000201d00fe11400400800581180404102100000000012404020820242200020804021820005000290002000084002208400020084041100008180844020001084c040000010000800200010200d024400a00400cc080000011100018000001004500200800000011000820201109000644000020c008411b00800c0002032002040d0050000212000002002600040000384001000406400180010010103008010040c0040002000824048020404001880010208000414a004001f000020410200000000082220208000008400012014000cc000040a00180002001002020a0068000000864032008000200822020e008000020000004403200208a00c80020813092020020410000011c60a120c102044800681800000000200141220004c44220006940040000600900a204001000104000000040082008040418010088006204620000002400000810004a00023100218040022401944000060130240400008000008044080400000000504240000c2101000311810c00780020020c000c0004092820040c00b11240081000480000810041824080120002000010640591040004a403082880202220000080010080801000002402209440400130000464005002600010400004445005000000c10220200001020080100c0004260220090410040102201004202200411408100060e1150011440808200012a00a5000180044082000b90208800011940d9020400000000112040004100000022000112600100804b0212000000000400080082000001104c0002200010028908800802040000200a520010408802220100000041004106b0cc0d4802480010000800040000040a8210037001208027c20d08d28104100a7012020042080208000088400160000100010002421040442dc0100898910488401810264a40022000108020200001000a80000120002008c0140c011008da4000020004c8200120410080180000010800480021040016081024400200016000801a51a100880186001304c006204500005800642120180000104204010800004402004080040422010021080000a004000000040204020020040000282010080001004000018000020010000800005000220010020002400180851020003844008b2200002000214005000240021403000000800410028c30180214000000048120008501000040000002180000000540010210020180802000540020210410828000082000008002016001a00000048000000004008200082024c06121c0010420040104004043000f108008005000820001000482200200000020000808808020402080401200890040c01001014000222040800000020c0420404008010011001800441022a00e20240120200240084000168002090000010200828808200040010730200081004c4760020010008800803011028020004e00000000040061104081082000214c088208000c0b0200860000000000002008a0102800040a822090080048128800200400000608008148040010488008004d00248a0e509000209f0081202138000048000400000100900200000024008464000000081800010041010032909300080062424004001008800040202000000d080000880000200209830440000002002000000408008420022000a00000000000510001000000000000001840000000053001002001002000826408088008100a020800085000080849810018020039800864802410202080000600060a410400440084820080208020000000000430000000002100080030c698000110000001044002004041408020001100a00800202000408000c010020006045012008020084100800520800400940044002000010000201142403000000400300210110010601013000002200800208020400320081210080202230015880400402208900810008200008408042046080208004431000001800002000180005a22011041001040801040000100208000400000024012000004100600a0000290080c1026800000420005012200024020006082084c0100080820101002000004810800100000000060084008214008021c1004a00100400100201022002000402802c1000080098418204000000800d120040042001440002080000c0002400001800802001004400400100018000008080200085004802251024481220840400408014812211c44404002400a2001002028115080042e08102000580440100000080000820000004081600c1800000244088010000800a13c010800c00044008a4048008830000001444002000000c10481010060000820112108088040440804821981418080014208021204102400100240a00800294513000a020001025041000001004053048008022082000c000000000000002041040611400480002100010000500802001010080000000222c788102000008000050000400200004010c00100a10120002000180504120400100c408025008000000008880000000000020001024000034000208001f100115200800000004580100180028210022269062c1a8000004119340088100010001320e001001080a04480400102000052068004090401000810200000890180200010088008f30004000040c0880280228208030481245002c010001000004490008c00000060521091104824381018000c00c010044853002803008800080618222002a0843000200880a10040020080742040025011040000480011200302200c2806000140a0220c82005844011100000080c001204000008110201100100001a400c444800040820000100004000080002a0411241b000000028001920800040020204000020084082800c051003001180010c005040920040408008400040180000003088024024000c00140010c0c48c880023210000000100086000084100a610000008c01201409100402000200030008002020034204004320005800046410860812008200200012008000010000c000401c0020810048000c208020150000866000000340408a0008036000138000244000020082802510208410400230001020108044108009608120810000028009089000084002010004800001100040a001000220010400550008005004013000009010220411000c1006011080000000a01040800e404100008020000000c00800001000336201400800081ca398010022435009c01804011080080a0018200084020800810844020080000080104c603042020000080020200040009842800080100080208a00060042524100218000001060c21801800005580010000054026005820422080005000c182800c00003002312800c080c80c0000c0000400021012090410026100042409002430218000400380002020003020200008c00562400001a0300819050400a00802203001002110400020801c00002100028101819440250020810661000000084048002000a000020000801000180980000000800400000040882080410018000400201801000800680740104010040220500418102030528004601208040108180000001110801680041000106400a000001240900440280200000001000408360410620802800c400d009002008a000d200009042400000013004000004009288800401102010010048400401400000205002000002000240080010040402001004008309828a408000210100820020040100110300c10804000020001205009a000046003040840400181000211490000304200040800400000000302004400098021c210000800011846127020200106111900980042c12008080004220420200200000851040080204210000a18244000000022805404520011040820000000400000000042981900040040090e0086044100208050102120720900441060102302048044014840c080248402a000100040020800000000040100080006400010080b0003000261c0008046a000000490021000041000000000000000480000208000040000800204a48024c0140080010004200811480084880000100902440018100400068030010000202004a11000800020e200082306000260010040843001c00000002008304001180411220040084000001011000c000004000040085800240380202441001908000000023041000800a402000008010019020800001000080004000b44002000455402a0110800006860401000080800520100020480420000125400008004c00006440a000102084200301001d080100400200c1082040026010005000420000000920400000088000080100000900000f001080404000401000001000001010000010004001408040801000504300002600820010012000010002008c0001040106082000040283081601012100100040520021000081022098304008103003021000000080204190000012218001000a0205420401200024000401040100003414000484c402080201082084800090042000120023000403900210308802400020291000004010088004402800412200400048040500010240200201000900000000a0888044440013022c09020100983582201880000018500110100401220008080020012800000a200a4000004050016020003021018080080000084000029024c81002815002100200b90450830181902008000040005000003428402c000c008000d00a008200200005402a02188b08810040898140800202502000008c408604084000c010200000081047060008002018400204002010020000012004d0641080000810001004012130400480000000000120001118201044802100004000400202a00c40102100004020286200c00041004480000004600042011000081020002004100204d00c0020a04081010028010515822802184806204088018000004002411a0011020018018048014002005100040a018401048c00002841008000102408108002000a020c0800004400620200000062400158018220121000000400000a4100030c0a000000000002000400108c02420002800040000004019a084008020050000020000108380208c080220b200000a0004880080004019118008020800000040200100028010240420040806002002280000a0012820002081100f8020204000102204040409080424c820001042800800000300810288100a00940079012080889000010800000080100080120290020000044402040400604415004010200102044000102010020a0041000000998220151088008202010601004000140181001020040005005100201a402601208020081082a830040002040000c08820009028005004800100008020210200080045428100400408002401020000000802100080000510068018028800001102000100200011134c0019004440050601c021501000c1400700006c4c20006251800020090100a8b0841002004800080000200000001824400004400200088210400001880120027080124403000bc00818422a01800688000100000454200030000040040010402880048ab04000000c0222081000818c0541220a80500010201000000880500a0030080020081000484104410000000c00050a421e208800200120201020000220008014c0206204000080404a2009400010000000080640740000180004008000604080800000124082000008202081048060326810003000b20005c2080022a10414809200880a010800002044000204604000800001040000a0688a80005003a0101240830a81031041010080004c100008a8000105008010044300110002240201003104808b0401c100820a002041000800001400501200cd082002000400302080400080a40000121100148102002e014408020001088801000008180180240020050009120004848818498519200100a400401422e08182400900010468800020081044c090008040402906c151808008222201400020008880080890008001000400882004202008a286508022800801e020000000041400248000180100201a3401500480000801066000000c3004081002800220a00010000045020028860001400080181088100890c50811102003084302000400101081d00001804611080120000ea08004041008801512002000b2a000ccd22100044002a080000200624608000020000444004000100120c0080100440200004118020720020010100024010240a10000400008002290104880020001060813060080800320060c108013608041040000044020201001020802400820950100000200200400000000001880408300504788004841000110004012008000c230004218004008045888000840602800034048060002142040008201e0080044400089080040040000800402c2100002808084004011000900180600000022880204103204412c200e90480400400081810008c00000301480020040c0000000400200080512690040812010880000d10540020a800010002a000126202380248036000d2018109084200600c000022c460000200444a0118108010008230026000602020a00000408220410044801000110491000004800040002009008200000490006400010141000c1220800860048110102000002830410000058042282000004014024008808064540800002090048000020d4000600a00800b00220920300008a20409001800010810414182602100224a00000000100100004026401401000080800081b0000001202027040040040100048828001010c11040082a0060000040486020498009000480000000884408800009018121020880048002002020000000000102084800004104000000c000091050001000c00280010040810040240040804062800048c0083010010048a003140100400120000802c00104104102080900204020014010041000010201401001020002c006000101880000080020002040020000000400002581080000d010c00200100000900020040900104008410400c000000000080804320200000001000400080c020181100580051000020081000800400802146000208240000c9940400008000200410100020021150004037100040c080030a200400400403800a000400314041010800400b10880000001f11002902004001001802401001a80086c00104400684948024a030808018004002001008c001004008012222029800000040080810010020000000802040800002008a0800120111e00500000000454041040800080082208566191000480000440008100241010008100000002200000004012211020c844800000001b420a9000080100c4022401000410010068001100022000210106640c8041102488104210208c0102800000008908064410000400000004040200080040290071000004c12000100400020000000100200000041a28020800010800081100200020c102000010200c802580a18500006240000000004c40010001040000100000008804000010000004000048000088c00001449016480444010a000000400220080204801006000044000c08200000018049081201018000a1690408000002018820c80040020040000004000420100480031001060408210021200880000203029004010400110000048041000800a00204400001900a00c400e0100000000004002005c064100010a021000002002208010000088000040000900000000206108408050480400008104010002001001cc804042200100000000000891000230228008000810421810040600600004200048800082001002800000200000000148401011110008000010340210440100008084000010000028200420088004400010018200420000020048000008800a0000100a8114000000014041100000800040200008c02040014009001412200308000180220482104200000000c09002000000100018220800c044200046200038800082804024000300c42102004100002e0440000880004a000080004000094402200230000004280006000002408611410002011100100824006b800016200b0002000002c00248000000040108102000008830514000000002005040600c00800e1084402600100380000c100108112800dc31040008c0480800000009184101200000002440101000000c4005000140090244010410004000010000c000000032008188488004000000000488020c2000060000010000005000202000c0b08c41142403820c0b14810822000462006180000480400002080008010400c000114500011824804001093102180000200800410044002101100102001400121002408000c002000410a0401200000200240803080a800510001002e040002010200020342010000104018018880032488025000102040b0425840400805408a0008000080150090106200104000a0051080510404808b0202000000821401001848004410000188fa200052608800400400043008c400010001400000000440000008000451011888026892208050700080008001000008108008200a0060800049018400443080a02201081019000100002090181430000000408008600902a010200f000020080005022402228000000008004c00000010025000200010000921080000840002002111080000c00000861004000300018600200010000040080088004400120a000048220001025200c0248140491004000042000c000402024200a000002400010a800408a620000000000010802004100008112808040808100500100004000140c803f10000801820802241170208012008022080040081200099044140000200004000a08000000000806c30001400a1000409088820042000040a10001520200c300480040013848082084101108020d00020441105100400080000040024021108074048400301140200200101a80c8001000c0001000046800208800281080008540400880a200a00710024420025008044110400440008002001300980120100020150608110801004042000584008400840290800021040014100004a00a21000020220080009b80000200020008c88024092200002200822804800098000103204001804040000c000022a03480460006024b10124820840092100100a840012080404328002c901208030410004900401080001010048016800001042000804608000880440120040048040a000b8204080802600004000208091008048030040009002000001100110000800022860588010203218090401800840080080410000208c0086002204804b06084020b0a0400000000030080201080004c00006202000081001100041130401246045000490204408080090800800000081004000015020008862420080202040400300080040040110401200121a00080140020804000058130004030000208c0400218000800000021842822008001802300cd00212400600880044302000100100018008006000002048020490a0008000008206c4800010000190014002000002042001905000048050000000000002089000800800009004500080100030008000a00004101c00413000300004001d000000a4000026001000044000a08210000001082220808006000000840000000218102040020064010400902004080a09102c8083004005008000400200a400000118400018801081202800088200000268030044402001e16221400680090000480c0041410000900100280a4004403400000d002088a00000808200a004000000101124880000204008202000802610940880001482900503402000000400204200000001020800c0880008000400800001a004000010c20002400480040800000020018000020034018090110402001100a00000000004088048a02044084004086002200240501060900100a0001881005882000000024101000820003100440100080100e800100301a0084041010405000000200421100400142020008408000010010008000002400004008070220030198016000110019400830808080840016000010058428002080149480000200a004800020280400800002200200008000400a0000080442000018009c04020000808401000000000010000120000000040010010808800006022042810000102008802440802001100004081001120800010000200001000034080000021800a0000000f0052028304000800020008021402020049010a0070106100080004010000400208002048100000400008008480406084000208004001000000004020200000004020400002004882882008100808200000010080200002402048004100010201c200488004c0808008104429000210000000300000200200001012000214080041000004c01020401000354000000260124080860000223201106000020c0202000140040620a80c800802c8080008008050008000003000200008b30480020820000000001000043c0030121090405204020008000000400404000400001000170c580002022221980040080081106004120084202c00004000100018302162088845805800000000c005000600004e00050020040200210080210e54801222800aa0800010100400120054010400004000008000108400004300104202062092c000108432000018240c0200200200000060003100008480010402800800011000000000000000800020820080400a00400290200010441044000800000104c201621080008001200900000280000c045080001084030a0002400084310400640010082c0100041000200002a580a008803a41212143020800018000042c01040802012100004004000410000000000822198000008400000007001404100410204000000002000819001008000010220004800004000108252041104000082800000140000100000235000000000002000005202808220088000400370080020040100000040800102140200800649110c0008000401040500004000918120000000404010908620010100000404600220800080201046000408004a000008a200815400408000882011515004102c82b0004800024000200984040c082011224104050310108082043011444810000800009180080404190260c84002108200100000200409020502020001100088000000210000800002800900000080320120400813020002580008102800c8880a10000011009052840044044180640040011040000010002100448010488130c001001010300800241822058220010860000004800400500040100004b004801610401000000100000100088000c002100200001e20001000000320c0100000000000008d00000000a000001200480082041000140d000010210008000100080800041000601001010000400000082800086088e002004100008002600c061501020448000040048182008222040130008006000000402882080420492002404004001260006213800400101006908e90100001040450000021011100000011020820002028110100018004000022e00002088008020800004000000009044004401000020012a0c000a4108010013080000400841040000488430028420081000098040040200000100840046000000011000024001100202004000500200800000000090000014009000008c0180082309500424180001820840008100b10482c200021040100000090001000300001048044c010010003000c006803c028a20800201008000402000180224b004618816040463804000c0000450000000000408050a9464c00080000000c401000000101c51040020080081004010000000000002801704400000d000000500018200411000040008080004002000821880000201004928008004040000007050000900900e00500092040083c029008081018110000008000c02400031000016483280900754c1812a0030000030090084081004400a0000000002100010004080800010080000200003000420840010081000002c402c016400000201000100002000004d545040003243000100024510128081002000011080002010008f040068a8280088880208610008210071041001000482640004094000320080104a01000c10000010040183000003000004e20621004842a88c002000003081200188120000000000001004000a0400c014c0a0008142d210002000a09882000081500080001260c090880042010c011410000080012080128830212410000000240080100020400010040442001028400a00800200000c200110000201900200000020088024002000001000b002108800100a0210202090100c101010088026c1020c002000803000a00000300214800009a15a01000000006100208400648c0300810840062400400004380100100494450800208100045100201020008202400000480000400240018000110802100ba0a00100020408000000002400048402004500800984040081000000040414005001a0160a00808840000012212004000028040000a2040003001004004e004820008801402100087800100320114400000304008040106000210908081601102001004040000c0000c080400180000a842c002001801005402240000400380020882060000000000044900001000000630c020a00090040024001024804204010083000004f240000204000200900800092004120000000028030000840001000300108000000000000800400209002230018b00400806042040340804040024022a44501020400401a2040020002400000025801200a00080001040000010420000812000000200308000800601520401024400009041000801a000032011c0300100008000004029000002000002000040040010070000118040000000080281020c40000848000008020000a08010000002400106040000400480200821000008018002004420001060c0004000800c0900816005010c00001060805001008020518808210480120020008400004461a08802062801000806500402200001410010002184011020400800480040000040222008028010881000012002141008020000062400030102000800210020400810020002000031500008000004414000004002000a0000042802008088000400041000240028080090088402c1000a8002004030000101000030200120208040125840480020200410d0080000100186008020090c0000100209908028b0001000280800660000040102049a0200410c20800100000104008004000090004040222000000818000008081082825100280000800a1012000000000000400580000482402908440002000800080860a60000060240200108200015000028180020404028000004840000b048201040020280220a00401a00920000308202a0100802463010900086000008128a000210011010100400041300200e410080000008988c2005001140000020000014102001100480008440000101404002000800208800001305080482000000018010d01001480f2408800200001840066402602400604000040090040000002004204000800020700018005440928022020000000000040000200200000040061020040a4401800430a48204080188082a00007000210802002200000404200041002040b268a4300c100008100a002200010400008000c114800000015008104240080400a02400800a40002806050114904500064000800002100508444840040000009430c010000008000211020901106460040000081008010012400001000a4410000040020011040142088a00200800020001020000102004a00401008400000200092ae01100000800003d008001010c03000a24880824009011200111443001000160001000294060022001000042800405008118a004400000800008001048000083420030000000006105000082a00c001100000002000661011800000810000000404002200020040004102200014046090802001000412004180c050000028000c018000a000000000000020000081043208089108030600010800820001204000c1000024008904014024000044080200010000c484600124831010404105000000001000820304100024100088009002894010000c20050000100080042260000810080000081000000a028084081202406112030040042012c02390a20002080000e0720100020218000081480020000013200101640022080000008200240010400206800000104200401001011160c00100482c08108411028800a400010400000494000004000008020800200081106010300500201200024008480202814010008460422400000502240044810048200100000040860c08209c1051030022000142402022002020002000090008aa20008124410600c00b00801000802808000300980400010004024c8001000800800200000b280001080101010080040842008886003000201004080228001020021001210058000048041001120808028100020800064423026018008208100920088420060002c190688761248800840110040000000d08601b00011d50480019102020003108820c0001040002008204080980081c5040006001000284000182002002b000002224a00c200100121c0043000000008002200403001000002148300812000020000068008408080004400024010000c834408000000000040620318010d10444004204000040518000100281023a800000000040186204004000410000502000100000200400025021070202001008004808441001000a404000400800208102000880081200400009100102001000184480800181848088000282001080002610200804124000201188800011004006002006080484840a000100000800840812a8012000c600402090000400d0202120c0208180008d4210020104980008000453000000914001200484105400200010280084000500040100015040029880000106814104002222aa0110c000481820002d500910044000801008200030029016000000902024840100800c000923001000c800051401120000000000050814002000428105480040400000402000840040080004a40080021020810011080a01080c01004000030102040c0c804000400200480282001100544200610408000020200008884004102420800400002001000000004002200000410400044900180414000008000c410030000080846001080100000001000a00c400464022103400004000401000001012001000c03000080010041001001c00001024000000000a028400101000401080000014000018000200c4000400018000200800025012000100010010010100401024000208001005000902402200990000004402026000406440880000006080000210000482280160100018284214801441c022424004ac81ca00000001880a0014a004204402820048920803801010042100000001441c0300100000022088400000880008006e100000008a0808200b00000304020000a20800004a0408410008013490020800100410020800000022a208033901108001100038820401044082001200548000684a000002040401200a8000008002000a009102400000408800008009040000040000000020102208100000900441012208210080010000804a00801082500015020010000080400000080000008000800a6040280200000010000481000141200100008004404030039002004042002228800800008012210000005000000804c000420220840808010269100880060048800401010003500808004200000000000c6002001000c0080280080008004020000800886790200000a01330000024014840040144004000c021400000000c00a40000000004100020200040098244000000002250802c000a004030008210000000091044841214051000060000001800080001101281002850012400880000012090100000000000008804042108800400000821001200088082208000000020480348084404410008000124300001004188403b001500000c4900010000102010200080080000122101024002018208c0000080004908280c1040009214000e4002082808024a00120120020402000080004b0044108000001200000408080040026800000100040280200421060260240002004004102070444180021102088100c01100010000880020000400600319184414001802184008004008018000044011001000004018020000c00005084002003820001000810040000100141004010068008010000c8300180005014b20802850c08000000004000100000004080001000048000000000040104400600140830114061002080080800200004a00000200001052b0c0100002144014020820080020080000600080000001000050000000010000084000000000900000000000000000000003028000286000230814c02201020020040406010a0880029008000800104212c00000000c0000012088089220b10180800064002208000040003008080000014010008800a205c20001080040104190060800221110040010402000008010102020444000c1808010011840000c012000100000011208411c4242000008208800002200000880484100000884308224421000802040000000000400010014882801063001143100000d010040d00640200000020c0010030004048182400190400009a710000a040410220882002480a4008006000000000108001780004481808244010080064048000010141841020028022000004023a40020c04c0700310004024101132080012020308100c1402000080005c203010010b0042000700104000003003408040800202008900c10220e0080080806000320420420010070191098002444000010860000000018000124020400868a30003001008084000100801000242100802000840620882c0400020190a088000500a0002908a040004001a408826000010014422000420100042048000084001000871001041000022102000818001220000801412104851000003002101000010408110002828201100011109800000c001400008210030000140202124018000418106488004800054200205800008820025000000002000486012218000000080001084800100021a00010806516202101700480064400020102018902018104100c2004003018068014810401800010000280002204846808009010200002064c00802828c050021001000826240000408500454200840040048040000304a4140d00002001008001900800a208822441a4018011045200100010004102208000100c2080404048004401000201002000100b81000000130010800004000100108280700020050000d2002100810410442000088800008201115810e010000101540802580015024000000100000010000000090004c090004010004020a00100084084d48320114081002502100800000000000204000000340000008200604019400000c00000000180240000220801243006010126012034a4080008000010000001530100430100c20018640080080a300010020080040000101802020010000202482025100108248200030200001240003000508000b018000006e00030810c000100000120100090004100208100404000b00300080000000a000204604000400160041100008400080800210820004480000480080088008d002402042010004021020000320800000000000590004008c08081200cc0401001082040000220000000040220091024080100480c004002410008894400400303102040001c28030010002401141908000000214010440900700801041000e0000000010022010021401074120009100c023000000704220a00220026c0704000a120500400024223c008d00042002801c850042603000202080000010000070001a0281010820002194004800800200031e0080300000188080044011201840202004000c00200048090020004188100000000001240086c02500040914289001421820009020080000142800808002100040848820210000180004200810202100300110144000040400480003200108018200000012842014200020400008000080002020100a0620001008004ac44044800000800700000e006401205012c0408802400920c218040011004c040c0182840800251810008080042822048000400203a912208c10404021400000000040000000002010040904002880c0851088000812500200400000000004c03000000080a00004000000000108002000308000220048000440805002010810000608020c130600001442100840000190800c0806200110d008c000402488200001a94000000001040a00080900010640000040020006100200c80000a3006280226400210810830501208402100004000000000802200004440000280a00910088082840000200104009000100801401000480004100004008000082000001a401002020001180800c59100000440002000008040a22c0201a400082020000100008028240080200908089100448002008120081840120080000012029000041100082280010400040260a22001000000080002a01000410028b1040820600100800840488008080000020020802900151880000100480c212201800100866c300080021641100100002400430410000810000000000a0032084010008030811200080a8000005091020000909292000804200102600800010005141004080a1001454012a2420108240100001180088080020000000500000200045000808000a08a3484006000221e8020110224001284000802104808000402400092242220410003808000002008000080441120008410000000008880002002022000100001110040004001d0000088180000040000088060130080008080801020080080480200900a082200000020440009022023000240000240010e8020000010001980021008000100414000000000c48020040080002020100e00120003011080084400102200020426000ca084000400081012c0020000000418040000042011024001801021084822092020080104108000090840880704150a000000c00005944224402100050068000200112050c02440040000100a0011088800480080c081000102002400104400401222000426092001e808d0083211300004140000020041618000020480006000100919090c006080e00a61020001000048004001002083040d040101001080800480440000002000180038000020000100000000601000000840000004008213040808040044402000600b0010000050000c004282a8001000800000010104810050031008080000538000903410000240504400004002010200400600040000023008005000040040c00000140000012404000404000420080080000108000008000054020080000010204030c06050002101404880280111884008448001000800808020050021c02440880106040000240c008242000240980000000001107008984000124000052800254102a1404200084000083362b31000000291880480148201202100902060050020100a8c0000900000110008012402020c00c40008102c00a20000000001008203080008106100000001001842000188010804308880800404a000480280480a00110c061002c09003c302842c000008007001000280006000372040c0440100042100504000008c20890006012290008100804000208000180200080881808080120201004c4021000108480044010808000a00000000802041120000106018320620001000064a02018300c0011020001050a000000010001a10c802082008060802480186400200284100000001023003000000010101100000004200002000200010000440803002440102080c00030000000a4600100001840060220800008040022002020000000010011180614100300414000006101800d8000000080100320102060008020807008010298002130910220460c0b00004010c0151008800000002a000100c00200840d080014005000c01083000002012000045a03010108803000008001400a01032000102410404082a00160220002120080000020c2800000001240140008a810101200400344080200803064094200110000400041400484030100429c000e24020012208260002082060642880042042180004000008011060020c8108a40200601010000400003004000004008211800400000141100038102500000641482453100200b12451b000110084128008822090204010b002000040a020098240c64410208000480051780004010610e51802104008002040010000010428040120000104088018580034019028cc06103012008110a01300b0014201015401805400002441100080004110300014030005e720802020000003004024014001000c9010004002404a00083200802805042140140018074000e1d00980480808590000042000290100008200801000611040004020080000a004000020040140400010000004c0022000000004008808004030600800804040902120000020010a808010850133000001088000008a018802260008050002000b400880803020b0000100300140000108086404200060818400104408040002040241800d010811000040040403200008040000404008808002a000820019120d282000022024210c000800c300000a20004006000040420a024080200000404000c508410000760c20780080400200092000201002a00300100a4418a0000c0a0c901001000a000806494402441000209400088040e04100411800002410825040002502004a1884051006000922810400000148408080802100040200600400500400000040888c005001000800020010060040104002300100e400a0000960060003000392840601400441040101001100000280010208180200200229082004c80410002040100a00100080038271454101880801000400120820040a201400a0008082400a080042263010081c02040042102202c3000c10205400280100000c000402009111800001624010006000000001444c85209048c0c1006000108830000c900800020a884222200100800040018190010404825000800001000001004210600009000840004002000104c01000081002084040210834448061020003801001000000420000001401c00400020021105001900600220e210800c0a00002000042004081404020000110008000821402001000180100a20004000430040400000000000808004031400803000000200001520010000020004090000002001040400c000802c080a0020100480008400000610000000200100005922000000004000042124104020088002013002810102920000200200c00400200400003a40080210000e00084cc0004006000008603010412000002000208200000000000800000020000101080080840218901801402880000058024800420000800804600c00000820104000200002000004104842403000000184a5920180000002000088000004000020000000004063002088010008c428808121141201182000014200290020080000880a0001040000802000004000008040284830201c301800801624040201004112108020810020040020000040608800502068a812000942081002800200011104001401004083080004101000900100900240006009080000c004008000022048140000100008140018460080802803040001800484080000022100000004041000800200d1805280100090200018200050800009041100484400840000800020418900004001001460800004041204000018c02008044080000048008800e224000019008048200000860408200001004005011000220100001000240008050014200400008000512900900000207041100c800040b1011008c0a10000009010000017005402008000100200110600022a4094000000000818006000000d2000c220620122000000000020100040011100088000012004011040c00880002000180008000a3c000000024003080986000401000a200280240c00400001b430010410021022012008400c000400000404028100200808102220002009020504000108008000000089418a0042210048000400041049112000004000202141140c004608004100108801422002000a00000484000102400010000000060008024000401a0040a0048902c10002011114000228380908c18008001002540020780200020410000400010083804001000040000089240010811000228810400004005082000400c4000480022002812008980110000e09c2408002040a00844000002044a00010001000800008940020001218124801200808060820100100108000210000000002002120008000e0010003000000a00008a0003004084102008042401400100040010000980000000060900002806000300510300440020408008040000002000c014084027040022006204108800000114031001048303018008000409200402844021020040000010808100001800003000100400000200050000192001000201009018001c809a0040200091010000804800a54082211000005540000000800c41000810002004c0080060140c04304410810800800001200100100002204060050008003880890b004b00881880020000100020000020108020040a0a08004a801404007201108003001050022440204012000000a00400002021c0400020001220002000010c42100002020810080202106080065200063000848000041182004080000410080000c8a002400344404220b0002004800c0030000080219004000000210440000204801620820010008004c21480000082904018010012000000800c0000005a20080000090000790470010460054009300408008301120850001070114001004091a00106804001204004000224010006008800408001012c0800140000240002220100410c80411900400042040124048008822040002020000000100002022000020100128023002c00010080000211200042000180018c2800440140c000c000140040000500c0950804008180212300c10000300404080000001138000600501010060804200060101090000221084010000025000024042000408000802044010108d200c00420000180802010208208110408000000022085044408004500000018020000240804884000008000000880045982000088c08001408a2448800000002000502003040108184410120041000004010028186020e12000031a000400a01008400144082000000060420400800004105000100c0809020000000122e0b41255140000100488801802820000120000100101000022008003300002020000405a10e00000051010403020004804000082090044922500680200812080500c15092214080e0812d0540600a01001000801180300036069444001200000021002004810000004048098401214c0001600400001180002200048a2000800080282100c00000000802100418225200002040c601e00480800080300100408000b00310c090410000002593001802204000224240628880140044241000021020000ca0800004c1080290000080140012000b020a020005a041014c004040a40000008000500900202207a2113400c0803812008c0004002c04009440902408000c010200410020102c6040208800080023201000001420a0501008202800b086050410402d21c004042001600840802200000101410000024082081005081000810a40420201880288000142004008004402002a0204020006280006802020010280102200400146014064024008004a000022110085200050000404844808000890044c09030001004804488800020020400000400000006020408200410018a010201024c52406000000404040188008000180001000104000020801810039000180004014230003008a04104100800800200500000091800006015000001a8000922051700008040800006010440a8000001000080000000200410200d020408002404700000000000200104310211a009804400106001040c00240c10408001010c000411020090118000000004003830210480000106000160c1002080003d8200b00001084002880420410010011104580040a0000009020d4208890024402821007004822010000c00800828101040000081210010200044400901004082448290108000458810040002005002088900008a20000202480004200404011080000004000250a2000802280206000000000a0800005140024c02818040200400a43000200000230214020040000004004180084200018008040024040000004440010200040080800001100400010000011a02605402544120410800004010c90000008400011000802301141040320000210104150400088001800000000a208000000200080400000010102804148900010510004402060081101a42401120000806011002006026800200200248004208090260000204024000020004e00180204000308011a0008000004204c00401000004a4c208100600922c401108832021800000008040500004101082880003816000000000106080220a0024010018800880002200504206608084000088442004388a8120000100880080280004490010801500010080080010002000000010023011802000200000210042000032040120000010000820010123108100008040008000084264000000805044400000000080c010009024882081002200012008000001008442802000820d8004480382080102400000900584200008100810200140012048000003020004440422218c00800001880b02000205002240000083448140008000404006080900002c80801008000381030000080000a062000010104020011100020000002ec0200400208050000200020001809400200000001400000d10088282064140000000024020c0000008248008004000001000100120000c18000021580004000018611020010080805a410100400080c4440090400083000021001004000001a20790040000128110080010443c06020000000104000c080410720010000080020008080022c38020084102280000008000200a01010040822084000210004004200800040024020111008004200000c0480208004008800000400041100100004200010002101020022080600a106015101402208100800848601140040000048000011600006000024210088000010800011004008048100a2201042080000c0202000e8000044003010809000100001180800000401000008024200812301440010400004842880200020408025200800000000500848950c0040004000014000100818900800840400b004200c0640010002800c8060094009820180202000101008101002271820224000054c22000a010c00020000800801004040000002240401004900402800089010400710012642900808340440010450004830104001042000080810500000040010024022424100608804001810848004020ac2020010861004008000080200000180020040120000840010010000a0015000000214891115011501000008882000000000820070546010024031000014004403b40080002830040800000046400300004202011000c1040000002014010000420008248c81404300104000100800400440348012200380000128000200100060026440058401b06000800c800201004024002000000c80c8000000321000104000000180088000000350e48200080020010100010304030048020811200000841008801200000011002100044000020091800c000000002885000002406004a240080010100500001001200000400202001008ca00000080120c241050010002c0000304148030220101c800200102994000040a010104280000804491800a000001002400402408001000100c1000301080001020020006088404408100808009044008007000b23400000100000006800009004000080081308400400010003000000600050000800200400000018052200000000060022000000000202000008180040108084408000500008040420030000120040600810805881021803342000a25800040002042000001024000b44020018000e020406801000004001100000010800092000080264022240000280001409002002c22014000108038011850007025004200010a01080014400000818000806048002880004000900100600900040d4045008000200600000c6080000000000800080445280010000004c1000c21200008b1001020002192a002200002010200000000040128010a00800220000024842021001014400000238008010601800106004089100040680200306108000040120a78200043100821801800c002001100a2041244012001c800009024200004080a20c091005100029221804044011004000a0e0000021000000000001000a4510040200800404004002000009001a0024000000000c10210000005403440400d400242001050001028088040c0220601020080100040200380008440800a0004008
private def highMask : ℕ := 0xfffffffffffffffffffffeffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffbfeffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7feffffffffffffffffffdf7bdfffffffffffffffffffffffdfffffffffffffffffff7fffffffffffefffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffff7fffffffffffffffffffffff7ffffdfffffffffdfffffff7fffffffffffffffffffffffffffffffffffff7efffffffffffffffffffdfffdfffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7efffffffffffffffffffffffffffffdf7fffffbffffffffffffffdffffffffffffbffffffffffffffffffffffffffefffffffdfffffffffff7fffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7ffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffefdffffffffffffffffffffffffeffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffff7bfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffff7fffffffffdffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffff7ffffdffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffefbfffdffffffffffffffefff7fffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffbfffffffffffffbffffffffffffffefff7ffffffffffffffffe7ffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffffff7fffffffffffffffff7ffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffdfffffffffefffffffffff7bfffdfffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffdffffff7fffffff7fffffffffffffffffffffffdf7ffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffdfffffffff7ffffffbffffffffffff7fffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffdeedfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffdfffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffeffffffffffefffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffdffffffffffffffffdffffffffffffffffffffffbffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffbfffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffdfffffffffbffffffffffffff7ffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffefffffffffdffffffffffffffffff7ffffffffffffff7fffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffff7ffffffefffffffffeffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffdfff7fffffffffffffffffdffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffff7ffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdffffffffffbffffffffffffbfffffdfffbff7fffffffffffffffffffffffffffdfffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffbffbffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffeffffffffffffdffffffffffffdfffffffff7fffffffffffffff7ffffffffffffffffffdffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffff77fffffffffffffffffffffffffffffffffffffbffffffafffff7ffffffffffffffff7fffffffffbfffffffdfffffffffffffffffffffffdfffffffffffffffffffbffbffffffffffffffeffffffffffffffffffffffffffffdfffffffffffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffdfffdfffffffffffffff7ff7fffffffffffffeffffffffffffffffffffff7fdffffffffffffffffcffffffffffffff7fdfffffffffffffffdfbfffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffff7ff7fffffffffbfffffffffffdfffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffdfffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffff5fffffffffffffffbf7ffffffffffffffffffff7ffffffffffffffffffffffbffffffffefffffdfffffffffffffffffffffffffffffffffffffffbfffffffff7ffffefffffffffffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffff7fefffffffffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffeffffffffffffffffffbffefdf7fffffffffffffefffffffffffffffffffbfffdfffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffff7ffffffffffffffdf7ffffffffffff7fffffffffffffffffffffffffffffffffbffffffddfff7ffffffffbffffffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffdfffff7fffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffbffffffffdffffffffffffffffdffffffffffffff7fffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdefffffffffefffffffffdfffffffffffffbffff7bffffffffffffffffffffffffffffffffffd7ffffff7fffffffbfffffffffffffefffff7ffffffffffffffffffffff7fffffffffffffff7fffffbffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffdffff7fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffffffffffffff7fffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffefffff7fffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffdfffffffffffffffbfffffffffffffffffbfffffdfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbffbffffffffffffffffffffffcfffffffffbfffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffeffffffffffffffffffff7effffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffdbffffffffffff3fffffffffbffffffffefffffdffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffffffff7fffffffffffffffefffd7fffffffffffffdfffeffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fffffffffffffffbeffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffeffffbffffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffbfffdfffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7feffbfffffdfffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffbffbfffffffffbfffffffffffffffffffffffffffbffeffffffdffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffefffeffffffeffffffffbfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeffffffffbfffffffffffffffffffffffbffffffffffffff7fffffffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffeffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7ffffdffffffffffffffffffffffffffffffffffffffffffffefff7ffffffffdfffffffffffffff7fffbffffffffffffffffbfffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffcffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7ffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7fffffffffffffbffffffbfffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7fffff7ffffffffff7ffffeffffffffffffffffffffff7ffffffffffffffdfffffffffdfffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffeffffffffffffffffffffffefffefffffffffffffffffffffffffff7ffffbffffffffffffffffffffffffffffffdfffffffffffffffbffffffdffffffffffffffffffffffffffffff7f7ffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffefffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffff7ffbffffffffff7fffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffefbfffffffffffffffffffffdfffffffffdffdfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffdfffffbffffffbffdffffffffffffffff3fffffffffffffffffffffbfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbfefdffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffefff7ffffffffffffffff7effffffdfffffffffffffffffffbffffffefffffffffffffffbfffffffdfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffefffffff7fbfffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffdff7ffffff7ffbffffffbfffbfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbffdff7ffdfffffdffffffff7dfffffdfffeffffffffffffffffff7fffffffffffffbfebffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffbffffff7ffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffffffffffffffffffffffbffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffdfffffbfffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffefffffffffffefffffffffffffffffffffffffffbffffffdfffffffffffffffffffffeffffffffeffefffffffffffffffffffff7fffffffdffffffffffff7f7fffffffffffffffffffffffffffffffffffff7ffff5fffffbffffa7fffffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffdfffffffffff77fffffffffdfffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffbfffffffffffffffdffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffeffff7ffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffffdfeffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffefffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffcfffff7ffffff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfeffffffffffffefffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffefbffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffefffffffffffffffffffffffffbff7ffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff9ffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbefffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff3fffffffffffffffffffffffffefffffffffffffffffddfffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbffffffbffbffffffffffffffbffffffffffffffffffffffffffffffffdfffdffffffffffffffffffffffffffffffdffffffefbfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffdffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdfff7fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffdfffffdffffffffffffffffffffdffffffffffffffffffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffefffff7ffffdfffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffbfffdfffffffffffffffffffffffffffff7ffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffbffffffffffff7fffffffeffffffffffffffffdfffeffffffffffffffffefffffffffffffffff7ffffffffffffffffffdf7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7fffdffefffefffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffffffdffffffffffffffffffffefffffeffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffffffffffffefbffffffffffffffffffffffffbfffffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffefffffffffffffbffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffdfffffffffeffffffffffbffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffefdffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7fffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffbfffffffffffffffffffffffbffffdffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffffffafffff7ffffffffffffffffffffffffffffffffffffffbffffffefffffffffffffffffffff7ffffe7fff7fffffffffffffffffffffffffffffffdffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbffffffffffffffffffffffffffffffb7fdfffffffffffffffffffffffffffffffeffffffffffffffffffbbffffffffbfff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffbfffeffefffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffdfffffffffffbfffffffffffffbff7ffffffffffdfffffbffeffffffffeffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffeffffffdfffffdffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffdffefffffbfffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffffffffdffffffffffffdeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdffffffffffffffbfffffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffdffffffffffeffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffff7fffffeffffffffffffffffffffffffffffffffffffffffffffeffffbffffffffffffffffffffff7fffffffffffffffffe7fffffffffffffffffffffffffffffffff7ffffbff7ffffffffffff7fefffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefefffffffffffffffffffffffbffffffffff9ffffffffffffffffffffffffffffffffffffffffffefff7ffffffffffffffffbfffffffff7ff7ffffffffffffbfffffffffffffffffff7fdffffffffffffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffbf7ffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffdfffffffffeffeffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffdffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffafffffffffffffffffffeffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffffff3ff7fffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdffffffffffffff7bfffffffffeffffffffffffffffffffffffffffffffffffffffffffbffefffffffffffffff7dfffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfffffffbfffffffffffffffffffffffffbfffffffffffffffffdffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffebfffffffffdfffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffdfffffbfffffffffffffffffffffffffffbfffffff7fffffffffffffffff7ffffeffffffffffffffffffdffbffffff7ffffffffffffffffffffffffffffffffffffffffbffffffdffbffffffffffefffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffbfffffffffffffffffffffffffffffffffbf7fdfffeffffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bfffffffffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffbfffdfffff9fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffdffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffeffffffffffefffffffffdffffffffffffffffffffffffeffffffeffffffffffffffffffbfffffffffffffffff7fffffffffffffdfffefffffffffffffffffffffffffffffffffffbfe7ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffffffffffdffffffffffffffffffffffefffffffffffffffffffffffffffff7ffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffeffffffffffffffffeffff7ffffffffffffffffffdffeffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffeffffffffffffdffffffffffffbffffffffffffffffbfffffffffffffffffffffbfffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffefffbff7fffffffffffffffffffffffffffffffffffffffffffeffffbfffff7ffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffff7fffffefffffffffffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffefffffffffffffffffffffdfffffffffffffffffffffffffffffffffeffffffffffffffffdfffe7fffffffffffffffffffffffffff7fffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbefffffeffffffffbbfffffffffffffdffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffdfffffffffdffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffddfffffffffffffffffffffffffffffffffffffffbffffffffffdfffffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffffbfffffffffff7f7ffffffffffffffffff7fffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdfffbffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffdfbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffbffffff7ffffff7fdffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffffbffffffffffffffff7ffbffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeefffffffffffffffffffffffffbffffffffdfffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdfffffffffffdfffffffffffffffffffffffdffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffff7ffffffffffffffff3ffffffffffffffffffffffffffffffff7ffffffffffff77ffffffffffffffffffff7fffbffffffdffffffffffbfffffffffffffffffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffbfffffffffffffffffffffdffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffd7ffffffffffffffffffffffffffffff7fffffffffffbffffffffffefdffffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffbffffbffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffefffffffff7fffffffffffffffffffffeffffffffff7fffffffffffffffffffbffffffffcfffffffffbfffffffffffffffffffffffffbfffffffffbfdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffffffefeffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdbffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffff7ffffffeffffffffffffffffffffffeffffff7feffffffffffffffffffffffffffffffffffffffffffffffffdffffffffefffffffffffffffffffffff6fffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffbfffffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffdfffffffffffffffefffffffffffffffffffffffffffffffffffffeeffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffffffffffeffffeffffbffdfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbffffffefffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffdffffffffffefffffffffffffffbfffffffeffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffdfffffffbfffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffefffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffdffbffdffffffffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffefdfffffffffffffffffffffffdf7ffffff7ffffffffffffffff7fffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffeffffffffffffffffffffdffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffdffffffffffdffffffffffffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffbfeffffffedffffffffffffffffffffffff7fffffffffffffffffffffffbfffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7fffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdfffdffffffffffdffffefffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffff7feffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffbffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffeffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffebffffffffffffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffffffbffffffffffffffffffdfff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff3fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffdffffffffffefffffffff7ffffffffffffbffffffffffffffeffffffffffffffffffffffffffffefffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedfffffffffffffffffffffffffffffffffffff7fffffefffffffffeffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbcffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffff7fffffffffdffffffffffffffffffffffffffdfffffbffffffffffffffffdffffffffffffffffffffffffffdeffffffffffffff7fffffffffffffffffffff7ffffffeffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffdfffffbfffffffffffffffffffffffffbffeffffffdfffeffffffffffff7fffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffefffeffffffffffffffffffffffffffffffffffffeffff7fffffffffff7ffffffffffffffffffffffffffbffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff77ffbffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7effffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffdfffffffffffffefffffffffffffffffffdfbffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffdffffffffbbfffffdfffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffff7ff7fffffffffffffffffffffffffffffffffffffffffffffffbfeffff7ffffffffffffffffefffffffff7ffffffffffffffffffffffffffbfffffefffffffffffffffffffefffffffffffffffeffffffffffffdfffffffbfdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffffffffffffffdffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffff7ffffffffffffffffffefffffffffdffffffffffffffffffffffffffb7fffffffffffffffffffffbfefffffffffffffffffffffffffffefffffdffffffffffffffffffffffefffffffbffffffffffbfffffffffffffffffffbffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffb7dffffffffffffffffffffffffffffffffffffeffffffbffffffffffffffffffffffffffffffffeffffff7fffffffffffbfffffbffffffffffffffffffeffffffffff7fffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffefffffeffffffffffdfffffffffffffffffffffefdfffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffbfffffffffffffffffffeffffffdfffffffffffffbfffffffffff7ffffffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffeffffffffffffffe9fffffffffffffffffffffffdefffffffffdfffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffffffffffffffefff7fffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffcffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffeffffffffffffffffdfffffffffffffbfffffffffffeffff7ffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffff7ffffff7ffffffffffffffffffffffffffffffff7ffffffffdffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffff777ffbffffffffffffffefffffbfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffefffffdffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffdfffffbffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7ffffffffffff7ffff7fffffffffffffffffffffffffff7ffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffeffff7ffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdf7feffffffbfffffffffffffffdfefffffffffffffffffffeffffffffffffff7fffffffffffffffffefffbffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffefffffffffffffeffffefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefffffffffeffffffffffff7fffffffffffffffffffffffffffffffffbfffeffffffffffffffffffffff7fffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdfffdffffbfffffffffffffbffffffffffffffffffffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffdffffffffffffffefffffffffff7ffffffdffffffffffffffffff7fffffffffffffffffffffffeffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7fffffffffbffffff7fffffffbff7ffffffffffffffffffffffffff7ffbfffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffdfffffffffcffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffb9ffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbfffffffffffffffbffffffffefffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffbfffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffffffffffffffffffffffffffdff7fffffffffffffffffdfffffffffffffffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff3ffffffbfffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7fffffffffbffffffffffffffff7ffbfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffbfff7fffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffff7ffffff7fffffffffffffffbfffffffffffffffbffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffefffffffffffffdffffffffffffffefbfffffbffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbefffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffdfffefff7ffffffffffffffbbffffffffbffbfefbffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdfffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffefffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffbfffffffffffffffffd7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffddfffffffffffffffffffffffdfffffffffffffeffffeffffffffbbffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffefffffffffffeffffffefffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffefffffffffffeffffefffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffdffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffbfffffefffffffffffffffffffbfefffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffefffffffbfffffffbfffffffffffefffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffbfeffffffffffffffffffffdffffffffffffefdffffffffffdfbfffbffffffffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffeffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffdfffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffeffffffffffffffffffffffeffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbffffff7fffffffffffffffffffffdffffffffffffffffffffffbeffdfffffffffffffffffffffffffbfffffffffffffffffffffffdfffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffeffbfffffffffffffffffffffffffffffffffefffff7fffbffffffffffffffffffffffffffffffefffffffffffffff7ffdfffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffbfbfffffffffffffffffefffffffffffffffffffffffffefffffffffefffffffffffffffffff7fffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffbfffffffffffffffdfffffffffffffffeffffffffbff7ffffffffffffffffffffffffffffffffffffffbfffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffffffffffffffeffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdfbffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffbdfffffdffffffefffffffffffffffffb7ffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdffffffffffffbfffffffff7fffffffffffffffffffffeffffffffffffffbfefffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdfffffffffffffffdffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffffffffffffeffffffffbffffffff7fffffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffff7ffffffffffffbfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffff9ffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbff9ffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7ffffffdfffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdfffffedffffffffffffbffffffffffffffffffffffffffffeffffffffffffffff7fffffffff7ffffffffffffffeffffffffffffffff7fffffffffffffffffffbffffffffffffffffffff9fff7fffffdfffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffdffcfffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffeffffffffffffffffdfffffffffffffffffeffffffffffffffffbfffffffeffffffffffffffffffffffffffffffeffffffffffffbfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfefeeffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffff5fffffffffffffffffffffffff7fffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbffbfffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffffffffffff7ffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdfffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffefffdffffffffff7fffffffdbfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffffefffffdfffffeffffffdfbffffffffffbfeffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdfffff7fffffffffffffffffffffff7ffffffffdfff7fffffffdffeffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffe7ffffffffffffffffffffffffffffff7fffff7fffbfffffffff7bffffffffffffffffffffffffffffffffffdfefffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffbffffffffffffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffffefffffeffff7ffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffefffffffffdfffffffffffffffffffffffffbfffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffdffffffffdfffffffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffeffffffffffbfffffffffffffffffffffffffffffffffffffffffffffdffbe7ffffffffffffffffffffffffffff7ffffffffffeffffeffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffffffffffffffffffffffaffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffbffbfffffffffefffffffffffffdfffffffffffbffffffffffffffffffffffffffffffffdffdfffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffffffffbfffffffffbffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffeffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffbfffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbffff7ffffffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffff7fffffffffffffffffffffffffffeffffffffffffffffffffffbffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffdfdfffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffffffffffffdfffffffffffbfffffff7fffffffffffffffffffffffffffffffffffffffffffbffdffffffffbfffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffbfdfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffefffffffffdfdfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffeffffff7fffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffffffffffeffff7fffffffff7fffbffffffffffffffffffffffffffffffdfffdfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdfffffbfffffffffffffffffffffffffefffffffffbffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffef7fffffffcffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffbfffbffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffbffffffffffffffffffffffffbfffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffff7fffffffffffffffffffffbffffffffffffffffbffffffffffeffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffe7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffff7fffffffffffffffbffffffffffbffffff7fffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffdfffffffffdfffbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffff7ffffffffffffffffffdfffffffffeffff7ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffe7feffffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffbfffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffdfffffffffffffbffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffff7fefffffffffffffffffffefffffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffff7fffffffffffdffeffff7fffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffdfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffffffdbfffffffffbfffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff9fffffff7ffdffffffffffffffffff7fffff7feffffffefffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdefffffffffffdfffffffffbffffffffffffffffbffffffffffffffffffffffffff7fffffffffffffff7f7ffffffffffffffffeff9ffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffff7fffffeffffffffffffefffffffffffffffffffffffdffeffffffffffffffffffffffffffffffefffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffffffffffff7bfffffffffffffffffffffffeffffffdffffffffffffffffffbffffff7fffffffff7ff5fffffefffffffffffffffffffffefffffffffffffffffffffeffffdfffffffefffffffffffffff7ffffeffffffdfffffffffffffffffffffbfffffffff7fffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfffffffdfffffffffffffffffffffffefffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7fffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffeffffffffffffffff7ff7ffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffbfffffffffffbff7fffffffffffffffffffffeffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdfefffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbff7ffffffffffdf7fffffffffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffefffffdfffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffff7ffffbfffffffffffffffbfffffb7ffffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffdbfffffffffffffffbfffffffffffeffffbfffffffffffffffffffffffdffffffffffffffefffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffeffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffff7fffffffdffffffffffffffffffffeffffffffffffffffeddffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbffefffffffffff7fffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbfffdffffefffffdfffffffffffffffffffff7ffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffff7fffffffefffffff7fdffbfffff7ffffefffffffffffffffffffffffeffffffffffffffff7ffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffdffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffffffeffffffffffffffffffffffffefffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffffffefffbfffffefffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffff7fffffffff7ffffdffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffdfffdfffffffffffffefffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffdfffeffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff7ffffbfffffffffffffffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffffffdffffffafffffffffffffffffffffffeffffffffffffffffefffffeffffffffff7ffffffffffffefffffffffbffffffffffffffffffffffffffffffffffdfffffffffeffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffbffffdffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff77fffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffdfffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7feffffffffffffffbfffffffffbfffffffffffffffffffefdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7ffbfffffffffffff7ffffffffffff7fffffeffffffffff7ffffffffbfdfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffff7ffdfffffffffffffffffffffffffffbfffffffffffdffffffffffff7ffffffffffffffffffffffffffbffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffdffffffffffefff7ffffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffefffffffffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffefffffbffffffffffffffefffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffffdffffffffffff7ffffffffffffffffffffffbffffff7fffffffffffefffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffff7fffffffffffffffffffdfffff7fffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffef7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffffffffffffffffffdffffffffffffbfffffffffdffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7ffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffdfffffffffffffefffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffb7ffffffffffefffffff7fffffffefffffffffffffff7ffffbfffffffffffffeffffffffffffffffffffffffffffdffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffff7bdffffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff3ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbff7ff7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffeffff7ffffffffffffffffffffffbffffffffffffffefffffff7fffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbffffffffffffffffffffffffffffff7fffdfffffffffdfffffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffbfff7fffffffff7ffffff7ffffffffffeffffffffffefffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffff7f9ffffffffffefffffeff7ffffffffffff7fffffffffff5fff7ffffffffffffffffffffffffffffffd7fffffffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffbffffffffffdfbffffffffffffffffffeffffffffffeffffffffffffffffffdfff7fdffffffbffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffbffffffff7ffeffffffffffffffffffffffffffffeffffffffffefdfffffdfffffff7ffffbfffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffff5fffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffddffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7fffffffffffffffffdfffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffff7fbfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffeffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7edfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffdffeffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffeffffbffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffeffffffffffeffffffffbf7ffffffffffffffffffffffeffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffffffffdffffffdfffffffffffffffdfffffffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffdfefffbfffffffffffff7fffbf7fffffffffffffffeffffffbfffffeffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffff7ffffffffffdffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbff7fffbfffffffffffffffffffffffffffffffdfffffffffefffffffffffffffffffffffffbffffff7fbfffffffffffff7feffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffbfdffffffffffffffffffffffffffffffbffffdfffffffffffffeffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffef7ffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffbfffffffefffffffffffffffffffff7ffffffddfffffffffeffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffdfffeffffffffffffffffefbffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffddfeffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffeffffffdfffffffffffdffffff9fffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdffffffffffeffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffefffffffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffff9fffffffffffffffffffeffffffffffffffffffffffffffefff9fffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffeffffffdffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffdfffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffbffffbffffffffffffff7ffffffffffffffffffffffffffffffff7ffffffffffffffffffffdfffffffffffffdffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffdffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffff7fdffffffffffffffdffffffefffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffffffffffefffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffefffffbfffffeffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfefeffffffff7ffffffffffffffffffffffffffffffffffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffff7ffffffffffffeffe7ffffffffdfefffffffffffffdbffffffdfffffbffffffffffff7ffffffffffeffffffffffffffffffffffffffffffbfffffffefff7fffffffffffffffbfffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffefffffffffffefffffffffffffffffffffffffffffffffffffffffff7dffffffffffffbbfffffffffff7fffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffeffffffffefffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffffffeffffbfffffffffffffffffffffffeffff7fcffffffdffbffffffffffffffffffffffffffffffeffffdfffffffffffeffffffffffffffffffffffdfffffdfffffffffffffffffbfffffffffffffffffffffffffffdfffeffffeffffffffffffffffffffffffdfffffffffff7ffffff7fffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffeffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffffff7fffffffff7ffffffffffffffbffffffffffdfffffffffffffffbffffffff7fffffffffffff7fffffffffffffffffffffffffffffffffffeffffefffffffffffffffffffffefffffff7ffffeffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffefffffffffffffffffffbfffffffffffffdffffffffffffbfffffffffffffffffffbffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffff7f7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffeffffffffffffffff9ffffffdfffff9fffffbffffffffffbffdfffdffffffffffffffffffffff7fffd7ffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffeffffffffffffffffefffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffeffffffffffffffffefffffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffbfeffff7fffdffffffffffffffffffffeffffffffffffff7ffffffffffffffffffdfffffffffdfffffffffffffffffefbfffffffeffffffffffbffffffffff3fffff7ffffffffffffffffff7ffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fff7feffffffffff7fffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffbfdffffffffffffeffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffdffffffffffffffffffffffffffffffffffffffff7fdffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffff7fffffffffffefff7ffffffffffffffffffffffffffffffffffffffbfffffbffffffffffffffffffffffffffffff7ffbfffdffffffffffffffffffff7fffffffffffefff7ffffffffffffffffffffffffffffffdffffffbfffcfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffefffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffffffffffffeffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7bfffffffffffffffffffbffffffffffffffffffffffffffffefbffffffbffffffffffff7fffffffffff7fffffffffffffffffffffffffffffdfffffffbfffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffbffffffffffffffffffffffffefff7ffffffffffffffff7fffffffffffffffffffffbfffffffffffffffffffeffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff3ffffffffffdffffffffffffffffffffffffffffffdffffbffff6fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefffffffffe7fffffffffffffffffffffffffffffffb7fffffffffbffdffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffbfff9fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffeffffffffffffffdfffffffffffffeefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdfffeffffffdfffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffeffffffffffffffffff7ffffffffffffffffffefffffffffffcff7ffffffffffffffffffffffffffff7fffffffffffffbfbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbf7ffffffffffffffffffffffffeffff7cffffffffffffffffffffffddfffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffbffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffeff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbffffbfffffffffffffefdffffffffffffffffffffffefeffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffff7ffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffeffbfffffdfffffffffffffffffdfffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffeffffeffffffeffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffffbffffffffffffffffffff7ffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7fff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffffdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff9ffffffffffffffffffffffffffdffffffffbffffffffffffffffffffbffffffff7ffffffffbfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffffffffffbfffffffefffffffffffffffffffffbfffffffdffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffeffffffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfff6ffbfffffffffffffffffffefffefffffbfffffffffbfffffffdfffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffbffffffffffefffffffdfff7fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffbffeffffffffffefffffdfffffffffffffffffffdffffffffffffffffffffffffffffffefff7ffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7fffffffffffffffffefffffffffffffffefffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbf7fffffffffffffffb7fffffffffffffffffffffffffffffdffffffffffffffffffffffeffffffff7ffffffeffffeeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffeffffdffffffbfffffffffffffffbfffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffefffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffff7ffffffffffbffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffeffffffffffffffffff9fffffffffffffffffff7efffffbffffffffffffffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffdffffffffffffffffffffffdffffffffff7fffffffffffffffffffffffffffbffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffffffffffffffbfffffffffffffdffffffffffffffffdfffffffffffffbffffffff5ffffffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffffbffffffffffffffffffffffbfffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbfffffffffffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffeffffffffffffffffffffffffff7fffffffffffffffefffffffffffffffffffffdfffffffffffdffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffdfffbfffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffefffffffffffffffffffffffffffffffffffffffffffffffff7fffefffffffffffff7fffffeffffffefffffffffffffbfdeff5fffff7fffffffffffffffbfff7ffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffffbffffffffffdffff7fff5fffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffbffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffffffffffffffff7fffbfffffdffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffffffffdffffffffffffffffffffffffff7ffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffeffffbfffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffdffffbffffffffffffffeffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffdff7ffffefffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffff7ff7fffffffffbfffffffffffffbfffffffffffffffffffffffffffffffbffffffffffffffffff7fffbffffffffffffffedfffffffffffffffffbffffffffffffffffdfffdffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffbfffbffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffeffffffffffffbfffff7ffffffffffffffffffffbfffffffffff7bfffffffff7ffffffffffffffffffffffffffffffffefffffefffffeffffffffffffffb7ffffffffffffefff7fffffffffffffffefffffffffefffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffff7ffffeffffffefffffffffcfffffffffbffffffefffffbfffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfefffffffffffdfffffffffffffffffdffffffffffffdffffffffffffffffffffffbfffff6fff9fffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffdfffffffffffffffeffffffffeffffffdffffffffffffffffffffffeffffffeffffffffffffffffffedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffbfffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdfffffffffffffdfffffffffffffffffffffffffffedffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffeffffffbfffffffffeffffffffffffdfffefffffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffffdffffffffffeffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffff7ffffefffefffffffffffffffeffffffffffffffffffffffffffffffe7ffffffff77fffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffff7ffffffffefffffefffffff77fffffffdffffffbfbffffffffffffffffbffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffeffbffffffffffffffffbfffffffeffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffdffffffdffeffffffffbffffffff7fbfffffffffffffff7bfffff7ffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffff7ffffffff7befffff7ffffffdffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7fffffffdfffffffffffff7fffbffffffffffffffffffffffffffffbdffffffffffffffffffffffffffffffffffffffffdfffffeffffffffff7fbffffffffffffffffffffffffff7ffffbffffffefffffff7fffffffffffffffffeffffffffffffffffffffffffffffefffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeefffffffffffffffeffffffffffffffffffff7ffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffcffbeffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffbffffffffffdfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefbffffffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffdfffbfffffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffbffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffefffeeffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffffffffbfffffffffffffffffffffffefffffffffffffffffdfffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ff7fff7ffffffffffffffffffffffffffffefffffffffffffffffffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffffffffffffefffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffbffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffdfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffff7fffff7ffefffffffffffffffffffefffffbfffdfffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffdfffffffffffbffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffff7ffffffbffbfffffffffffffeffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fff7fffffffffffffffffffffffffffff7ffffffffffffffbfffffffffbfffffffffffffffffffffffffefffbfffdffffffffffefffeffffffffffffdfffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfffffffffffffff7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff77dffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbffffffffaff7fff7fffffffffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffffffffffffffffffffffef7ffbffffffffffffffffffffbffeffffffffffffffffffffffefffffff7ffffffffffffffffff7ffffffffffffffffffffffffffeffffffffffffffffff3fffffffffffdffffffffffffff7ffffffffff7ffbfffffffff3ffffffffffffffffbfdffffffffffffffffffffffffffffff7ffffffffffdffffffffffffffffffffffffffffffffbfffffffffbfdf7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffefbfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffff7fcffffffdffffffffffffffffffffffffffffffffffffff7fffdffffeffff7fffffffffffeffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffbfffeffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffbffffffffdfffffffffffdffffffffffffffffffffefffefffffffffff7ffffffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffbffffffffffffffffdffffffffffffffffffffffffff7fffffffdfdfffffffffbddfffffffffffffffffffffffffddffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffff7f7ffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffddffffffffffffffffffffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffefff7fffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffeffffffdffffffffffff7fffffffffffff7fffffffffffffffffffbfefffffdfffffffdfffffffbfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffff7fffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdff3fffffffefffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7dfffffffffffffffffffffffffefffffffffffff7ffffffffffffffffffffbffffffffffbfffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffffff7ffffffffffffdffffffffffffffffffdffdffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffbffffffffffedfffffffffffffffffffffffffffffffffffffffffffffbfffff3ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffdfffffffffffffffbfffffffffffffdfffffffffbfffffffffdffffffefffffffffffffffdffffffdffffffffbffffbfffffffffffffffffffffffffffffffffff7fffffffff7ffffbfffffffffff7ffffffffffffffbffffffffffffffffffefff7ffffffffffffffbffffffffffeffffffffffffffffffdffffffffffffffffdfffffbfffdffdfefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffdffffffffffffffffbffffffbfdfffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffff7fffffffeffff7ffdffffffffefffffffffffffdffffffffffffff7fffffffffffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdffffffffffdfdfffffffffdffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffbffffffffffffffdffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffdfffffffffffffff7ff7ffffdffffffffffffffffffffffffffffffffffff3fffffffffbf7fffffffffffffffffffffefffffffefffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffffffdfffffffffffffffff7ffffbfffffffffffffffffffffffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffeffffffffffffffdfffffffffffffffefffffdfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffdffffffffffffffeeffeffdffffffffffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffffffffffffbfffffffffffffffffffffffffbfffffdffffffdf7fffbfffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffff7ffffffdfffffffbbfffffffffffffffffffffffffffffffffffffffefffffffffffffeffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffbfffdffffffffeffffffffffff7fffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbffffbffffffffeffffeffffffffffffffbdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffff7ffffdfffffffffffffeffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbfffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffbfffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbffbffffffffffffffff7fffffffffffffffffbfffffbfffffffffffffbfffffffffffbffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffffffffff7fffbfffffffeffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffeffffffffffffffffffffbfffffffffffffffff7ffffffffffffffffffffffffffffffffefffffefffffffffffffffffffbffffffffffffbfffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff7fffffffffffffffbfffffefffffffffffffffffffffffdfffffffffffffffffffffffffffefffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffbfffffb7feffffffbffffffffffffffffffffffffffffefffffffffffffffdffbffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffbffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffff79ffffffffffdfffffffffffffffffffffffffffffdffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffffffffffffffdffffffffeffffffffffffffdbffffffffffffffffffffdff7ffdffffffbfffffffefffffffffffffffffffbfffffff7ffffffffffffffffffcfffefffffffffffbffffffffffffffffffffffffcfffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffff7f7ffffffffffffffffffffffffffffffffbfeffffffffffeffffffffffffbff7fffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffff5dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7feffffffffffffff7fffffffff7ffffffffffffffffffffffffffffbffffffffffffff7fffffff7ffffefffffffffff7fffdfffffffffffffffffffffffffffffffffffedffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fedffffffffffffffffffbffffffffffffffffffeffffff7ffffffffffffffeffffffffffffffffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffd7fffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffbffffffffffffffffffffbffffffffffffffffdffffffffffffffffffffdfbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7fffffffffffffffffffffffffeffffffffdffffffffff7ffffffffffffffffffffffffffffffffffeffffdfffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffff7ffffffeffffffffffffbffffffffffffffffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffdff7ffffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffdffffffffff7fffffbfffffffbfffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffefffffffffffbfffefffffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffff7ffffffffffffeffffffffffefffffffffffdf7fffffffffffffffffffffffffffffffffffffdfffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffff7ffffffffdfffefffeeffffffffffffffff7ffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffff7ffffffffffffffffffffcefffffffdfffffffdffffffffffffffffefffffffffff7fff7ffffffffffffffffffeffffbfffffffdffffeffffffffffffffffffffffffffffffffffdfffffffffffffff7fffffffbffffffffffffffffffffffffffffffffffffffffbffbff7fffffffffffffffffffbffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffefffff7fdfffffffffffffffdffffffffffffff7fffffffffdffffff7ffffffffffffffff7ffff7fffffffffffffff7fffffffffffffffffb6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffbffffff7fffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffeffefffffffffffffffffffefffffffffff7fffffffffffffffff7ffffffdfffffffffffffffffeffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffdfffff7ffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffff7fffffffefffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffeffffffffffffdfffff7ffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7bfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbdfffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeeffbffdffffffdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffdfffffffffdfffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffffbdffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffff3fffffffffffffffff7ffffffffffff7fffefffffffffffffffffdfffffffffeffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffeffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffdffffffffffffffffff7fffffeffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffdfffff7ffffffffffffffffffffffffffffffffffd7fefffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffbffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffff7ff7fffbbffffffffffffffffffffdffffffffffffffffffbfffffffffffffdffffffbffffffffffffbfffffffeffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffefffffffffefffffffffffffffff7ffffffffffffffffffffffffffffffff7fffffffffdffffdfffffffffffffffffff7ffffffffffffeffffefffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdbfffdffffffffffefffffffffffffffffffffffffffffffffffffffffffbffffffeffbffdfffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffff7fff3effffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdfffffffffffffffffffffffffffdfffff7fffffffdfffeffffffffffeffffffffffffffff7fffffeffff7fffffffcfffffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffbffffffffffffffffffddffffffffffffbffffffffffff7dfffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffff77ffffffffffffffffffffffffdfffffffffffffffffffffffffffffbff7ffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffdfffffffffffbfffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffeffffffffffffffbffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffeffffeffffffffffffffffffffbfffffff7fffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdfffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffdfbfffbff7ffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffbff7ffffffffffffffffffff3bffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffeffffffffdffffbffffffffffff7fffffdffffffffffffffffffffffdff5fffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdffffffffffffffeffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffff3fffffffffffffdfffffdfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffeffffff7fffffcffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffffffffffffeffffffdffffffdffffffefffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffefffeffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdfffffffffffffffbffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffddffffffffffffffffffffffffeffeffffffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffffffffffffffffffffffbefbf7fffffffffffffffff7ffffff7fffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffeffffffffffffffffefffffdffffffffffffffffdffffffffffffdfffdffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffbffffffffffffffffffffffffff7fffffffffffeffffffffffffff7ffffffffffffffbffffffffffff7fffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7ffffffffdffffffffffbfffffffffffffffffffffffff5fffffffffffffffffffdfffffffffffffffffffffffffeffefffffffffffffffffffefffffffffffffffffffdfffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffeffffffffffffffffffff7ffffffffff7fffffffffffeffffffffffffffffffffffffffffffffbffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffefffffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fdffffffdffffffffffeffffffffffffdffffffb7bfffbfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffefffffffffff7fffffffffffffbffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7dfffffffffffffbfffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffbffffffffdffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffffffeffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffdfffffdeffffffffffffbfffffffffbffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffedfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff75ffffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffdffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7fffeffffefdfffffffffffffffffffffffffffffffffffffffffeffffffffdfffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffdbffffffffffffffedffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffdff7ffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffffffffffffbffffffffffffffffffffbffffdfefffffffffdfffff7ffffdfffffffffdfbfffffffffffffdffffeffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffdbfffffffffff3ffffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7fffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7ffff7ffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffeffffffffffffffffbfeffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbfffffff7ffffffffdffffffbffffffffffffffffffffffffffffbffffffffffbfffffffffffffffff7ffffffffffffffffefdfffffffffffffbf7fdfdfffffffff7fffffffffffffffffff7ffffffffffffffffffffbfffdffffffffffff7ffffffffffff7fffffffffffffffffffbfffffbffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffdfffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffff7ffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffdfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffefff7fffffffffff6fffffffffffffffefffbffffffffffffdffffffffffffffff7fffffffffffffffffffdffffeffeffffffeffffbffffffffffffffdfffffbfffffffffffffffffffffffffffffffffff7fffffeffdffeffffffffffffffffffffffffffffffffffffffffffffeffdfffffdffffffffffffffffffffefffffffffffffffffffbfffff7fffffffffffffdffffffffffffffffffffffffffffffdeffffffdfbfffffffffffffffffffffffffffff7fffffffdffffffffffffffefffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7fffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffdfffffffffffff7ffffffffffffffffffbff3fffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffeffffffffefbfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffff3fffffffffffffffffffffffffff9fffdfffffdffffffffefff7ffffffffffffffffffffffffefffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffefffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffffffffffffffffff7ffffe7ffffdefffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffff7fff7fffbfffeffffffffffffffffffff7fffffffffffffffffffffffffffeffffffffffffffffffefffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffeefffffdffffffffffeffffffffffffdffffffbfffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffbffffffffffdfffeffffffffffffffffffffffffffeffdffeffffffdfffffbffffffffffffbffffffffffdffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffdfffffffffffffffffffffffffffffffffffdfffff7ffffffffffff7ffffffffffbffffffffffffffffffffbfffffffffffffeffffffffbfffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffffffffffbfffffffefffffeffffffff7fdffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7ff7ffffffffefffffffffffffffffffffffffffffffff7ffdfffffffffffffdffffffffffbbffffffffffffffdfffffbffffffffffffffffffffefff7fbdfffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffeffbfffffffffdfbfffffefffffffffdffff7fff7ffff7ffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffefffffffdfb7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffffffffffff7ffbffffffffffbf7fffffffbfffffffffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfffffffffff7bfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbfffffffffffdfffffffffffffffffffffbffffffff7ffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffbfffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffeffffffffffffffffeffffffcffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffeffffffffffffdfffffffffffffff7ffffff7dffeffffffffdfffffffffffffffffffffdffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffbfffffefff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffefffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffeefffffffbffffeffffffffffffff7feffeffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffdffffffffbfffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffffffffffff7efdffebfffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffbfffffffffffbffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffd7fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffffefffffffffffffffffffffdffffffffffffffffffffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffddf7fffffffffbffffffffffffffffffffffffdffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffefff7ffffffffdffffffbffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffdfffff7ffffffffffffffffffffffffffffffffffffffbffdffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdfffefdffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffefffffffffffffffffffffffffffffffffff7ffffffdfffffbfffffffffdfffffffffefffffffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffeffffffeffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffbffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffdffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffff7fffffdbf7fffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffdffffffffffffffffdfffffffffffffff7fffffffffffffffffbff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffdfffffffffdffffffffffffffffffeffffffffffffdfbfffffffffffff7fffffffbfffffbffffffffffff7ffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffdffffffffbfffffffffbffffffffffdffffffffdfffffffffffdf7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffdffffffeeffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffeffffbffbffffffffffffffffffffffffffffffffffffffbffffffffbffffffffffffefffffffffffffffeffffffffffffffffdffffffffbfffffffffffffffffffffffbfffffd7fffffffffffffffffffffffefffffffffffffffffffffffffffefffffdfbfffffffffffffffffffffffffffffffedfffffffffdffffffffffffefffffffffffffefffffdffffeffffffffffffffffffffffffffffffffffffffefffdfffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffffdffffffefffefffffffbbfffff7fffffffffffffffffffffffffffffffffffefffffffbfefffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefdffffffdfffbffffffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffffffeffffffffffffffffffffffffffff7fffffffffff7effffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbffffffffffffffffffeffffffbff7ffffffeffff7ffffffffffffdffffffffffffdfffffffeffffffefffffffff7ffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffdffffffeffbffffffffffffffff9ffdfffffffffffffffffffffffffbffffffffffffffffffffffffff7fffffffbfffffffdfffffffffffffffffffbfeffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffeffffffdfffefff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7fffffefff7fefffffffffffffffffffffffffffffbffbffffffffffffffefffffbffffbffffffffffffffffffffffffbfffffffffffffffff7ffbffffefffffffffffffffffffdffffffffffffdfffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffefbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffffffffffffbffdfffffffeffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffff7fffffeefffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffdffffffffffff9ff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffeffffffffbffffffffffffffffff7fffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffdfffffffe7ffffffffffffffffffffffefffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffdfffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffff7fffffffbfffffffffffffffffbffffffffffffffffff7dfffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffffffffffffbffffffff7ffffffffffffffffefffbfffffffffffffffffffffff7ffffffdffffffffffffffeffff7fddfffffffffffbfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbffeffffffffffefffffffffffffffffffffffffffffffffffffffffffffffeffffffbffffffffffffffffffffffffffffbeffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffdffeffefffffffffeffffffffffffdffffffffffffb7ffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffefffffeffffedffffffffffffdffffffffffffbfffff7ffffffffffffeffffbfffffffffffffffffdff7ffdfffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffefffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffdffbffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffbfdffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdfffefffffffffffffffffffbffffffffefffffdfffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffdffffffffffffbffffffffffffffffff7ffffffffffffffffffffffffffffffdbffffffffffffffffbf7fffbffffffffffffffffffffdffffffffffffffffffe7fffffffffffffffffffffffffdbfffffffffffffffffffffffffffdfffffbfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffbffffffffffff7ffffbfedffffffffbfffffffeffffffffffffdfffffffffdff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffefff7e

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1283457024+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1283457024+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 5219 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1283457024+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1283457024+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1283457024 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
