import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def mask1 : ℕ := 0x40000800010000000040202000081000010208100200000000000000000000000400000000010000010000004020000000000040040000100404000000000000000008400000040000020000000000204000010400000000000400000000040000200010001000000000000022000810000000000000000000008000000080100000408200000100000000020008000001000000040000000001040040000000000000080000000800000200000000000050100080004000100200000001020100000000000000020000000101000000000000000000000000000100000000008000480041000000040008000000000820000208000000000000010000000000040000000000200000000000000100000000000000000028000001000000020000000040006000000000000000000800000000080010000020000000401000000210200000000000010000400000000000000000000a100000000000000000000000002000400000000000004220000110001000000100000004000800080000800020000000400100000040000004000000000201040000020040000000084000100001000000020000000000000000000000023020000000002040000000000200120000000000020010000000000000100000000200000000000020000000000800000000040000080000100200100000000000000000000080000000200000240000020000000000000000000000000000000000000000000000800200280050000000000040060000000100008000002000000000040000004000100000000020080800200000020000001000008100000028000000000040080002104000010000000000c0000000000000000000001000000000810000040000000000000000000000000000000002000002000000000000000000000000000050001000000100000000020000000000000400000000000000000000000000020000002000000ca000000000000000000008000000000000000000040000008400000000000000000000002000000000000000000000000020000400800008080800000000010080000000000000000000000000000001000000000000000000000000001000000800000100000000000000000004800000004000020000000000000000000000000004000002000000000800000000000004000000000000080000000000000000000000000000400000800000000280000040000000200000000000000800000000040100000000000000012000800000400000000400010040008044000001200000000000000000000001000808000000002000000004000000400000010000080000402000008000001000000000000000100000280000080004000000000000000200300100000000004004000000000000080000090000000008000000100280000000000400000000000080002040000000000000000000001800000000000000000002030001000000000000008000000000000000200000800001000001000000000000000000040000000000001000000000800000000000000000000000000000002001000000000000020000000000000000000000000000000000000000800000000080010000000000000000000000000000000000000400000000000000000000040000240400004100000000000000000000000000240020008000000008000000000000000000000000004000008000000000804000000000000020000000000400000000000000000005000000000000010040000000902480000000000100000080000080000000000070000000000000000000000200008201000000000000000002008000080000000004004000001088000000000000000000000000001080000000000004000000004004a000002000000022000000100004200100000000000000000000000000800000000028000008000088000101000400200008000080640000008000000000000000000000000000000000100000080000800200000000000001000000400000000000100000000000000080000002440001000000000000000000000000000300000000400000004800100000000000000000000000000000000000080020400000000000000000000004000000000000001000000000000050000000004002110008000800020001000000000000010000000000000000000000040000000000000300000000020000000000000000100000000000020000024000000000000000000000000000000000000002240000000000000000000000000000000000000400000000000000000000002000000208000000000800000000000000000000500000000280000060010000000000091000000000000080000000000000000000000800020000004000000080000000000014008001000000400000100000000000100000101000a00000200000000000000000000000000000400001101000000000080000000000000000000000000000100040020000010049008001000000000000000080000001000000000000000010000000400200040000000000008000000000000400c010000008800800002000000000000000900200000000080000002000000000000004400000004000001000000000000200000102000000040000000000010000000008000000002000300000000000000000000006202000040000700020000000000000008000000082000000000000100000008000000000040000000000000400000000400000000000001000440000000000000080000080000020000000000000000200000020800000020008022000000000000400040000000000000000000004008000000004000000000000000000000000000000000000000000000000140000080000000000000000000000400008000000000000080010000000000000000000100000000000000000400000020002000004000008000000000000c00000000008000000000800000000081000001000000004002000000000800000000000080000010040400010000001104000000000000000200000000000020010000008000000400020020400800000024000000000040040000000000000000000000001100080000000000000000000000000000000000100000104000002000080000000001000200040000084040000000000000000000000000000000004000000000000000500000000000801000006000000000000000001000000060000000000000020000000400000100000000000000800000000000000000020080000040000000300000000000000800000000000110180000000000000000000002000000000000000000000000000010000008000000000000000000004400000101000002000000609000001000110000000000040000000000000000000000000000300020080000004004000000000000020000000000004200050000000000000000000000001000000400000000500000000000000020000000000000080000000100010000001008000000010000c000000000004000000000000000000000000000200000020100000000000000000100002000100000000000000800000000000000000100001000000002000000008000000000002000000000000080800400000000000080000001000000000000008000000000000000000010080100040000000010000000000300000000000000000000000001000001000400000000000000000040004008000080000011000022000000000010000002010000000008000400000000000000000000000000000400020000801008000000000000001002000000008802000000000000100000200000002000000000000020000000010000000000000004000020000010000008000084000000000000600000000000001000000080000000020000002008002000008000000008000000040001000080200030000800000002000000020000800000000000400000000000400000000800200000004010004000010000000000000100000000200010010000000000000002000000000000088220000000011000000044000000000000000000000000010000002100010000000000080040000000000008008010000000000008000000000000020000000000004000000000000008004000200000000000000020001000000200000000001020001000000004000000000000002400002000000088000000000002002002100000000000004020100000000000002000000000010000000000400100000040000000000404000000020000400000000000000020000000004004000000000000000120000400000000000000000800000000000000000000000020020000000101020000000010000000000000000000000000000000050000024000000040000000100008000000000000000404008000a00000022002000000001000008100000000001000000000000004000000000000110204021000002000000000020000000010040000040041000008080200100000408000080500000000000084000000000000000000000000000000000000000000008040000080000000000000800000040000000000000004011004010000000000000200000000000000000001800000000000000000800000000000004000000000000400121800000000080000000020000000000000000200000001000080000080000000000002200080080000040400020090000000000004080000000000000002000000000088000000000000000000000080010000100000000000000000000000040000000000000100000000020020401000000004200000400000000000000000100004200000042018000801000800044000000001028000000000000000100000040002000000000000000000001000000000200000000000000000000000002000208000000000000000000000010000000020000000000000000000001040040000000000000000000008000000000080004000000000000001401002000000400000010000000000001000000004000004000000000000080000000001000000400000000000000000002080080002100800000040008000000000100000000202030410000000001000080000000000000000000010802000000002000000208020000010080a20000802040104800400310000000000000000000020000000000400000000104000000080200000000010000800000000000100010400000000000088000000000000600000080000041000000000000000060000000000000000000000000000000000000004000100000041800000000100c0000000000000000000000080000000000001200100002000000000080040000004000000000440000000400000000000000001000000000000004000000000000800000000088000000000010000000000400100000000000100800000000000000000010000000000000000000000200000004000080000000000000200000000000040001080000000000000000000000000100000000010000400002000008800020000000080000000030008001000000008108000000000000000000080000040000000000010104020002000140000001000008000000000000402000000080000000000000000000000008000080000000000008000000000000200200001090000000000020001200048088000002100000000040000002000000080000000000001000000000004000010000000000001000001100000000000104000800000804810000000000800400000000000000000020088000100080000000c4000800008000100008240000020000000001000010000000004000000000000804000200000000012000040000002000000002000000000008000000010000000004004000000800000000010008000000000000800000000000000000000000000020000001020000000084200000000000000000000000000000000000000000000a000004000010220000000000004000000002000000000000000000000000000000000000000002000000000000004000800040000000000000000001000002000000000000200000000000000020000000000020000200200000010000000004020000000000000000000804000008000000000000000000800000000000000008000000001020002000000800000008000400000401000000200001008000000001200000020000004000000012000000000020000000000000200000080000000800000000006000000200400000000080100000208002000000000000400000000400001000000000002240000000000000081002000000000000000000000000000000200000000000000000001000200010004010004000000000008000080000000040000000000000800800000010002040000000040408000402000000000000100000000000400400000002001080000000080200001000024000000000000000400000200000000000040000000000000100000000000000000000080000000000000002000000000000000000000001000000020010000000000000000800000000000000000000000000000000440000010000000000000000001000000000100000000000000000000040000000000000000000000002000000000000000000000080020000000000100040001000810000000000000400000400000004000000000000400000000000000004002000010404080000000000000000010000000000008000000000000000000000080000004000009000000001040003000000000020000806000000008100000000100000000000200000000000000100200000100040000000000010000008000000008100000040000008480000000000080600002000000440002000080000000000000000000000000180000400000000000000000002018000000000800000200000800000000000200040120000008800008400010110040002000000000000000001000000000000000000004000000000000031000100000000280000080000012000000800000000210000200128001004000802010000000000000020010000000000000004000008050400000000000051020020000008000000000000804080000000000010000000000000000000000040820000000004000600000000020001002000000000200000000000000000000000200001000000000000000204000200000000000004000000000000000000200000000010000004000000000000002000000100001000204000000000800000000000000000000000000000000100001000000000000000004000000000000000000000000008000000000000000000040002080000000100408000000000000000000020000000000000040008020000000000000000000000000040000000800000000400000100000100000000100000000040020020000000000000000010000000000001800002000501000000000000000000000000000800000400180000080040000000000204000000000000000000800000000000000080000000000000200000100000040000000000000000000100400000000000000020000000000000000000008000040000200000000000000000000400000000000000400000000040000000000000000010000080000000180000000000000000000000000000000000002800000400040004000040000100010000001020000000401000240000000048080000000000000000400000000000000000000000000000008000000000000040000804000000410000000000003000000000000000000000000012000000000002200000000000001000080010000001000000400000000000000000000404010000000002000000000000000000000010000000200018002800000000000000001000000000090004000000000020c00000080000000008000000000000000000c00000000004080000008000000000000000000000000000000000000400000000002045000000000008300000000001020000000000000000000000000000040002000000800020400010800000000008002008010000000000000000005204000000400040000000000000004000004000080000000810000000000002000000020000010008000800020000480002000000800000410000000000000000000080100000000000000000001000008800040200000000000000c080400020000000200000080000000000000000200080000000024000000000801000000000004000000000000000008040000000000000000220000000000000000000000000000024002000000000000000000000100801000000000400000000000080000000008000001000000002600000000000000200000000000000001000800000000000000000000000020400000000080000000000080000800000000000016000000000000400000000800000000000000000030008000000000000000000200800001004000000000004010000000000000000008008000004800000000000000000004000000000000000000000000000000000000000001000100000000000001000000000400000000400000800000000000080000000800000000a0000000420018000c008000000000000000000008000000000000001084200010001000000000000004000101000100000800000000001000000000000040800400100000006000000800060400800002000400000800400000008004000000000000090000000040010080202000000000000000000000000200000040000001002000000000040400000000000100000050010020000000042000000000200000000200000000000002000000020000008000220088004000000810000000001000000100000010000080001004000000000008010400000000002080200010010000000002200000000010000800000000002000000000001000000000080000000000010000202000000000000200200000000000000000000000000008000080000004000004100000000000000000000040c0020008000000000000200000000000000200400300000008000000010000000040000000c0000000000000000000000000000000400000080820001010040000001200000000400000000000800000080000000400400000000000001020040000001200104000000000000000000000010000000000448008000200004000000080000000000000200001000002040040200004080000080000010000020008002c0200000000000000000000000000000000000000000000000000000000008202000210800000000000800008004000000000000000000000000200000000002001100080010010008000000000001000000000000100000000000000040080800000082000200000000000040000000009100000200000000002000001000000000000000000800000000000000000080000000000000000800000000000000200100000000400000000008000c0000000000000004010000000000000000000000000030000000000000000008000000000000002000000000000000000000000000000000010000008000000802000000000010080000800000000000010000000000400000000000000000000000010001008001000002008000400000000000000002000008000000000001800000000000010020000000000004100100000000000000000000000000030000004800070040000000040000000008440000000000004400000400c80000000208000000000000000000200000000000000002000000000040008120000000081000000000000000000000000000001000000000100000000000000000020001000800000400200208000400000090000006000002000000000000000000000200000000100002000000000400000000100080000000400400000001000810000800101000000400000024020000100000800001800000400040000000000400110001000000000000000080420000000000000000000000000000000100000000000000001000000020800000001000000001000000c200a00600000000000004000001008002440000000180000000000080040100000000000000001000001040001002002000000004000000042000800000000100000000800020000000026000008010c4040000000000800000100000000000020008000000000108000000000600100000000000000002008000000000081000000000004000100100000090000008000002200000000005040000040000000000000000000400200000000000000000000008100000000000000000200c002400000000000000000000000000810000008000000401000001000000a000080040004008000008100001200000001000002080000020008008040000000003000000000000010000080004000000000000000040004001000000010800000000100002002000000002000800004000000000002100010000000000002000004004000100000000040000000008000001000000000400006008040000400800000002000002000000800000000040000000200002000000000800000000400100000000470000000808000000080000000410000000000000008200100800000000900100000000180000800000080008000000000000000000000080000000000000100000000080000020000000000000000010000000000000000000000880002000000080206000020000040000048000000002000022004000000004002000000000000000000000000000008000000000000000002000000080008000020000004400000004000000040000000000008020008000002040000000000000000000000000000001000000001100020000080000000000004000000000000000009000000000000000800000800000002000000800000620000000000400000000000000040000000002201000000001000000000000000000000000000000000000000000000001000200000000002008000000000020000000000000004200400000200000000400080000040000000000080000200200000000010000000000000008200400000000000800100000008100000002000000200100000000000000000002000000002000000000400001000100000000000000000000000000000080000c002000000002000000000000008000000100001400000000a0000000000000002000000000000000000040010041080004004000040006001002000180200000000020005000000000100800000800000000000800084000000000000000000000000200000000400000080080041880000000400200000000000000000000840000000000001000000000108000000000080000000000000000000000000000000000000008400800840200000400000000000000600000000020080000000000000080000001000000000100000800008000002000008000088010040000000000080004000020000000000000000000000000000001040000000000000c00020000000000008000000000000000000000000000000082000000000000000000000200004410000000000400000000000000010000000000000000000000000010000002008200080000002000000000000000100000000808000000400000000008000000000000000001000004000000000000000030000620000000000000800000000100900000000000000000000000004000000002004000000000100000000000010000000000000000000200100800000000082000006010000000000000101080000000048000000000600000080000081000020000001200000000000010000000000000000000000440008000000000000000000000000000000000000000000000204000000040000400000000000000000020000800000080108c00080000000040000000000000000000000080000000000000010400400000809040081800000000000200000000004000000000000000000400000840200000000000000040000000000002010200000000000000008020000001000000000000000000000080000000002040000000000000200000000200000000000002000084000000000000000000200000000a088000000010000000000000002000000000000000000000000000000001000040000000000000000001400000000000000000002200010000000000000000180000000000000000000001000080000000000000020000010000000000400001040080000020000002000010000000000000000008000000000000030004080000044000002400000000000100000000000000000000000002000104000000000000040000000000444000002000080000040020000000000000008000000500400000000000010000000000000000011800000000000044001300000088210000800008002000000000020000000140004040000000001000000000000000000000000000000000210000000000020000000000000080000000800010010000001000004000000200000000020004000000000000000000000020000000000050200000000000000000000400000000000000000000000004000000020000000000000280000000088410008000000000800000000000000001000000000000100000008000000001100002000000000000000000000000000000301000000020000020000004000000000000000040020008000000000088000000000000000000000000000000002000000002000000000000000008000000000000001000000040000000008000000000000000000000000000000001040000800080004000000000000100000000000100000100010000000010000000002004000020000000000100200000000000000000000002008000800010000020010000000104000440002201000008000200040008400404020000000001000020000020200000000000000008000000000200004020000000000000000000000000000004000000000010000000040000004002000000000000000820400000001000000002010000000000000108000000000000000000000004000000000000000000000000000800000080000000808244000000c0000000000000000000000000000000000004000000080000000820800000000000008000020000100000000000000000000000000000000840000080004000000000000000000000000001000000000000000000000000000102000000400000208000800000013000000082000844020000020002000000000000000000000200000080008020002000040000000000000000000000000080000100100000000800000402000000020090000000000002000080000040000000000800000000080000000004002000000000000000200040200000000000000001000000000000000800002002000000000100000000008000200040000000010000080000000002000000000000000c008000000001000000000020020408040080000000000000400800000000080000000080000000000000002000000000000010000080000080000000204000001000800012000000000000000000000000002000000000028000000000080000000004400000001140020000000008200200000000050001000400000410000000000080004010200000000000002000400028000000008000020000000400004000000000020400040005000000000100000000200800000000000080000002000000200000002000000820080008000100000001000400000010000020800000004004020000000001004000000000000000000000100000020000000000002000000000000008000000000101000000040080000000000c0020000008000004200000000040200000000000000400000000000080000000000000000080000042000000040000040000000040000000000000001000001000118080000000040000000000000000000000001000000000000000000110100000000000000000000000000000200004000000000004000000000000000004000000400000000000000000000000800000000020040000000000000020000000002000000000100100000400000800000001000000000000200000480000000000000200800000000000082800000000008000080000000000000000000000000800000040020000000000001000001042000000000000100000000000020000000000000000000000000000110000000004000400000000000080000000000020000000000000010000000000000000000100100000040040000000080000000000000000000000000001200000010000000001000000000000000110000000000000400004000110000000000000010001002000008000000000000000080128040000080800000000040000000000000000010040000000002008c1000001000084004c0000000000080000400200000008000000000000004000000000020040004000080000000000000000000000000000200000400008000000000000800000000000002400000008000000000800000000004000400000200010000000000002000004000100800000000000000000000000004000000000000600100000000000080001000008000a1000080040004000000000001000c000000000000000000000000000000004080000000002000008000000000000000110004000008000000000000800400000021000000000000004008000080000820000000000000000000000000000220020100001000000000000001000000020000000400000000000000000000000000000000000000000000000000000000000000000000000004020000010001000000210008000200000000006050000000010000000020000000000000000000400000000048000000000000000000000000000000000000000400004400000000004040000000000010080000000002000080000000080000000020000000000000000000020000000008080000000000800004000000100000000000000000000000088000000000000800000000102000000000010008000000040a0100200800010000000000400000000020000000002000000000010000004001000008000000000000020400000010004000000000000002020000010000020010000002000000000100010000000000001000080000004000400000000040000000004001000000000a00000100000020000210000008100000000a00000000000008004000100000000c000004000000000040800008004000104004008010221000000002000000001000000000000000000000000000008200000000000000000400800100000000000000000000000840000000140000000400000c0000000008608000000000002000000000020000000800002000000000000200000000000000001001040000000000002020000004000000180000000010000000200000000000000080000100000000000000000000000000000000000142000000000002410000000040080400000080000000000000400040100010000000000000000084000000200000000000000000000200000000020000800000240000360000020000000140000000000021000000000000000080000000008010000201000000800000000020800000000410000800001000000000100000004000000404000000000001000000028000200000004020080000000084000000002020200000000008040000000001000000008010000000000000080000010100000000000020000000008008888000010000080000000000000000800200800800800000101000000000000000000000000100000d00040000000000002000000000800000080040002000000000018400000000000000000400000000020002000040000000000002000000000000000000200000008000000000000000200000000000000020000018440000100800000001000000000000000008000000000000004000000020000000000000080000000020010004000000000000000000000010004000004000000000002000801000000000000000000000000004800000000000800000000000000420012000000001000000000000200400000000000800000000000000200000080000080020000000000200800000000000000000002000000000000000000000002000000000000040000000000000000000000000000000100000200020000000001000808000800000000000000000000000000003000000000010000000008080010000001000000000001000000000000000800000100000000000000000000000000000240000000000008000000000000000000002000000000001080000000000100000000800000000010400000000000008000000008000000000000000200040006000000000030000001000000100100000000000000000000004010001002018000000004000000000000800000000044004000000000102008800000000000000100000000400001041000000200000004001000400000000000100000000000000400002004000000000000000000000100600002000000000000000000000200000000000002000000001000000000000000000000000080000000000000020000000000000000000000400000100000000000001000000400000000002004400000010000800000000000000002000000000000000080000000002000000002001000000000000000090000000040000000000000000000000600000000000000800000000000000000000000000000000001000000000000008000000000000040040000002000000000200010000000004000000000000000000000000000000000000000000120000000008000401000000000081000000000000000000400080000008004000000000000000001000000044000000000040800001208000000000000000000000000000800800000000004000000000000000000000000000404000000000000c00000000002001002000000000200008000100000100004000020020000000000082000000000000000000000000000000000000000000000000400100000000000001000000000000040008020000000000000000400200000000000040802000180000100000000010001000000000000000042410080000000000000000000800000001080000000000000400000000000100000601000020000200000184000000000000000411400000000800000000010000000000000000000100000000000000000000400004000000000000000000100000000040000000020002000000080001400000000000020000000000000000000000000100080004200000000000000000000010000080000000040003200000008000100800000000000000000100000000090000000000000000000000020000400000000008000400000000000000000000000000000040000000000020000200000000000000000000000080000000000000000080400500000000000000000000000002000000000000040100000000000020000000020000040000400000000000008040080040002000010000000000000000104000000000400020800004000000400000010000000000082000000200010000000000000000000000000000000000040000000000000000000000000000800000002800004004001000000040000000000000000000010000000000000400000400000040101000200000008000000800000100000010000000000000020000008000000000000800000008010000004000000000000830110090000000040008040000008000008800000000000000000010000000000000800000000000000000000008400000000000001002008000011200800020001320000004000000000000000000000000000049000090000004000001800000002000020000200004000080000002000800000000000000000000000000000000000000000000010001001082000001080004000002000000800000000000004000000001040000000000000000000001080000000000000000020000002000000000000000000000000000000000000000041000000020000000000000000000000010002800000200000000000000000000000000000000000000220800040080000000000100000010001100400200000000440020000000200000000400000000010000000008184000000000000000000004000000200000000000200000080020000000000000000000080000000000020000008000000000002000000010000000010000000000000000000000002010000000000000001000040000000008000000000000020000000000004000000001000141000000000000400100000000000000080000000000001100000000000004004000010000000002012000000000400010000000000000000000400080000000400000000880008000000000000000000000000000000000000000004001001800000000004000000000008000000020000000000000008004000000800000000008002000000000000401020000000000000000000000000000000000000000000000000000004000000012000000000000000000040000000008000000000000000000400010110000000000080000008000000002000002000200000020100300000004000000a0000800000010000040000100009800000000400008000200000000010000010000000000020000800000040080004000000810000000000000044002000000000000000002008000000100000000000020000000000000200000001000000001800000000000000000000000004080000002000302000000000200100000000040000000000000000010000000100000100000000000000400000000000080000000000000000010000040001000020002000000000000080020000000000000000000000000400000000010000000000080000080000000000000000020020000000800000000000020000000010008408200800000004200000000000000000510800000000000000000000000040800000000000040000020000000000004000000000000000000000000004010000004000000000200000000000800040000040000000000000000000000002000004000420008000000c0000100000000000000001000000000300000000004000000000000100008000000000000000000000010000080000000000440000000000000000000000000000000000000000000100010100000000000000000040000808000000000000000000200000000000000000000000000000000008080000000000000000020000001080000000000000000000080000200020000044000000000000000000120000000000000000802000400200000040000100080040000000000001000000040000000000000000000000002000000000000100820000002000000000000000000000800000000000008000000000000a00000000000000000000000000000000010200000000000202810001000004000200000800200000000200000000000000400000004100000008000000008000000000000000000000000000000a000000000000008000000000001000002000000840000000008000084001000000000010000000041032000000200000000000001000001000000000000040000200000000001004100040000000000000000000000000000000000000000900000000000000400040000000000400000000880000400000000000000000000000000000008000004000000000000000000000000004000020000020000000000008000000008001000001010000000000000000020000000000100000000000100000201000000020000020000000012000400201000220020000040000100000000020000080000000000000000018040000000014000002000000040000000000208000020102200400000241000000000080020000000000000000000000040001041400000000000004100000000200800000000000001000000430000000000000082000000000010401000000000000004000000010000000000080003100000008000840000000000000000000000000800001000020000000200000000000000000000020020000000900000000000020210000400006000040000000000008000000010000000000208000000000000010000000000080000000000000000002000000018000000000000001040000200000000000000000400000000000000000000000000000000000000000000000200000000200200000000000810020000000900000020020000004000000000000000000040004200000000005400001000000000000048000008000000000000000002020080020020008000400000001000000000000000010000000000000000040200000000100100000000000020000000000000000000800000041010000021000000000000000000000004000004000000000010000001004000200000000000000800000000000000000000002000440010000000000000000000000000000000000000000000203021000000020000000000050009040000210000200000048424000002000100000000410000000000000200100400000004000010a0200000000800080800000000010110000000080240000010200000420040000900000000000100000000000000000000000200008000040000000020000100000004800000400100000000200800000000000000080000000200100000000000000400000012000000000000000000800000000000001040000280000002000000000000000000000080000002020000006080300000840000000010000100000000000020000001000000000000080000000000002000400400001000000400000000000800000000004000000000000000000040004008000000000000c0090010004050000000000000000000100000000280000000002000400000000000400000010000000000200400020000000000110001010000000000004000080000000a0008082000000000400040000000000000000400000800020000000000040000400000000000000000000400000000040000000000088000400008000000000000080000000000000000000001000000000404010000800000010000000004002000000000000000000060000000100000000000800000080e000000000000000040000008000000000000800000000801002000000000004c0000000000800000000000000000000000040000080000000000000200000080000042000000080000800000000040008000000008000010000000000100000000000000000000000100000000000080008000008000010000000020000000000004000000000000200000010000000000000000140000000000000000000002000044004000000000000800020000000000000400000000800000000000000000000000000400000018000000000000040000000000408000000000000000000000000010000000800020000000010000000000000000000000000000000080000000000000000000002000400000000021000000000804400000000000000002100000000000000000004000000000000002100000000000004000000000000008400000000000000080000000000000000022002000100400200000000000100400000000004008000000000000000004000000001000001000010000000000000000040000000000000000010000000000000000000000000000000000000000000000000000000000080000000000004000009000000000000000400002000000010000020000012000400000000000000000000008000010000100000004000000000140000000000000000000000000000000000000101000000018000000000000200000000000000000040000000004004100000200000000200000082005000000000000000000000000000000000800000000000000000000000400800000001000000000000000000100100000000000000000000000000004100000000020002c010000000000000000000000000000000000000018000001a0000000000100000000000000000000000202000000100400000000040000000240000900000000000020000000000000000000000000000100000000000000000000020000000000010400000600000100000000000000000010000000400400000200100000100000080004000000001000000080800090000000000000000002000000000000200200000000000000000101040000001000000300000000000030008000100000000008800400000000000090040000000000000080000000000800100000008008008000000000080000000000000000800000000001000080000100000800200001040010040080000000028000000100000000204000000001000000000000000000000000000000002000000000000000000000000000000000000001000000000082020100002000000001000000000000000200820040000000400000400000200400000000800000000000400000000000200000000200000000040000800000000040100000000000000000020000000000000000000400000000004020000000000000001000000000004000000000000000000000004000000008004400040000800200040000000001000000000000000000000000000000000000000000000002000020081000000408010000000000002010000000000001000000100500000008000800000000000800400018030000000001080000000000000000000000000100000000000000000000000000000002100000000010200000080000080400000000000200820000404040000002001000000001000000300008000000000000000002000000000000001002200100000204000000000000800088000004000000000c400000010000000000000000000200000400008000000100300800000000040040000028000000000080000000080004000000400000010040900200002000000000000000040000000000000100000000000020000000000000000000000000040000000000000000000000000000000000000404002000000000004000000000000000000000000800000080000000020000401000000100000000000400800200000000000000800100900041000000000700010000000000000000000000000000002040000100000000000000000000800000000000000100000000400001002000000004200400000001000000000020000000000001004000000000200200000000000000000000080000010000200001000241000040080008002080020000000000000000000000800340000000000001420000000000080080000000000010100000000000020000000000000082000000000010000000008000000080000000000000200000040000041000000000000000800008000000000008000000000000000000040000100000000000000000000100000000000000100000000000100000000000000000000000000000000800020000000100002000008000200000000000000000000040000000002004000400000000000020000000000200000000000000000000000000000000200200440000044804000000000120000000000000080000000000000000800000080000000050010000040800001000000000000000000001000000000000000000000000000000000000040010000000002000028000000000000000000400004000000002000000000000001040100000000000000080001000000000000200000000000060020000808000000000062080080000000400000000000000000100000010000000000000840000000000008000000000048000000000000000000000000080000001000008000000000000000000004100010000000000000000000000010000200020000080040004002200000008000100000000100010008000000000000000000000000001000000000000044002000200000c00200000000000000010000001004000000000500008004000048000008000000100002000000000000000014000000200800040000000800000008000104000000000000000000002000000000000000080800000000000001004001002000000400400000000000222010000000000000013000000000000000000000000000000000000001000000100000000001000000000008004008400000400000000000000020000000000080000000002800010000000000008100000000004000000000000000004400000002400000000000005008000000000204000000020000000000000000000000000000008001000000000000000002000000000040240000000000000000008020c000410000000020000000000200000000000000000000000000000000000001000c0000004000000810200004000200000000000020000008008104000000000000000000000000000008000000000800800000a00004000010041020010004000000002000000000001000000000000400008000000001000000000080200400000100840000400050001800000000000002000000000000000000000000104040000000000000800000000008002200000400000401000000000000010000050050000000000100008020800000000200000048000100008000000000000000000000000000040042000000200080000200000000000000000000010000000000000000060000000000000080060000000010000000000000000000004002000020000000000000080000000000010000000800000000810000010000400001000000000400000000200000000000000000000000000005200000000000000000000000010000000000000200000000000000000000000200000a00020000000880000000000000001c004000040000000000200004000000800000000000000000000100000004010000000120000000000000000000000002000000000400000800000000800000000000000000008000000200000000000000000001000000000200000008000000000005000200000000000008820000000012000000000000000000000200808100000301004000000000100000001000800000000000000000000008024000100e02004004000002408000000000401000000000000000000000000000000004000000000080000000140010000000000401000080040000800000000020000000008000000000000002801000000000400000000c000004020000810000008000002000000000000000000000000000000000000000000000000000000000000000000020000080004000000000000000000002200000000000000000000001000000000000000000000000000000000040000000000000000400000000000000000100000000800000008000010000100040200000000000000000000480000000000100000000000000000000000000000000000010020000004004000000000000000000000080000000000000000000000800000000000000001000000002000000000000000000000000080000000000000004000001000000000400000001000000000000000000800000000000400a800001002008000000000000000400000000000000008000000020200000000000000000000000000000000400000000000000000000000108000008000000401000000000080800400000001020000001001200000000000040000000000208010000000000000044000400000800001240000002000000000004400000000800000000000000000000020000000000008000000000000000240000000000000002000800000000000000000000008000000000000000080000000008000000000000000000210000000000000000100008000000000010200810000000400000000000000000000000000020010000000000800000100080000000000000000000000000000000100100000000001000000000000001000001000000008002000000400000000000000000000000000100000010000800004008000000400000000840000000000000000000000084000000000000000020002000010001000000000400000020002000300000000010000000000000000000000200000040000000040000000000000000800000002000000204000000000000000100000000000000100000440000008000008000400000000022000100000000420000000080000001000004200002000000040008212080100000000840000000000008c0000048000000000800400000000000400000000000200000000001404084008000400000010000000004000000000040000000200010000000002000000000000002c000000000000000200000000401000080000010004000200a000008040400000102000100200000000024020000000000000000020020000000000000000000000000000000020010001804004000140000000800008800000000000000000000000000000010000104000000000000000800000420000000000001004002000004000000000400000008000000010010001080000102001000001000200000100044000110000000800000000100000100000000040030000000002000000000000000000000042000000000000000000020000040000000090000800000010000000000000000000000210000000402004900008000000000000000800200008100800002000000000100010000400800000000004000000000000000000000000004000000020000000000000100000000000040000000001000008000000008000000000000000100000000001000000000000000004000400000000000000000000000000000000004000400080000000008000000001000004000000000000400800400000000100400400001000020000000800000000100000010000042000000000002400000000080000000000000000000000000000000000000000010220080000000000000000040000001000004000100900002000000000000040001000000100200200000000000000000000000001100000100200004000040000000800104004010000000408000a000000800000001010000000200004204000000800800200000100010000800000000000000000000008000000040000400000000000100800000200000000000000000000000800000000000000000000000080000000000000212000000000040008000000000000c0008000600010000002400000000000000008000084002000080000000000040000000000004000000100000000000900280002000000008000000000000000000000000000000000002000004000000400000004000800000000010000000020002000000000800000400000000000000122400004000000001000000040000000000280040000000041000010000000000000000000000000000000000000400000000000010000180004000000000004000000020400000000004040000000a800000000000000000080404000000000000000000020001060000000000000100000000020000000008000001000000000001000a000000800080028000000000006000000000000800000000000000000100000000000020000000000000000300000000000200000002000000000000000000000000000002000000080000000000000240000000000040000000000000000090000000000800000000000400000004000000200000008000000000000002000000000000000000012000302000000000000000408000000000000010000010100000000000000000001000000000000000000000000002000200000000000000500000000000000000108000000010000001004000000000080000080800000000400000000004040000010000000000000000000040002000000000100008000000020000000000000030040020000500000004000000000000000020000000088000800000000000001000210000000000000804000000001108008022000000000200000000000000000000000000002040000000a00028020008206001112000020c00000400000004004080000004000000000000200000800800802000080002000000000000000000002000000000020008000001000001000000002000000a00400080000100000000000020000000000100000000000000000000000040000000200000000a0000000000008000009000000000000000000000000000000000000000000000000410000100000004000401000000000000000000000000000000000000000400000002000000800040010000000000020000000101000000000000200000000008020000000000000010000000000040000000000000010000800000004000080000000010000000004002000002000000000000460020040000000001000000104000000000000000100000000008001000000008080000400000080080200000000008000000000002400000000000400000001030000000000000000000008000820000000080000000000400800000008000000000400020100080000004000048000000000000000040100200020200400000000080042000000008200000000040040000080000000000001002000000184100000040000000000002008000000020000040000000080022000010800000000000000000000000000800001081004002000002010800000000010040000000010008000040000000800000100000005002000000000004000020000000800000000000020010000000001000000000000200000000000000001000000000000010024020000000040000000400008000000000000000080000000000000000000000008080010000000000000000000000000000000000000000000000000010000800400000000000000020000000800000000081008000000420000200000003000a0000000000000000000100000000010000000100000200000008000000002000080000000010000000040400000001000000200000020000000000000000000800000000000000040100000000000000020028100000300000001000000000208000000000408000000000000000100014000020000000011000008004100000100800010000002000002000000001000000000000000000000020000000000012008000000000001000800000000000400000010008801080000100000810040200002040004000010000202000000900040000804000000200000000000000400008040000000001000000000800004000000000000800000000000000000020000000000800080000c0000001000000100000000000820000000000000008000000000002000000000000000000000000040006000001000000000000800000100001100000000000000800800080000000001a1002000100000201000001800040800010000000002000000000000100000000040000000000000800000000000000000000000000000000000200000000000000100000000100010040000000004000200000000100000020080000000020002000010000000001002008000000020000000000000008000000010001000000008040004000000c08000800000001000010000000000040000002000000000080000000800800100000020000000000004000020000000001000400040090020000000100000000000020000000000000000000000000000400000010000000000400040000000000008010000000000000000000000000000010000020000000008000000000000800000020090000000000000400000000000000000000000010000004008010000000a000000100000001020000040002000b0000020040002000004000000008000000000101408000200001040000000000000010040400000800004000000000080000000400000000000001000000000000020080000000000000004011000000000000000000000000004800200200000000000000000000004000000c00000048000820000002000010000000008000000000001000000000000100000000000000108020000000100000000000000000000000000400080000000000000210000000010860004022000000000000020000000000000000000000080040012000042800100010000002000040000002000000000000000001000040000000180000400a000000002080000000000000000820000100400010000001010000100000000000000000200000000200080000000010004008000800000000000003000000000040401000000040020080000000100002080000020000000000025000020080004002408490000000000010000000000000000000810000000000080004010000010000002000000000000000020000000880002004000200080000000000000010000000000000848020080000000000000000000000000000800000000000009000001801800000000008000020048002500000200000000000002004800000880001012004000000002400000008000100010000002000100080020000000800800000040002080000000000400220002000002000000000000040822000000000002000000010040400020002000000000000800800040000000010040000000000400000200000000000400800000000000102000000100000000c00002010000000000000000000040000000000001000000080000004000000000004800000000000000000000000000000000000040000000000000100000400001024000000000000000020081000000200400000010000800000000000000000000000404204000000008000400000401800000000200000000000000000000000100000008000000400000000000080000100000000000000004002400000000080020000000004008000000000800000000000020000000000004000002008004300400000010002000000000080800081000080000002000004000000008000400000001000000004000800000000000000000000000010001000000002000000840000000000000000000000000004001000000000008204000000000490000000000001000000000100220000044000000000000000000000000000000000000000000000000002000000000000000000020020040000000010400000000000000000140000000000000100000000000000100104000000000010000004000000000020001400084000000000000000000200000000000000000008400010010010000000000040001000042008000080000000000000000000004804000000000000000000002080000008020000400000200000000000000000000000000000000001000000000020860020022000000002000000a000400200000000000008000000040010020008000002004800000000000000004000000000000000000020000000000000080000002000010000000060000000000200000040100000000080004020008010000080000000000000000008000000000004002800000000002100000000000000000088000000004000802000000010c0000000000200100000000000860040000000000000070000000880200100080000000020008000000000400000002000008000080100000004000200050000000004420000000000010011000002002000004100000000000800040002000100000000000000004200000000000000000000000000002000000001020000000000004010100008000000000000040800000004000000000000000000000085000200c0000200008008000400000040000000000000400000024000080000100001001284000000000040000000000000000000000002000000020000008810040080001002000100000000400020000100000000100000020000000000000002400000000000008020000000000000004800000800000010000000000000000002000004010000000100210040000000102808000008000000000000900000000000002000000000081400000000000000000800080000000000000000000043001000000040200100000010000800000000200200008081000200000008001000000000400000000000000000000000001000000000100200104000008400000010000090000002000008000090000000000000100000000000010400880020000081000000000000100010000000000800800800400000000100000000000400200002000000008000110000000020100000000044000000000020000200001001002000000086000010000000e000000000000403200001000000000000010000001020000040000104000008000000010000800000000000100000208004000000200000000000040000000000000000000110400200000000000000002000000004001000000000000100000000802000000080000000000080000001000000000000000000004000841000400000000000000008000000002000010000000000000000100000000002000001000400000000008000000000000201000000000000000000000080040000000000010000000000a000011c000000010002000100001004000000000000010000000001016000000000080040000000000008000000000000001000000000000800000000000206010000000000400000000000800000000000000008020004000000000008800008000000020000000000004000800000000000004001000000000020044000000000010c0000000000000000000002000400000000000000002220000000000040000000000000100000000000000080000000000000000020000000000000000000080800000000008000000000000000082000800000000001000000000408000000000000000010010800002000000000000000000020020000000000000000000000000008000000000800020000000000024000010004020600000000000000000000000020000000000800000a00000010000000001000000000000000000400000580000200020000000012020200000000000000800000000000008202080000000001000200000000100041000000000400000000000080400000000000002002000108004001000000000001000008600000210000000000000040000000000000000000021014080000000000000000000000000000000000000000000000000000010100000000000040201000000000000000000000000000000800000100200410204000000000000000000000000000000000000800020000000000000040008000000240000000000000000000000000000000800000000000008030000000000000000000000000000000000000000000000000000000000000000400002000000400000001000801000000000000000000200000000000000200000000400120000000000000000040000000000800201000000000200200000000008000200108008000000000800202000800000000000000000000040000000000404000040000000010040000000002800000000800000000000040000800001000000000000000100000008000000000000000000044000200000000000000100000000090000000000100300000000000040000100000000000000400000000c00480400001000080000002000000000000000080000000000400000000000010000080000000040000200000000000000000000000000600004010008000000000804228000009000404000000000000008020000000008000100000400020000004000004000000004000000000000000000000004000400000000000000100008000000010080000280000200000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000088000000000000000000000000000000004000000000000000000000400000000000000000000000000044000000000000000000000000008000000001000002000004104000000000800000000010000000000000000000000000000040000000000000000002001000000000000000040000000000000200000000000000000000001000000000001004800000000400804000000000040000000000000010000000000002080000080000000000000000002000800000000000000000000048000000008000000008000000000000084000009002000000000100000000000220020000000000000000000020000000900000001000000000020200000000000000000044000000001000020000008000000020000000000040000000000000002000002020004008000000000041000500000080000000008000000000004000010000000100040000000000000008000000000040000000200010000000008000000400100000000010000000000000000000000100001000000004000000000000010000000400002000000000c0010020000000000000004020400000000000180500000000000000000000000000000000000000002000000000000001000000000000000000000000000000000404400000000000000010000100020000080000000080002000000000200000000000000800084200080100001100008000000000000000000000000000800000010002100080000000008000020000001000000000000000000200000100000000000000000000000000008000000200800000020400000004000400000000040001000000000000200000840082800000200000000000000020800020000040000000000000080000040010100000000500000000000020000400000000000000000000000120080002040000000000000084000000000000000000002020000000800000000000000000000000201000000000000000000000010000001000000040000000000008000000000400000000008000000040000000000000000000000000000001000000000040000000000010000040000000000000020000000000001000000000020000010000000480000000000010000000000000000040004008001000000090000000010002000000001000080100000000000000000000000000008000000000001002001000000204000000080200000000000000800000000000000000004000000000000000000000804000080010000010000000000000000022011000000000000000000004000000000200000000000080000080000000000000000000000100000000000000000002000000800010000000000000000000000044000000000008000000004000000000000000000088008000000000001000000000108120000000010000000006000000000000010000000000000424000000000810000000000000200000000000040000040002800000018000000000002849000000000028100000000000000000000400040000000001080000000000200000000400000000000000040000000000000004000002000020000000000000000040000010000000000000000002000100001000000000000002000000000000000000080008100008000000000000000001000000000000080000000002000000000000000000000000000000001000014020081000000200000000000000000400080000000000000210000008010040000000820000000210004004000000000000000000010000009004000000004000000008000000000020000000000000000000800000000400000002000800000800040008000000000000000080000400000000000101100000002200200000000008000000001000000000000100000000080000000004200200000001000040000008000000000000000000000000000004200000000000000400000000040000010000000000000000000000001000000000004000010014000040000020000000000000010040040000000000400000000000000000080000000000000800000000000000000200000000000000000040000000000080000000000101000000000000000000000000000000040000000000000000000000000000010000040000000000080000000000000000000000100000000000000000000020008200000000000100010000000002000400020000000000020030000100000020000000020000100000000000000000000000000000000010002000011800008002000040000400002008002000000000000000000008000000000000000080000000000a00000002000000000001000020000000000000000000200000100080040014000000000000000000000000000000000000000000080100000040000000000000000000008000000000000021000000000000000010000000000000000000000080000000000028004000000000000000400000000000000000000010000000020000000000100408001000001000000000000000000840000008000000001000000000c00200000000000000800000000004000000000002000000000000000000000000002000001820000000000004010000000000000800020000000004000004000000000050040000002000000000000080000000000000000000802000000000000408200020009001008000010000000000000000000000000000000000201400000000000800100000000300000000000100000000000000000000000480000000000000000001000000002000000000000020000000000000000000002100200000000080000000000000400800800000800000014000000000080100000000000008400101000080080000000100c00000000000000040008000000000400000080000000000000600000000000050000000000000200000002000000008000000000000000000000000000000400000020000800400000000080800001000000080000040004400000050000000000000000000000000000000001000000000200800000000001000000000400000000000000000000000000000000000000000000000000000000000000002000000010000000000000000003000000008000040010000000000200000800000200000000800000000000000200000000000000000040000000000010000000000000000000000000000000000000000004000000000000000000000000000000022011000000000400000000000000010001000000001000000000000800808004000000000000000020200000800000000000000001000080002200100008000008000002004100080000400000c000800000000800010000000018200000800001000010000000000000800840002000000008000000000200020000000000006000000000000240000800000020000000000000000000800000000000080008000000000004000400001000000000040000000000000010000000004000100000000010000000000002098000004000000800088000100080000000000000000000000008000000200200010000000000000000000020004000000000002000000000000000000000000008000000000000000040100000000180000420000000002000000800008000020020020000001000400200000100000040200000010008800000000000000080004000000000000000004000800000000000000020000000000880000900000000000000000000000004400000000041200000000020400000000000001008000000000a00000000000000000000001000010020110010084040000000000008000000000040000c00800000020010040002000000000800000000000000000004c080000000000010000000000000200000090020040000000000002000000000000000000000000000000008800080000000800208000001008000000000000000000000000000000000100001000040000000000200000080000000014000000020000000000182000808000000240002000000040000410000000000000000000000000000000020000000000000001000000000020020020000208000000000000000000804004000000000400000020000804004000000000000000000020000000000000000042000000028800000000001000000080000000020000000000280000000000000000400000000000001000000000060200000000000000000000020000000000000000200000100000000000000040000108060000000000000000000000000000000000000000004000008000000000800000000004000000000000000100010000001000000004000000000802011000000000002000010200040000001000000000400000000008080000000004000008020000000000000200000400000000085010000000000040001000040028000000000001000000000000010002204400000400040000000000000004000000000000009200000000001000003000800000000040000000040000002000000000000088000000020000000010000080000002000000000400000004000000000802010002004000410008400000000800000000800002400100004000000000000001000000000200014000002004800400000084180001010000000200210800004840204002000000010001400000400008000000000000000000000000400000000200101004080000000200004000800000000000000008000004000000001000020000000000000000000020000000080000000000000012000000002000000200000000000000000080140000000000400000000000000000008001000002000000022000001000000000000200000000001000a0000000004110000010000000000002000008000000000000400080010800040000214048000000340208000000000000020008000010000080402031000000011000020000000200000000000000000000000000000021480c000000000040020000000008004000000000000000040100000000040000000004000001004800400000000800000004410020000000000000180000000000010000020020002000181000000100000000000000000000000001000000000000060000000040000000400000110000000000020080800000000000000012000000040000040001000000009000100000000002000000000000000200000000000000480000000000020080000000040000200040000004040000040000000000208000002000000000000020000004020000080000010080010001000050000000000004000000018000410000000000002000000002000000000000800200000000813000000008008000000401010000000400106000000000000000000000000000000000002000000080000200002000000000000000000000010000000000801011000000000000004001000000040800000000000004000000000000009000100000000060000040008004080000400480000000080004004000000000000000000180000000000000000020000000000000000000000000010000000000000000000000080000000000002008000000000010000000000000000100000000000001040000000000000000000000000000000009000000040000000000000000000000000000000000000000200000000000000000000004000000000010800000000000000000000000000000100000000400000000000000000000000002000000008000080000000000000000001000000001200000000000220020010008000000000000000000000000000000000000000000202000000008000000080000022000001000006001000000000000200000000008000000000000000001200000600000000000000000800000000000000000400001000004080000000000000000400000800000000000000400000000000080000840000100080000100800000000020010000000000000008000400040000000001040000408000010100000001000020100200000100000000920080000180000001000000000000000010080000000000000000001000000000008800080000000000000000002000000000000000000000000000000000800000000000000000000040000040000000000000000040100000000000080000000000020000000004000010000000000010000000000000200000000000020000080004000000000000000000000000000200010000000000102000000000000000000000200000000000000000000c000010000000000000008a0000040020001000004020000000000001000000000000004000000004002020000000040010080000000000010002000000000020400040002100008000000208000002000001200040000000800000000000001008000000000000000000100000000000000000000000000000000040080000800000000000000480000000000000000000000002090000000000000000000000000000000000810000040800000000010208000000000000020000000000004088000000000010080000000000000000000000400800000000000000000020000000000000000000004020000000100400000000000000800000000000000000000000000000000100000000000000000000000000000000000001000400000002000000010000000100000040000800000000000000000000000000000800080200000008000000010000000000000000000000000208000802000100000000004000000000000010000000000446010000100000000000000000020000000000200000000000c00080420000000000000080004000000810000002040000000001010404000004000001040000000040200400000000110000000800000000a00000000000000000200000000020000000000000020000040000400400080000004001000000800000200000000000000000000030000000000000380000000200012000000000800000000020002000001000000000000800000040000000000000000000000080000000000000000000000088000012000000000600000000000000000000100000010000100000004000000000000010000000000002000000200000200000000000000000000000000000000000000000000200000000000060000000008200000000000002000000000000000800020000000000040000200800000000000000000000000000000000000000000004000000000000000000000100000000008000200000000200000000000120400020001004400000000000000000000000000001020410000000000000800000040000000000000000000000000004000000000000000000000400080000000001000080000000200000000000001000100000000000011400000010040000084002000000080000000000000008000200000000000000000000440008000000000000000000000000000000000000000100000005000a1800040000004090010400000010000800800010000000000000080000000000000200800000020040000040000000000000000000000000000010004000000000000000000800000000000000000100000000000800000000000000000000000000000000200000000000000000000000000002008080080800000000c0000000000010120000000000000000002000000000000000200000000000210000000000000000000000040000000000000000008010000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000004000000000000000000000000000000000000000000004080000000000000000002000000004004000000000000000000000000000001000000002000002000008000000000020400004000100004000000008401000000680000000000000000000000000000000000801000010000001400000000000200000000000000500000000000000002000000000400000000c80000000000000000200012000000000100000000020000800000000000004008000000000000040000000000000200000000000000000000000000000000000000000000000008100000000000004000100000001000000080000002400800000200000000000020800000000000000000000001100800000000000000000000000000000000008000200000000000020000000000000000000200000000000000000000010000000000000008000000000004000002000000000000000000001800000000000000000000000000040000000004100000010000040000800000040000000400000000000400200000000400000000000800000200000000000000000000000000000400100000000000000001002100000000000000000002000000e000000000000400000000000000004000000000000000004400000000040000000020000000000000201200800000000000000000200000000000001800000000020100000000000000000000000000000000000000000200000010000000000000040021000000000000000000000800000100000000000000000800000000000000000020002000000040040000000000000008000080010000000000000000000000000000000884000420000000008000000000000080000000000004000400080000000080000000000000000000004000000000000400000200000000000030000010002100000000000000000000080000010000000002000008000001000000000000010000100000000400000000010100001000040000000024008000000000c000000100008000210800100400000000000000000000010000000000000000000000000100000000060000401008000210080000000000000000040000400000004000000000800040000000a0000000000000001000080000000000000200000000000002880000000000308000000200001008000000000808001000000000000000000000400000000000000000000400000000000008000000000000400040800000000000000000000002000844000000000000400040000001000100000000000800000000000000000000000400102000000000004000000000020400000000040000002000200000000000000240080000000000000000001020008000001000080000000000000000000000000000002200000000000000401000044800000000000000000000000000000000100000000000000c01000001000080100000000000000000000000002210000000400000400040000200001000000000000200000020000200000000020000000000000000000000000000000000040000000000000000000000000000000004000000000000000000000020000000c000400040800010000000020000000000000080040000201000800000100000000000040000000030000000000801000020010000800000080080022000010000a0040000010004000000000000400000008000000040000000002020002000000008000040102040020010000000024000000800400008002000000020001000004000000000000000000000000000200000018000000000000000000000100040000000000000800000000100000100000000000000000100000000800000800100000000000000000000000000000002000000000000000000004000000000000000000000000000000000200200000200000000000000014004000000020000000000800010020000800010000000000000000000000000021004000000008000000000000000000000000000002000014000001000004000000000080102000000000000000010010000004000000004008000000000000000000100000000000000000002000000000000000000000000000041000000004400080000000000000802000000000000000000002000004408000001100080000000000000000000000000800000000000400000000000000040000000000020000000000000000000000008000000000000a000000010000004000000000000000000000000000010000040000000000002000600040000040000000000004200001000000000000200000000000100020000000000000000000000010800c00004020000000000000000000000000100000000000000000000000000010200180400000000000042000000000010000000000400000000000000000000200000000000000000400000000008000000000000000000000000800000000000000000000000040008000400202900100000004000000002010000002000008000000000100000020000000000400000000000000000000400000000000000008000001010081100000800040000000000008000000000002804000000000000000040000008000000100600000000020100000000040000000000000000004000100000002004000102000020080000010000000240020000000040000200000000000008000000001000000000000002000000018004000020000004000000000000000020000000000000000001000001000000000000000000001000000000000000004000000000040000240000000000c00000000000080000002000010000200000020000000000000000000000008000000000000000000000000c00480000000008000100000000000000000008000000000000000002004000000000200000000000000000000004000004000000000004000000000000000000000000040100000000000000000840000000000000000040000000008100000000010000100100000000000000100000000000000000000000000000000002000000080000000000000200000000000840000000010000000010004000180000220000000020022800000000000000000000000000080000220000008020000000000000001000000000000000000000000000000000200004000000800000000000000000400000000000000000000000000000000000400000008000000000000220180400000001002000000002000000006040000880004004000000000100000000000000200100020400000020000000800000000000000000000100010001002001008000202000140400000800000000040100000080000001200000000200000000000080000000000000200000800000040000000000004000000000008000000000400000000000000000000000004000000000001100000200000000000000000000000481000800000000000000002000002000408000000000000000400000000000000000000000000000000400000041000000000000000000008000008000100080000000000020000000000000000000401000000000000000000000100008000000000000000000000000001400800000008000602000200000000c00000100000000000000040000000000000000000000100040000000000008000000000000000008000000000000000010000000000000108000000000000000020000000008030012000040000800000200044000010000000400001800200020000000001200020040000004420010001000800000000010000000810000000000000000020000000000001080040000000010200000000000000000000000000000000000008400003000000000000000000880000000000000000000000000000004000400000000218010004000002000080000020000000000000200008000000000000000000000000080000000000000042000200008000200000000080000000002000000400000000000000000400000000020000002000010000000000000040000800000000000000000400000008080000000400000008000000000000000010000000000140000000000000100000000000006008000000000010100008000002000000000000000000020000001000600000000000000800000000000000000080000c00000000100000000400000000402000000080000000000001000000000010000000000000020000000000000000000000000000480000820000000000000000000040002040000000000110000000000000000000000000000000000100000100000000000008000002000020000000000000080080200018000000020000000000880004000000000000000000000000000000008000400000100000100000002000000000000008000000000001000020000040000080200000800000200000040002240000000000100000080240090020000000808000000000100000004000000800000002000000020010000000800080000000000000000000000002000000000000000000081000000800000040000004010000000000000000400000200000000020000000200000000200000002000000000040040090000000000400100000000400200000000000000080008000201000400000000010010000010000000200000000004000000004000000000000010000000400002000020000000000000000000000000000000000000000000200000000400100000000000000821000000000020000004000024000001080000000000008400000020000000000000000008010211000800100000000010040000080000000002000000000000080000000000000000004000000000000000000400020008000008000000040000100100000000060000004080000001000001007000005000000400000000000000020000100000000000000800000a0000000200004200000040000040000040000000000000004400008010000000000000040000000008008000000000440000000000800000000000001000000004000000008020800000000000100008000040000500000000800000000000401020000000000100500080000800000000200000010400040000820001002800000000200040000000000000000003000000000001000900000020000010000000000200000000002400000000a402000048000000020008000000c80000000004000000001000000001000000800000004010000000000a0004000000000080800084000058004020200000000801040000020010020000000000000000001800000000080000000001000000080400000001000000000200a04000000000000000000000000000000000200000000040000000102000030000800400000400000080040000040000008000000000000401000400400000220000080000000000000000000004000000040000000000002000000000000000010000000000000010000040000080000c00000000000000000000040000000000008010400000000000080000000000200000000000004010002001000000000100000080108800400804400001008000000200080020000000000004000000000000000440000000000000800000000000000400000000000000000200000000000000000000020000000000000000080000002008000000800002008000000300100010004400106000200800000000104080400000000000020000000000000000000000000000000010000080000200000000200a1084000004000014000020000000800080840300808200006000000000000400000000000080000000000000010000000000400000000002000000000000000008000000000000000000000000000000004000000000000002080000000000000020000000004000000000000800000000000000300000a00000000010000800000000000000000000000000000000000000000000000100000000400000008000801040000000001e0080040000000000001000400000100000083000000000000800000000002000000008000000000008000080000000000800a0000000000004000000020000000020000000000000000000000010000000000000000000020080000000000000620000000002008100000000080000040830800000000000000000010040000000001000000001000004000000008000800000000020000000000004000000000000000000020000000000000000010000000000000000000400200000000000000010000000000010001000000000000000000000000000000000400200000300400000000000002000000000020000001000000000000010000000000000000000200000000020000000000000000000004000000000000000800000000080000000000000008000000000000000000000010000400000008000000000000040000000000000000000000200100000000000000080000001000004000002001000000000001000000000000000000000000040000002000000000000000000000000100000000008000001000000000000000000400020000000000002010000000000080000000000000800000000000000000000000001000080004000000000000004000000000000001100000000000000006000000000000000000000000000000048000010000000000000900000000000010000020000000008000000000000000000010000000040010000000200000001000040006000000000000810000000000102000010000000000100800400012000000000000000000200000000000000002080000000000001220000000000020c8000000000010000040000000000000000000080000000400000000000000000002400000004008000000000000000000000118300000000000400800000000400100000400000000000004000000000000010000000200000100800000802001000000100400100008000000000000004000000000000000020000000800000800000020000800000000000000000000180040003008080000000000800040400100000000000000000000000000000000000000100000000000080000000004000008000000800000000400000000000000000000000000000000010102000000000000000a0000000000000000000000000020002000000002004000000000000000000000000000000000000004000001000000000000004040000000000800000000000000001000000048200100008000000000080080000400000000000000004000400000400000200004022000000000000000180c40000000000002000000010000008000000000001000000000000000000000500008100000001000080000000200400000000800000000000000000000008800000000840008000040100100200000002400000000000200000800008000000000000000040000000000000000000008000000000000000004000100000000010020000000002040080200000000910000000000082080000000000000004000000000002000000000400000000414000000001001000800000000000000000000000000000000300080208000001100000062400000000824401000000000000200000000000004000800000000000000000200000000000000000000000080002000000001000000000000000000000000000000000000000000000000040200000000000004008000002804000000408010000000001000004000208000040000002000000004000100000000000280008000000000000000000200002000000000000004000000000400100004000000040400000000000080248004000000000000000000c00001003000100000200000000002002091000040002000000000000000008000000000000000002002000000000000000008000000000000000200110000000000000000000080004000400000000008000000100004108100008000080000000000002020000000000000010000000010000000000000000000002020002000000040002000080000000200100000000000000000800000000000000000000001000008000000004080100080004802400000000020000000000001000000000000420000000000110000000000000000000000000104000c00000000000012100002000000440000000100108100000200000000400020000800000000000000000000000000000000000000000000202000000000000000200000000004020000000000001000000008000040000040000030008000000000100200040000000001000000000000040000001010010000000040000000004000000000000000000000000200000000000040000000020000000000000880020000000010000100400000000000400004010020000002080020000018000000000800400080020000004000000000400002000004000000004000000000000002000000000000000000000200000000000000800000002000110000200008000000000000000000020000000000000000000010000001880000000000001000000002000080000000000040000000000001000800001000000002000020000000400002000000000000000000000000000000000000800000000000000000002000000000020800000010000000004000000000000000000100000000000000580000001008000400000000020000000000000000000000000000000000000000020000001000004024020004000008000000000000000020000000000041000000000200001000000000000001000004000010000408000000000000000000000000000000000000080002002000000100002008000000000301000000001800000000000000001000000414000004080000000000a88008020000000000000000000000000000240000000400010a0010000000014000000040000000040040000000000000000000000000000000000000000000000000000000000800000000000000402000040000400040000000000000110010100000000400000002000000000000000000000000000000000000000000120000002004002000000000080000000000000000000000800004000000004000000000800002008000000000000000000000020000000800080000100000000000000000000000020000000000000000000000400411000000001000000209000600000000000000000000400020001000000000000000000000001000000000000008000000000000000088000000000000000000000000000000000100010020000000080000001000000000000000000000000000000008000000000000000020000080048000000000080002040001000100000020000000000000000000000400000000000000004000000400000000000000000000000000000000000000000100100000040000008000000000000000000000040000000080010000000000000000000002000000000000000000000000000000000000000000010000000000000000100000000000020000000000000a1001000000080400000000000001000000000208000000020000040000000000004800000000000000000000004000000010001000000000004800000000000000488000002000000000000000000000000000000400000000000000000080000000000000000000040000000000000800002000801000002200000200000000000004000000000000000000000000000000012000000000000000000000200020000000000024000000000200000000000000000001004000000000008000000000000400000000010000000001000000000000000000000000000000000000000010800000000000000001000000800000060000000000001000000000000002100000000000000000000000000080108000000000002c49000400008000000000000000840090000000000000000000000000000001000000800010000800000000000008000000001000000800100000000000000001000004000000002800200000000080400030200000000000000000000000000220410000000010000000000000000000000001000000000000000000080000000000008000008008000020000000000004002000000000000000000000000000000000000000000000000000000000044000001000040000000000000000100000000000000000000000100000000000000020108010040000000000000100000008020000000010000000000000040000000000000004004000400400000012000000000040040004010000008000100000000000000000800010000000200100001000000001000000004204000460000000000800000000000000000400000000000040000020000002808400000000000084010000000000000000200000020000000000002080001010000410000000800000000010004000000000000000000000000000008002000000000220004000000004100000000000000000008000000000000000000080000000000000000000040000000004000000000000000000088000000000000000000000000800004404220210000000000000000000000000020000088000104000000000800000000000000000000000000000000000000000000000000000000100000000000000000810200000000000000000200000400401001020000010000001800000000000040000000000084080200088580000000000000028000000000002000000000000000060040808000008300100000000020020000000000000020400000002400008000008000000000002000100008000004000401020410000000000000000000040000008001000000200000000000000004200004000000100804084000000100000000000000000000000000000000400000000000000000000000000200000020000200000000000000400000080000000080000000000000020000000000000080000000000000000000000000000200000000000000080018000000810000000000000100000020000000000000000000000000100000120000000000000000000000018000080100000000090000000080000000000000200000000000040000080040100000000000008800000000000000000240000000000040000000010000000000110000000000002018000040000000008000204000000400000000000000000000000000004420040200000010000000000002000040000000010000100008000000200000000000000000000000000000000000000000000000000000010002408000100000000000000000000010000080000000002100081000000000000000040000000000000800000000000000000001000040802800804000102000000840220400020000040400000c0000000000000002000000000000000000010000000000000000000000000000002000000010000000000040000000000000000000000000000004000000001000000400000008080000020000820000000000000000000000000800000000000201000010000000000000000080000000000000000000100000004000000000000880000000000018000000000000000000000004000000000000080000000000000400000600001400400000010400020000000000004000000000000000000020000000000000800000400000000000100100018001100000000000000000000800000000000000000000000200000810001000000108000000000000000000000200800000000100400000000000000000100000000400000000000004400000000022280000000044000200000000000040000000000000000000040000000008280080000000020060000000010000000000001800000020000000008000080000000000010000000000010000088000000000200000000000100000000040000800000000000000000000002201000000000200000080000120000200000000000000020000000000000000000000000400000000000000000000000000000000000000000008040000000200000010000002000000000c042012100000000024000000000000002000040000020000400000000080000000800000000008000000000000000000000020000200000000000002000401000004000001000000000000200000002000000000000000000000000800010010208002000000000001400000000000000008000000010020010010000000000000000200000000000000000000000000000001200000000004008000100000000000000000101000000002000000000000020000000000000000000000000000000002000000100000000000008000000200000000080000000000000000000002008200000020000000000280000004000000000004000000400000000000000000000000000000400000000000000041084000000200000002000000800000200000300000000000000000200100000000001000000060000000000000030000000100000000000000000000020000000000001000000c0000000000000000000000000000200000100800000000000000004002000000100020000000000000000000000000080000200002000000008000000020000200000000000800400000000000504000000000000000000000000000000000000000000000020000002300008000000020810000000000100000000000000000000010100000400400040000000000408000000000002022000000000000002000000020000000100000000000810000000020000000000000408000000000000000000008100000000000000011000000000020040400000002000020000000008000000080100000000100010000000000000100080800000000010000800000000000000000011040000000000000000000000802208080000000000000002000000002100000000000000000000000002020800010000000020001000480000000004000000000000880000801000000004000200080000000000008008000000000000000400000020000400002000000100000008000a000000010000000000000000000000000040008020010000000400000200000000000020080000000100000000000800000000000000020000040004000002000000000000000000000000000000000000000000001000002000002810000808010000000001002000000000000800000000000000000000082000400040000000000000000003000000000000000000000000000101000000000000004100001002004800080000000300000080040000000000000000000000001040000000100000000000000001000180208000800040040200000000000008000020000000000030000000080000000000080000120200200000000400000002000280008000000000002020000080080124000040000000000040000000400000000020000010000000100000000000000000004000080a000000000000000000000080000000000400200000000480040000d04008000800001020000000400200000000000000000000000000004010000080000000000000000000020000001802000000000000000000001000000004000000000000000000000000000000000000000000000000000000040004000400000000000082000004040000000000000000000200010000100000001008000000000000000001040000000002100010000000440020000000000800000000001800100000000000000008000040010000000000000008000000000000000002000001000000040000000020000000200000000000100080000000000010000800000000c0000200000000200040400000000000000800c000000010820000000000100000000004000000080040000000000000044000100000002000000000000000040080000000000000001004000802000000000000008000000800001800900000000000000001000010000000000008400040000008000080008000000000240000004020000000100000000000020010010004020000004000002180000000000000400000040000080010008000100000000020000800480005000000000014000000400001000000000000200000000000000000200800000200100000000000000000001000000100000000040000000000000000000000000000000000000021000000000018000020000000000000081012200000290000000000010000000000001040000000000808400020010000000004020000000000000000000000000000000000000204000000000000c00000000000100000000000002000000200000000000000000000004000800080100000000000000000010008000800000004010000000900000000000000000000002001000000800000000000000000040040000080000000020000000400000000080000000000000000000000008004000000000080000000001000000000010000020010000080000000000000000000040000000000400100a0000000002000001000020040000004000000000000000400000004004000000008020000000000000000000020008000000000000000004000000000000806000200000000200020000000000000004000000000001000000020000000000040000800000000000000008000220000020040000000000080000800000000000000001000000000001000000000002001000000000000000000000010000200a0000000000000200000008000040000200800002000000000000000000008000000000000000000100000000000020022000200000000000000000000020000021000000000001000400201800000000000000000000002004000020010200000080000040000000000088000000000040000000000000200000040000020000000400001000000000000000000000100010000004000000400000000000080000000000000000010000000000000000080000002000000000400000000000040100000000100000400010000040102004002000100002000000060000000000000000000000000000000400000000000000000080090000000000000000000000000208100000200041000000000900000000000100040000000010000000000000800000020000000000000010000000004000000000100000000000000004000000000400001800000000000300400000000000000000000000000200000028000000000008000000000000200000020000000040000000000000000000820004000000000000000082000028000000020400000000000080000200000210000000000001000000000000000040200000000000000000002020001000000000002a0010000800020600200000000041000200000000800004400000400000000009400080000000001020000000000202000000000000000002000000000000800000001080400000080020080010000000000000000000200620000004080000000000000000000000001100000040200000000000001000004040000008000c001008400020000200000000000000008000000000800004000000000000000000004000000000020000000000000008040190000200000001040800000008000000200000000020000000000000020000800000000000004000000000000000000000000000000000100000220080000000000000000000000200001000000000000000000080002000000000200000000000040000000010000000000002000000000000000000000020008004004000000000000020000000000008000000000000020000000000000000200000000000000005000000200000004000000000000000000000000004000000800000000200000000000020010000200000000008000000400000000000000000000080002000000000000000000000000000000000000000010000000400000001000000000010204000000002000800400020000000000000000000080000000000000480000240000000020000000000040000000000000100440800000100020000010400000000800000000000000088000000002000000000000000008200040000008000000000000020001000000808000000100000000020000000000000000000004200000000000000000009000000030001004000000000040040000000000000000002000000c40404300000000000000080800020820000402000000280002080000010000100000000200000400000000800080000000000408200048000800000000100180000000820010000000000000000400000000800000000110000000000000200000080400000008000000000000000000408400008000000001000120000010000004000000003000100000100000000000200000000000000000000001004200000100000088000000000000010100000000000200400000000000180000010000422c000000000840800000000000000004000400000020001000004000a000000000010000030000000000002001000000000100800000000000400800001002080800000004008000080000000000000000000000000800000000004000000000000000000000000000004000000208000000000000c000000000100000000000001008000000000000000000020000000040010000000000000002800000004000000000000010000000004002000080410000000000040000088000000000000002000040000000800000000000000000000000000000000000040000000000400001004000000001000000000002000000008200000008000000008000800000200008000000120000020000000004004002000000010080000000002100020000200000400020040140080000000000008000000200000400000010000010000000060000000000809000000000000000008000000000000200000000000000000000020000a020200002100020000000100004000000a000000000000000002008000000010000001000000000201008001000000000000000004080000000000000040000000020000001800000000000002000000001000400000000140000000000018000000000000000008000000010440000000000088004000200c0004000000000000000000000000000000000000000000000000000000802004100000000000080000004020000000000000000000009010020000400000000000008000000000000000800008100008000000004000000001000000001000000000000000000001000020000000000100000000000040100000000000800000000000004800010400000002010009000800400000000000000020008000000000000000000000100008004000000002000010000000000002000000000000000200000000000000040000000000000100000000010000000040000014428000010200000000000000104000040002000000000000200000008000000100000020000020000104408000000000040200001000020000000004001000000000800c000004230000800000204080000000000801000020101100200004000000008000110000000000010000101000200000004000000000002000000000000010000080000000040001000008000800000000000800000100000000000000000000000004000000000000400008000000000000000000000000082000000000000000000800000000000002008000000040000000000000000000001020000000000200000000000000000000080080000000000200400000000000000200000000300000000000000000000000000040100000000001000400200000000080000000000000000000000000001001000100000000000404010000004000010001000000000000000000000000000000000000020000000000400000000000c40001008000000000000000000000000000000000000000000000100000000000000000000000020000000000000400000000000020000000000000020000004004400000108000200000800001000002000000000001000000000003100000000000008000200000001000004100400000100000000020000000000000000000002300000002000000400080040000080000200000000000801000000000000000000000010040002000000024000000002000804000110010080000000000000000000000000000001000000000400000040100000040000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000200000000000020001000000040000000100001800000100000008000000040010008004080000000000000000002000000100100010000000000800000880000000000040200000000000000000400000010000000000200000000000400800000000004000000010010000010020000040004000000000000000000000800200000000400004010000102000000000000000000020000000020000000000000008002000000400000008000000000001208000020000000000000090002000000e10000000000000001001000000000000000000000000200400000000400000000020200000800300000000082200142084080400000010000000000400102300000040000000440010000020080020000000880000200000090004000000000000000000000000000000000040000000000000000000000004004100000000000220000000000000000000000800000000080000000020000080000000000000020404000200000800000001000000000000000040000200000000000200010000000000000100000000010000000041001000002000000000000000000800080000000110000000000000000000040000000000000000000001000000000000084000000000008040040000008002000001000000002000000000000000002000000004400000800000010000010000002000000400000400000000200000000060000000000000000000020000004000000000600000000000010800000040000100000000000880000000020001000000002411000000004000000000008000000000000000200000000000220001080000000008004000008100000c0000000000000800000000010000000000000040000000012008010000001000000600000000000004002000000000000000004000000000000000010000000000000000000000002000200000000000013010001000000000000800400000000000204080008000004000000600082020005000000000001800000000000040100000000080000000100000800000000401000000000084400000000000020000000000000010000000000020000000080000000a000000000000000000000000080000000000000000000000402000000000001000000002000200080000000000048000000000000002000100000020000000000200000000000000800000100000000000000000000000000000000004000000000000000000000000400000000020040000000000000000000000000000000000000000300000000000000000000000000008000001200000200000000060000000000006100c000000000000002000000400000000082000000000001000000200800000000000000081020000a4000000400000080000080020010000000000800000500000010020004000040000004000000000000800000000080000000002018000000000008000000400000020000000000100200040000008000000100000000008020002010000400800000000000000080000008004000000000000000000000080000000000000004020001000000080000000000800000000000000000000000000040004000080800000100100002000000000000401010008000200000000000000020010000000880000000000000200000010000050800004000000000000800000000000000000000004400000000000000000000000000000000000040000000002000000000000000000020020010000200000020000000000400000100000200002000000000000000000000100000000008000000210000000000000800000000080180000010000000200000000200000002400000000002010000000000000000004000000020400000000000000000000000000000000000000820000000000000000000000002000100000220000000000002000009000000000400000800000000000000000000000000010000000000000080000000010000400000000000001000800000001000000000000000060001000000000102440000000020000000000110000004000000000000010000800000000000000000000000000000000000800000001080002000108002401000000000000000002000008000000000000400000004000a00000000008000000000010400100000800800000000800000001040001000000000000100000020020000008000000008000400800800000001000000000000200000000000004000200000100000040000000000400040000000210000000000200000000a000000800000400000002000000400000400800800080000100000000000000000000002000000000000200000000000002800000020000100000000000000000000008020000000000000000200000200000000000000000008000020400101000000000001000000400000001000100000388000000010220000000000001000000000400000000480000080080000000000000140000000000000400211000000080004010010000000000000000040020000000000000030000000020000000000000000000000000040000000000000001000000800000004004000040000000000000000000000000400100100400008014000000000000000000000000200000000048000000001080000000a000002000001001000402004000000000000088001000008000000400e0002000000000000400000000000000000000000008000000000000000000000004000000808000000000002001000000080400000000008000000000000000000000200800000000000810280000000002040000000000c000000000000000000000000000040010000000000000000000100000000000000000000000000000000001000200020000000000000000000000001000000000002000000000000080000000010000000000000102500208002400000080000000000000002000000010011000002000040000000000000010800904000000010041040000000040004080000000000a0000000000000100000000080000000000000002000000000220000000000000000200000800004200020000000c00400000000000000000000800000000000000000200401000040080800010000008000109004000002000000000200000000010020010040004000000000004080000000000008200000000200840001000104000000000000000000020001000000000000100004000000102000000000000000410000000000000c0000000400008200000000010060004000002184000400008000000000000000040100000000000000000002000002000000000004000000000000010000004c000020000000000000000000404000000000000000000000000000400400000000040004000080000400000000000000008000000020000000000000000040000008000000000402000100000008000000000000008000004000000000000000400000010001000800000001000000080000000000000000100000000000000080000800000001010002040080000402400000040000010000000000000020000200010118000100000000020002000008004000000404000000000080000000008000000000000020001001000104001240002000000000028008000002000001000040004400000000404004000000400800000000400000000984000004000000001008000000201440000000001020000000800000002400000000000000004000040000000010000000000002000400000230008003000800000000280002000000000000500000004000200000000800010800000800000100001000000000000200000000010c008020010000000000000000000000000000000000000000000000020020040400000000000000000000000001000000000010000001020004000000002000000000000000300000000000000000000000000080000400000000100000004010200000000018000000080000000000000000010000000000080000000080000000000000000000000000000400000000000800200000008000000004081010000800000000000000000000040000200000000440000000000000010000000000000000000020000020400200000000080000000000010000000000400800080000000000000400000080000004100004000000100010000000000000000000000080000000000800000004080100000000000000001000000010000000000000000000000000000000800000000000004214000000058000000000000220a00000000004000000000800000000400000008800000000000000000000002000000000000000000001000002000002000200000000000000800004000000000000002000010000000000000c000000100000001000000001000004050000001010000000800000200000200000400000000000000008000002001000002200000410040000000001000000000100200000000000001000004002000004000000000000800000000080000000001000000000000200000000000000800000000000000000000000000010000000000000004000040000000000401000200000002100000800000010000000800000000000000000008000000000000001000000400008000000000000000000000080000010000000080000000000000000000240000000000000000001000000040000000000000000400000200000000000000000000000010000000002000000000000200000000000000001400000001800406000401000004000000080000020000000004000000000000000000000000200004000000000d00000000200100200000000020000002000000001000000080002001000000000020000005000004000000000000000000000000040000000000000100008000a0206010000000480800000000000500000000004010000000008002844100000040400140000000000020000000000000000000000000000100000000000000000000000000000820000820200000008120001000000000040000100000040000000000000000001000000000000440000002040100000000000000000000800000400200800008000044002008000800010401000000000000200000000000010000000000100000200000000000000000000000808000000000000020000200000000800000008000000000000000001200000000000000000000008000000000000200804000000080000002000000002220000000000000000000010010000008000400000100000000000010800000020000401004040000200000000000000000000000802000000000000040100000008000000000040000080000000c00000800000000000000001020040000000004002000000080000000000000000000080000000c00a000008000000020000000000404000400040003000004000000240000000000000000000000000000000000001000000000400000000000040400001004000000020000000c000000021800000040000000000000000002000000000100000000008000000208400800000000001000000000000200000040000200010040002080044000080008000010000002000002000800000000000002000080000009000002400000800204000000000000000001000000000000200000800800000000000002000088000903400000010000000000000020081800000000001010000000200000000000000000100600000000000001402002000002008000000000000020000000000004000000640400000008080000000080000000008000000000000000000080040100000000000022400000000100080100000848000000000000004000200000000000000000000000000000000001000000000800000000000000000020000000001000000000000040000000000000400008000000341000000000200200000018002000000000000200200000000000040100000400010002000400000000100000020008000000002000000000000001000000001802800000000004000000000000800000002000000000041000000000000008000000000000000004080000000000000001000000000000002000000000001810010000000000000600080000000080000000000080000002000004000088010000010000020000000000004000000000000800000100000004000000800010000000002000010000000080000000000000000000000000000000080000010000000000000000000008000000400000080000800040000100000000000001000000000000000010000000001040000080000000000000000112010000000000000000000000000000088000020000000020200000000020000000d40000000800080000004000000480000000010000000000000050000000002008000000000002000020020000008000000400001800c004000000000800000085020200000020000000000000000800000001402800000000000208000000000001000000000004000000000000080000000000000000000000000000002000000000000000010000008000000004000010040010000000000000000000000000100000000000020000000000000000006000000020000000000000000004000010000800000000100000000000000000000000000008000000202000000000800000000000000000008000000003000040000000000000000000000000000000000000000000040100000000000000000000444040002000000000000000000030041020000000000000000040000000008000800000020000001000800000000008000000000040000000400100240000000000001100000000000120000000800000004000000000020000000020000000000000000001100080420000000000000010000004000000400200000000000012000080000000000000200001000000042800010010000208000020008001000100002020000000000004200000000040000400000000000000100000010400000040000000000000000410020800080000200080002000400010000800000000000040000000000000001008600000000000000000000000000010004400000000002000000100000000040000008000000000008000000000000000000000000200000000000000000000000000000000000000000080004000000000000000000000000000000002040e00400000000000000000000000040000000000000000000100080000040000000000000000000040000000080200000000000002080000000000002200000000002060000010000000000000008000000000200002440000000008000000000000000000000000400000000000000020000001000000000000200000000010002040000000000008000040000000080000000800400100000000000002801000000000022028000800000000080000000011000080008000000000000000000000000040401000000000000000000001000000000000000000000004000000030000000000008010000000200000000000400000000000200000000000000000000000010400000400004040004000008000000001000000001200000000000008000001000000000100001004040000000000000201004000000040000000000000000010008000000008000001000000000000000000008000000000000000008004c000000000000100000000000030000000000000000000000000000a0400000000000000000000000100800000082000002c200000000004020000040000000000000000000000000000000000000000004000000020000000001018010000000000120400000000000000040002000060000000008000040002001000000008000000800020080000000000002000000803000200800001000000000008000000000000000200010000000000000000100000000800000400100002000080000000400042000000010004040000000000000410010004000000000000801000000000000500000000010000000000000000000400020200800000000080208800000000000000000000000000004000000100100000040000000400000000000280002000000000000001000000000010000020402000000000080204000040410000000080000000008000000000010400100000000000000000000000000000000004804000008000040080000004000004000000400000000400000000080000000000000003000000008000000080000000000004000000000010400000008000000000000000000000000000000200000000c0000100000000000800000000400000000000000004001000004000020200000000000000000004000000000000000008000000000080000000000000000002000000000000000080010000000100010000000048002000000000000000200000000000000010000000000000000000000000000000000000010000000000000000000000000000000000080000000000000000000000000800000000000000000000000000000800008100400000840002000100400000000000800800000000000000000000000008040000000004000000000000000000001080000000000000000000000000000004000000000000000008000000000000000000040020000000004000200001000000240000000000000000000004082000000000000000001000080020006000004000000000110000000000050000000000000800000400000080000040000000002008000000000000420000000000014000300000000000004800000000400100080020000000080002000000000020000100000000000000000080000040000000000000100000000000021000002000020000800000000000000000000000000200000004000000000000100000002200000000100000000000000000000008800000000020000000060000000000000000010000001000080040000000000004000000001008000000000000000008060000000080004001000000000080000000000000000000000000000202000000100000010000000000001000000000000000000000000000004000000000008000000000000200000000000000000000000100808000000800001000800000000000000000000000000020001800000020004000000000040000100009000000000000000000010000840000004040002008000408000c000000010000800000000808000000000200010801804000000000000040000000000000000000000008022000000000000400000000000001000200008080200000000000000000001000002000000000000000000000100000000000000000002000088002010080000200000000000000020000200c100000000030080000002000000200000000000009000000020300000000000000008000105080000020000000000104000000010010100004002000040801000000048000024000000000008000000800000000000000240000000000000000000800000000000000000000900000000000020100000000a000004000000000000800800040040800000000000001000000008000000000012000080008000000000000000400000100080000020000000000000001000000000000000000080010000000000000008000000010000000101100000084010000000000002000010000000000000000000000000000000000000010000000000000000a0004000020008000080000000050000000000000000000000000000000000000008040000000000000000008000000400040000000000000000000040400000000100000000000080410200001008000000420010800080000000010000000000002040040000200100000102020000000020000000040000001200000000000000000000020000001008041080000004002400000000800000000010000000000000000000000000000000200000000010000202400000000000000000000000000000000410000000000000080000201000020011081804000000001000800400000000000000010041000000003000100600200010020000000002800080000000000440000000004000000000000000000200000000080000000000000000000000000000002010000000000000004100240002208000000000020100000010410000100000020000080000000000000000400001000000000000000000040000000000000000000000000000000002000000000020000000000000000000080000000000002000000000000004000000000400000002010000000000000080000000000100000000002000000000000208000008000001000000020000090000004a008008040000022000000000000008000000000800000400400000000000800000040000000000000000000000002000000000402000000020002000000000400000000000020010000100000000000000400000440000000000000000000000000000000800000000200000000000100000000020000000000000000100000001000000000000000002000000000080000000000000000000080000000000000200000200000042000000000040000000200400000000001400000000000000000000000000100000001000108000000020000000000000000000000000100800000000200000100000000000000000000000000000000000001008000000000800040000000008002000100000010000000000004000000000200403000000000000000000000000000000200000000000140000000000003000000000000000000c000400000000000000000000200000010000000800000000000100000120200000000000008800000020000100000000000000000240208004000000001000300000008020000000000018000008000000000000004000000002000000060000000000000000000000020000040000002000080000004000000000000080000001000000000000000000000000280000000002020004000000008000000000001080000000040000400000040040020000000000000100000001040020004000000020080400401000080040200020010000000000040000000200000080000000000000100011000000000000801000000010008004000000000000000000000000000000000000010000000800000000000003000000080000000020020800000000000000004100c00800001000000084000000000000000000001000000000000000000000000000004000000100000a0000008000000020000001010000000404000021000000000000c0000000080000002100018004008000000000000040000000000000000000000000003000000000000004080008000002010000800000002000000000000001840000000000006000600008000c802000000000000140000400000400000000000000004002100000000000008008000000001000040000000000400000000000008080010080000000204000180100140010000040004182600000400010000000040000000000040000000000080000200040000600000200000000000000000000000008040500000000000000000000000000000000001000008a00200000000000000000000000000000000000820400000040040000000008002000001000000008000000040000001000000000020020000a000000a0180400000010010000000400000000000028000100000000000000000000002000000000080100000000000000000000080008000000001240000000000048000000001000000000000000000000000000000000000000000000000800400100001000800000000010000000000080000000040800010000000000000000000020010000000204000000800000000000400000000000800000800000000000000000000000000000800200000000000000000000060000000000001200000000000000020000048000000000400290400000000000000000000400004001000000000000000008400000000000020104000000008020000002000080000000108000000000081000000000000800000000000000000101010000000000401000000000000000000000000002000000000000000000000004000000000000008000000001400000000000000200000000000000400000000000000000000000000a000040000000108000000020001000100001000000000020000000000000004400000000000400000004000000000000008000000000004000000200000000000000080000100001000204100010000000000000000010000000000000000000000000008413001000000000000000000002c8090008000004000011000000100000100080000000020400010010008080000200000000040020000000000000400000000000000008400010000000028004002080204000000000000400000000080100400000000010000004007200100000010008000000042001010000000001000000002000082100000000000000000008000000000000800000100001000040400000000000000800000000000000000000000001000080080000000000000100140008000000000000000000000002080020400040001000000000180000000000020200000800000140000010000000000000000000080004400000000000000000002000001000810000000000000040004000000000000000000000000000000000000000800008000020000000800000000000080040000000000000000200000000100000040000000000000000000004000001400810000000120000000000001100000000000000000000200000001001000000000450000000000000040000000000008000000100202000000100c000000021000880200000000020000010000000000001000000100000004002400000000800000000000001000401000000100008008000400000000000020000000000000000020000000001000000000000000200040001000048800618000000100000000000000800010080000002000008000800400000000200000000008000000000000040000000100000004400000000401050002000000102000002004202000000000000000000000000000000000004800001020004000000000000000000000000800000000000104400004000000000001012001000000000000000000000000000000000800001000400000000000000020000200080000000200000040000000081000000000000000000490020000008000000000050000000000000040000000080080100000020000022000000000002000000000000000000000000000044001800000000100000000240120000000000000000000400000000000000010000000000040000080000000000000000100000000000000020010000000000200000080000200200000000200080001002000000200000800080240000000000002000008a1000020000800004000000201000800000000000000000011200000000008010000000022000448000d004000080000020010000080004000004080220000000044040000000000400010008010400004000200000200100000002000000000000000000002080900040000000000024000000008000002000200000000040001001040200000000105170000000800c200000000080000008800c0000000200020000800020000000000001200000000402000800000400000100000010000020000000040004000000008040c04000000020088000000480000002000400010000000001020000000000000400000400020000000004a0000000000000000000000000000000000002002000000010000010000000000000008010000400000000080000100000000000020002000000800000000800004000000001000000000000000100040000000000000200000000000000404100000002000020000000860000004000000000000002000000000002000000000000010010084000000140801100000048000000000000000010000000022000000000000210000000000080000040204000000000000040000002000000000000100000000000088c00010000000084000000000004600002000040000442000000000800000020000000004000000000400000000000800000002000000004000000000a200000800800000100010000000000000004000000000030000000004000080000080010010a000000020000000200000000000020000000000000400080000500400000200000000000080100000000000000000000200220400000000000000000000000000040000100000000000040000008010000000100000040000000004008801000000000000008020400000000000880000002000010000000000000000000000000000000000000040000002000000000200001000000000040020040000000000020000000000004000000000000000000120020000000c08000000000004008100000000000000001000001000000000000140000000004200808000000000000000800400000500020000000000000000000000000000000000000000000000000000000000000000180000000000010040010000000000000000000c01000000000008200000002000000000800008000020008000080000000208000000000000000041000000802000004000008000000804200000a00200200020000000000000000002000000000002000000100000000000004000000044200000000208000000000000210000000040000001000002004000080000028000208001001000000000000200800040400000000000001004a000100006000000000800000000000000000000000100008000808100100000009000000000300204020000c0000000000000000500400802000003000000000000600000000004012000000000080022000000000010000420002000000200000000000000800044000040144000000000100020200000020002000000000000010000042200000004000008000000000001000000010000000000040001000000000002000000100000000000000000000000000000000208000000000214000000000000000800000880020080020000008000000000000080000000000000080020200000004010000000000000200044000000000000100000000000000000000002000008000200808400000000401000040000040040000000010000000000100081000400000080000001020040004001a00000000000200000001000040000000000000108000000000820800000000000000008000000080000000080000000004000100000020010000000000002000c000000000020000000000000010000000000080000000000001000000000000100024004002000000000800408000000000000000000000000000000000000001001000000000000004002000110000800200040000000000000000000024001000000000002000000000008000000008000000000000000000000000000000000001400000010005104800000000010800000000002000000102001000000000800000000c00000010000002000000000c004000100000000000000000000400005010000000000000000080000001000000001000800000000000000000000000080304000000040004010000000000004000800000000000000000000000000000000001000000000100004000000020000000000000010000000000000000202080000000000010000000000000000000000002000002000000000000000000000000000000000000000000000000002000001000000000000000000800400000004001044000401000040000000000080000000000000000000000000000000080100000060000000000802000400000000004080080000000004000000080000012000000000000000000008000002000004000800400000000022000000000000000000040000000000000140000000000000000000004400000a0000000000000080010000000008008010800000020080010000004000000000100000800000000002080080000000000080000008000000000000020000400040006090001000000000002046000000000000800000000000802000200080000a2200000000001000000000000000100000000000000001021000000000004000800000001000040000000000020020400000400000000080000000000080000004000000000000000000000000000000008000000000000002400020004000000024800000000000002000a000040000000000820040000000010000000000000000083000000040000000000000000800000000000080000002000000008000080000000000000000000008000000008002000000040000000000000000000000000400000000000000000000000000080100000000000100080000004000008000000400000000004000010000020000010000000000000000200000400020000020006000000000000000000000080000000400000000000080000000002001000000000201004000000000000800000000000000000000000000000040000000002000000404000000002000000000000000000000000000020080000400000180000000000010001000004000000000200000000000002000000000000200000000000800000000060020005000000000000000000000004000000000000004400000002000001400000000000218000821000010006000000000000400010020000000000000000000000002600100000000001008000000000200000000000200000000002000014400040001002000000080001000000010000810000000000000000004900400040000000040000000000002000000000000000000000000000000c0000c0000000000080001000010000000000001040000000100008000000040000000000100100a00000a000200000000000000000000000000000000001000800000200a000000400000000000100000000000020000000000100000000000000000300000008000000008000000000300020000000000000000000000000000000000000100010000000000000000004000200000000000000010000000000010000000000000400880000000000000000040802000000000000000c002000001080000005000000200000010000000800002000200500000000000000000000000004000000000000000000040000004008200080000002000800000000100310000008000000000020001000000000088000000000010002800000000040000000000000200000000000000000000000000410001000000000040104000000000000804000001000000000401100000080002000008000000000080000000000000000000220000000000000000000000000400040000008000000000000002400000000000000020000080000010000000804000100000800000200000000040000000000000840000000000000100000880040020008804000000000004000000000800014000000010000000004020000000200000080000140000012000000000000800000840000000000000000000400000000100000001000000000000006000000200000c00200400000000040080000001000000000000001000000000040000000004000000000000400000000400000000000000000300002002000000000000008000000000008000000800000100000000000000880000000800008000000000800000000000000080000000000000000000000001000000000000540000000000000000c200000000100000000000400000000000080000000004000002000000000800080000000000000000000000000000000089004000004000000100020100000000002000000000000000080100000100000080002000000000800080600800000000000000001004000000000020008200100000002020080000002000400200800020000040000400200000000090000002001800200008000000040400000000400001000000000000600020002000000000000000002800000000000008000000080040000000004000000000001000008000000020100000000018000044002800010000100000000000020000000000000000000000004402000000400010000000001002000000000300000000080000000200201000000000000800000044000140200000000020000000000800000000000400200000080008000000000000010000000004900000020000000000000008004100004000000001201010200400000112020000000000010000000000000000000040000080000000000000000000000000004000000030000000000000000000040000020000000120000000000020000000800000000200000008004000000040000002000000200000000400000000001001000c00000020000800042000000000000000000000000000000000000000000000000000100000000000000008000000040000000000008000000000010000008000600000000000000000000004100000000000000000080000080040000000002000004000000000400000000000000000000000000040801000800000100400104000020000000000000000100008000012000000000000000002000000000800201000000000008000000000000000000000800001800000000004000000000000000000000000100000000008100082000000000000000000000000000400000000000000000000800090004002000000700000000040040000000000000000000000000000200000000000000000000100002000000000000010020000000000000004000000000000002000000008000010000000000000000200000010400000000200000000000000000000004000000000001000020000010000001002000000000000000080010000000000010400000000000000000000000000000004000000000200000008800000000000000000200000000800000000000000000000000000000020000000000000000400000000000010802000000000000000000000000000040000020000000000000000000000000000000000000800000008001000008000002002440080000208000000000040020000000100000000800000041100000000000100000000200000000800080000010000800100000000000010000002000080000800012000010010000000000000020000000010000000000000000000000008800001000000020000000002004200000400000001180000000000000810000000000000000240001020000000001004010000000000c0000000200000040004000002004000400200008000000000001200000000000040002000000000000010000000000000000000002400000000000000200040000000008000000040000040402000000000000000021000020000002008000000000001000000000000000000000000000000002020000080000020000060000020000000000000000000000080002000020020020000044000050000000400a000000000100400000000040000000004400002000000000000000000008000000082000200800008200000000000040000000000000008000800000000000000000000000000002000009000000000000004002000000004400000004000008000000000100000000000c104000020000000010000004000000000000048000800200a20000008008000002000000000000010000000000000000000000000010000000000000041000000000008444000020000000880000000400000000000000100000000000022000000001000100000000000000000000000000000000080c0000000000000000002402000040000900000000010000400000000008000000000000000021400000000000000000000000000000200000000008020000000000000000000010000020000000000044000000004000428000000200000000001408000001000000000000100000000202040000000000008000020000001000000000400200000200000040004000000000000100000000000000000000000008800000000000000000000000000000000000000020000000200000000001004000000200112000000000000000000000040001000000000000004000000400000030004000000000000010000020000000002000084000000000050001000100000000000000000300000082000088040020220000000000000000000000000100000000000001000000044000000040000000010000000000000000000000000100000000400022000400000000088000000100011020000002000000000000000002000010000000000a000000000800000000020000000004100000000080000400000000000000008000004000000000100001000000000000220100000004000000000000000002000000000000008100200002009004000002000800080040000000000000008000040000000001800000000000000000000000000000000000000020000020100000004604080002000081010000080000200000000840000000000000000100000000800000000000008000210000000000000000000000400000000000002000002000002000000000000200000000000200200000000010000000400000000001050048000020004002000000000800000001100000000002000000000000000000000020000000011000020000000000800000008000200004000000000040000000000000000000500000000140080080000000000000100002000000000000008018000000000110000000000000000100024000000004000000000008000000009004088000000020000020000000000004000000200010000000000000060000000000000000000000000000040000400000000000011000800000000000000000800100100088000020400000000000880000000020010000002100004000800000000000000100000000001000008000002040000000000200010000000000014000040008000000000000000200000000000001200000000000010000000000000000000000000000000400000000000480020000040000020000010000000000000000000000000010000000000200000400002000000408400005000000000010400000000002000808000000000001000000000020004000080002000a800000800000008000000000000020000000000000040000400000000004001004000000040201020102806000000200000022210000801000008000020000001000000000000000000000000008000001020400000000000001201001000000200000008000000200000000000000020000880000010000000000000000010080000000014000000000010000000000200000000000000000001000040000040002000000000008800000000000020001000000004200008000000040000008000000000002000000004000020000004020000004080000100000010a0040010001200000000801000800001000000000000000000008000000000000000020000000000000102000000000000000000000004000000000800010000004000002000000000020000000000040000000100004004200808000800000000000002000000000000000000000000080000020000000200000000400440204080000012000100040000400000800000000000000000000000004040080000000000000000000000004000000000000040000000010000000000000000208000000000000001000000000000000100000028000000000000220000000000004000000000000020040001200100000800000000000400008000011000000400000000010040800000000040000000001008814000080080040000000000200800020000000000002000008000802100000100202040080000028400000004000000000000000001000018000000010000000000000000000000000100000000000000000000000000000008000000000020020040000000004010000000000000000004100000040080000100000000040000000000000081000040000008400000000200100800100040000000040000000000002020000000004000000000004000000001004001000800000020000000008000040000000008a0002000000400020000000000400001900000000000000000008004000004004000c0000c000004000010000000040000000800000002100800008000000084000000000000000000000000000004004000000000230000000008000000000a0000000000000000080002050800000000000000000000801000000000020000180000000040000000000000110000000000020102000000020000200800000240000000000000000c000008001000000001000000100000800000000400020001100080000200000008000000040000000000000800440040000080080000000000100000000000008410000000040080000000000008000000000000200000044002008000000100008000040000000002021000800000000000000000001200000000008054a000000010018000000800000000000000000000000800002000040100000002000102004c0100012000000040010000800000000010000000000000480000000080004000000400000009000080000000020000030000004160000000000200100000080000020000000000000400000500000000000000000010000003000000002020004000080224000000000000000100800000200000000004004000000001000000000000200000000400010000000100000084002000400000000008882000000101000200001000000000200000000000000000000000000000000000004000000002000100000800000000000000000002000000400000000000080080012000000000008000000800400000000000000000002000000000010020000000000000040088000000010000000410011008000400000000c0000000100000000000000000080000000020002800400200080008000000010009000000000020000000000100080010000000145200000080000000001000000000000000000001000051004100004000100800000000020000000000009000025800000022004840000000000000004000040000000400000a0000000020000001040002000200007000000000000804080000000058001200000008140000000000028800000000000000000000080040021000000000000800082008400000400000000000080020000000020000000000000081006000001090000000000000000000002000000000080000000400000010001000002000800000000400000000000000001000100000240000000000020800000040200102280000000000020a0080000000010000080000800800400000000000000300000000001802000200310004480100000004c0000000000000100000000000020004200000012c0000000000000202000000000040004100000000040000208000600100008800000100400100000000088000000000001200008004001400000000010000000000002000820200000001001000300000000000800402000000002080008000000400000100020000800000000080002080010010001400000020000200000000100000000000448001040000000000008000800020000020002000010380001400000000200000000098240000200401000000000000000000000000800000000000002040080000002400008000000000000000000000000100000000018000040000000000000000000000002000000000000000000420000008000000000000020000012000004001000000020000004090000000004802010000000002200000200000010008000810020040000900080000100000000000000200010000000000000020c0841004400048002004000000320400800000020000000080000200000000800000800c8000000012100004002000000000200000000000024000002000440000000000008000000010000020000000400000000400000004000000080000000000000000002000800000000000000000202000000040200820000000000100000000000000040000000002000000010000000020100000010008000000800000002000000001000040000000000100000800000000200100000000000240000040080000000040004200808000000000400000000020000400004000020108000000040000020000000000000c000000000000000040000000000042000108040000100002000002020000100000400324020000004000000080120000400010000000000000008000000000004800000000000000000000000224000000000000800008100000100000000000040001002080000000000100000001000000000000000000000000000000000000000400011000010000000000000200000100000000000000000100020000402000000000040400000000002000000002002001000040800000000001000000100008024000000000400800001890000000020000000010010000000000000000000000010200000000004000800000000040100000800000000000000000000000000000000002000000000100008000008000001000000000000000010008000080000020042000000000200401000080201000000000000510000004000000000000000000000000400000000000000000080000004004042000002200000118000000800001000000000420020000000000000000000000c0001000040000000000000800000000000000104000020008000010001000000000000400c20020000080000000000008000000006000000000000030000000000002000008000000000000040000000000080000000004000000000000000080008008000000000000000000000000000000000200000820000008000004041000000000000200000020000000000000000000000400000000000080000000000000000080800002080000000000000010000000000082000000000000000000000000000100000000000000082000001000000000000000000000040000000800000800100000000000000010008000001001000000000200800100000000000000000000020000000200000000002200000010000001080000000000000208000000000040904000000000000000800000000000000000000000000000000000004000000001000000000000080000000040000000001000080000000000210004800000084000000404000000020000000001000200020000000100000000202000400000000000080000000000000000000040000c800000000000000000040000000000000000000004000008000000020040000008000000000000000000000080000000000004000008002001000000002000000000500000100108000000010800000020000000020800000080000002000000000000400000000000080800000000000000000000000040000500000000000010000000000080004000000000000000400020000000000000000000000000000100000000000000000020002000112000000400000040000002000008000000000000000000000000000000000000000000000000002020000000400000040000000000020010000000000080000000000000000000000800001004008000400000000080000000000000000400000000000008000000080010000000004800020000000000000010200000080000080000000040000004000010101000080c6002008001000000200800000000400000000000000000400000000000000000040820000010022002002000000008400000000000000080000000001020000000008004080080000020410000000004000000000200000000023000000010000004000000004000a000000100000000000400000c0000400002010000002000000000000400000400000801008002002000300000000020000000200000000000000000000000000005010020000200010000080000002000000200000000000000000000000004000401000000002000200000000900000002000000000000c00020000000000000000000000000400000000000000000000020000400000000000001000000000000220000000000000010000004000020000000010000100000020008000000000000400400012000400000100000000000000000000200000004000000010020000000000000000000000008000000000000000000300000000000000000000000010140008000000006000000000000000000000000020000100000102004010000000000000000044800020800400000000000000000000004000000000000080000004000802000000400000000000100002800000081000000000000000002000000020080008002000000001000000000000000800000080000002000000000000000400000000400000180100050000800008000000000000000000000800800000002020000040000000000000001000000000000000000800000400000000890000800000000040000000000008000001000000000000200000000021040810000800000100000000200000000000201000008000200002000800000800808000000000000000000004000000000000000100001000000000400004000000282000800000001000000000000001000002000000000000000000000440000000004000020000001100000000001000000000000000000000000000800000000000000000000800004020080000000000000000000000000000000000000000000004040000404000000000010020008200000000000000400200000000000000000080000000001000000000000000000000500002008008000000200000000000000002800081000000002000001010800400000000000001000000010000004000000000000040000000800000008000002c008000000004000000000000080010210000000000000000008000010008020040000200800000000008000000000000000000100000000000000040000000000000002040000000000044094000000000008008c0000000000000000010000044000200000000000000000080000020000000000001000000000000000200200600000000000000020000000000000040000002000000000000000020000000000100100001000040000202000800002000000140000001000000040a0000000000000000000000000000800000800400010000000040000000804000040000000000000000000000000000000010000000000008004000001040000000080000000000002000000000010480002000000100011000000000000000000000000000000000000000000000002000000000000000102000000000100080000010100000000000001800000000000020410000000010000020000000000000000000000000000000400000220000000400080000000010000010000000000000000000000000000000000008000008000000000800010000000000004000000000000200004000000000000000040408000000080480000000000000000000000800000000000000040000000000800000000000000200000080040020200000001c00000000000000008000480000000010000000000000010200880000000080001010000008040000000100000080000200010000100000000001000400c040000000c020210000000000040100000800020020020002000000000000422000000000040000000004100000000000010000020000000240020001020008000000004000040080000800000000000104014000000000000000000200000000000000000000000008000000000022000000000040008000200002411080000001000000200000000800000000002000064000000010000080080000000010004000000080000000000000100020004000010024080010000000410000000000000044010040200010000000000080000004000000010000000000000000020000000a01000000002002080040000000000000000100000000000600000000000000000000804000000000020000000000000080008010002000001000000000000000080800880000102010040000281002800000000120200080000400000000000000008000008040400800000020004000000004028000000000000000000004000020020200012000000004802000000100120010000000000000400000000400000000400000000000080000000000000000080000000000000000200000000000000800010000000100000400002040000000000100110000002000020000000400000000000000000000000000100008000c000000000000000000000000000400000000000000000040000000000000001000804000000004000000004001040000000000000200000080008004200000080000004000000050000000300000000000080880002000000000000000000000000000020000000000001008000000000000200100000000000040000200000010200010010800044000000080108000000000000000400001000000000000000000000000020001000000000800000008000000000000200000000100000000000810000000000000040000000008008000000200002000000090002008000000000004000000000000000000000080000000000000000000000004000010000000000000000200000008000000000000000000840202000000020000004000000000080004200000000000021020000001001000000000000004180000000000800000000000000000000000000000000802000004000000000000000000040000000000000044010000002000000000000010000000000000000100000000000000000000000100000000000102000080000000000000000000000000000000000000000000000000000000000400058000400000008400000000000000000000040000000000000010000000000000000040000000000000000020000000002000000010000000000000000000000000008100000000000000000088090080000000000000000000000000004400000010000000002000000100080000011000000100000000001020000000050000000020000002000000008000002010000000000000800004080104000100040000000000000000000004000000000000000088040020002048000000101008000000800c21000000000001000000000000000000020040080000004020001000000000180000808200200000000000000000000800200000000000000000000040208000000400000000200000800000400000000000101000002400030200000000040080140000000011024000000000000000000000000000000000000030000000000010880000000100010000040001010000002400000210000009000000000000000100000c000000000000008001000000000002000080000000000000010000008600000000000000000010000010000000c00000000000000000000000000000000000200000000000009000000000000028004068000004000000000048000200080000000000201001000000000000000000000000000000000004000000000001000000000800000000000022000000000001410000000000100000000000000010001000000000000080000000000000000000000000080000000020008000080010000000000000000000000000200000400400000000000002000000008002000004000022000000008004000000000000000400000400400400080000000000000000000060002000012002410000000000000a00008000000800c000000400401020000000000000000000000000000000000800000000000c000000000100000000808000400002400400080000004100000000200030004000022002040010000020000000000104004000000000000000800202000000000000000800480080000000000000000800000000000000000000002000010000600000000800000000000041000000002000000000000000000000000000000600200008000001000000000400000000200008000021000000008000200000004000000000002010000000000002000000000000004000000002000000000000000000001000000000000000000000000002000004000000000000000000000000000000004000000000000000000800080000020000000000000000000000000000000010001001000000004000000200000005000040000000004000000000004040000000000800400000040000080000000000010020040000000200000100002204000000000000000000000100800000080002040000010000000412010100000002000000080000000020400080400001000080
private def mask2 : ℕ := 0x0
def H1 : Prop := ∀ i<524288, mask1.testBit i = (R86RankSplit.branch 1287651327 4 lowWeights highWeights (1287127040+i))
def H2 : Prop := ∀ i<524288, mask2.testBit i = (R86RankSplit.branch 1287651327 5 lowWeights highWeights (1287127040+i))

section Proof


private def parentMask : ℕ := 0x40000800010000000040202000081000010208100200000000000000000000000400000000010000010000004020000000000040040000100404000000000000000008400000040000020000000000204000010400000000000400000000040000200010001000000000000022000810000000000000000000008000000080100000408200000100000000020008000001000000040000000001040040000000000000080000000800000200000000000050100080004000100200000001020100000000000000020000000101000000000000000000000000000100000000008000480041000000040008000000000820000208000000000000010000000000040000000000200000000000000100000000000000000028000001000000020000000040006000000000000000000800000000080010000020000000401000000210200000000000010000400000000000000000000a100000000000000000000000002000400000000000004220000110001000000100000004000800080000800020000000400100000040000004000000000201040000020040000000084000100001000000020000000000000000000000023020000000002040000000000200120000000000020010000000000000100000000200000000000020000000000800000000040000080000100200100000000000000000000080000000200000240000020000000000000000000000000000000000000000000000800200280050000000000040060000000100008000002000000000040000004000100000000020080800200000020000001000008100000028000000000040080002104000010000000000c0000000000000000000001000000000810000040000000000000000000000000000000002000002000000000000000000000000000050001000000100000000020000000000000400000000000000000000000000020000002000000ca000000000000000000008000000000000000000040000008400000000000000000000002000000000000000000000000020000400800008080800000000010080000000000000000000000000000001000000000000000000000000001000000800000100000000000000000004800000004000020000000000000000000000000004000002000000000800000000000004000000000000080000000000000000000000000000400000800000000280000040000000200000000000000800000000040100000000000000012000800000400000000400010040008044000001200000000000000000000001000808000000002000000004000000400000010000080000402000008000001000000000000000100000280000080004000000000000000200300100000000004004000000000000080000090000000008000000100280000000000400000000000080002040000000000000000000001800000000000000000002030001000000000000008000000000000000200000800001000001000000000000000000040000000000001000000000800000000000000000000000000000002001000000000000020000000000000000000000000000000000000000800000000080010000000000000000000000000000000000000400000000000000000000040000240400004100000000000000000000000000240020008000000008000000000000000000000000004000008000000000804000000000000020000000000400000000000000000005000000000000010040000000902480000000000100000080000080000000000070000000000000000000000200008201000000000000000002008000080000000004004000001088000000000000000000000000001080000000000004000000004004a000002000000022000000100004200100000000000000000000000000800000000028000008000088000101000400200008000080640000008000000000000000000000000000000000100000080000800200000000000001000000400000000000100000000000000080000002440001000000000000000000000000000300000000400000004800100000000000000000000000000000000000080020400000000000000000000004000000000000001000000000000050000000004002110008000800020001000000000000010000000000000000000000040000000000000300000000020000000000000000100000000000020000024000000000000000000000000000000000000002240000000000000000000000000000000000000400000000000000000000002000000208000000000800000000000000000000500000000280000060010000000000091000000000000080000000000000000000000800020000004000000080000000000014008001000000400000100000000000100000101000a00000200000000000000000000000000000400001101000000000080000000000000000000000000000100040020000010049008001000000000000000080000001000000000000000010000000400200040000000000008000000000000400c010000008800800002000000000000000900200000000080000002000000000000004400000004000001000000000000200000102000000040000000000010000000008000000002000300000000000000000000006202000040000700020000000000000008000000082000000000000100000008000000000040000000000000400000000400000000000001000440000000000000080000080000020000000000000000200000020800000020008022000000000000400040000000000000000000004008000000004000000000000000000000000000000000000000000000000140000080000000000000000000000400008000000000000080010000000000000000000100000000000000000400000020002000004000008000000000000c00000000008000000000800000000081000001000000004002000000000800000000000080000010040400010000001104000000000000000200000000000020010000008000000400020020400800000024000000000040040000000000000000000000001100080000000000000000000000000000000000100000104000002000080000000001000200040000084040000000000000000000000000000000004000000000000000500000000000801000006000000000000000001000000060000000000000020000000400000100000000000000800000000000000000020080000040000000300000000000000800000000000110180000000000000000000002000000000000000000000000000010000008000000000000000000004400000101000002000000609000001000110000000000040000000000000000000000000000300020080000004004000000000000020000000000004200050000000000000000000000001000000400000000500000000000000020000000000000080000000100010000001008000000010000c000000000004000000000000000000000000000200000020100000000000000000100002000100000000000000800000000000000000100001000000002000000008000000000002000000000000080800400000000000080000001000000000000008000000000000000000010080100040000000010000000000300000000000000000000000001000001000400000000000000000040004008000080000011000022000000000010000002010000000008000400000000000000000000000000000400020000801008000000000000001002000000008802000000000000100000200000002000000000000020000000010000000000000004000020000010000008000084000000000000600000000000001000000080000000020000002008002000008000000008000000040001000080200030000800000002000000020000800000000000400000000000400000000800200000004010004000010000000000000100000000200010010000000000000002000000000000088220000000011000000044000000000000000000000000010000002100010000000000080040000000000008008010000000000008000000000000020000000000004000000000000008004000200000000000000020001000000200000000001020001000000004000000000000002400002000000088000000000002002002100000000000004020100000000000002000000000010000000000400100000040000000000404000000020000400000000000000020000000004004000000000000000120000400000000000000000800000000000000000000000020020000000101020000000010000000000000000000000000000000050000024000000040000000100008000000000000000404008000a00000022002000000001000008100000000001000000000000004000000000000110204021000002000000000020000000010040000040041000008080200100000408000080500000000000084000000000000000000000000000000000000000000008040000080000000000000800000040000000000000004011004010000000000000200000000000000000001800000000000000000800000000000004000000000000400121800000000080000000020000000000000000200000001000080000080000000000002200080080000040400020090000000000004080000000000000002000000000088000000000000000000000080010000100000000000000000000000040000000000000100000000020020401000000004200000400000000000000000100004200000042018000801000800044000000001028000000000000000100000040002000000000000000000001000000000200000000000000000000000002000208000000000000000000000010000000020000000000000000000001040040000000000000000000008000000000080004000000000000001401002000000400000010000000000001000000004000004000000000000080000000001000000400000000000000000002080080002100800000040008000000000100000000202030410000000001000080000000000000000000010802000000002000000208020000010080a20000802040104800400310000000000000000000020000000000400000000104000000080200000000010000800000000000100010400000000000088000000000000600000080000041000000000000000060000000000000000000000000000000000000004000100000041800000000100c0000000000000000000000080000000000001200100002000000000080040000004000000000440000000400000000000000001000000000000004000000000000800000000088000000000010000000000400100000000000100800000000000000000010000000000000000000000200000004000080000000000000200000000000040001080000000000000000000000000100000000010000400002000008800020000000080000000030008001000000008108000000000000000000080000040000000000010104020002000140000001000008000000000000402000000080000000000000000000000008000080000000000008000000000000200200001090000000000020001200048088000002100000000040000002000000080000000000001000000000004000010000000000001000001100000000000104000800000804810000000000800400000000000000000020088000100080000000c4000800008000100008240000020000000001000010000000004000000000000804000200000000012000040000002000000002000000000008000000010000000004004000000800000000010008000000000000800000000000000000000000000020000001020000000084200000000000000000000000000000000000000000000a000004000010220000000000004000000002000000000000000000000000000000000000000002000000000000004000800040000000000000000001000002000000000000200000000000000020000000000020000200200000010000000004020000000000000000000804000008000000000000000000800000000000000008000000001020002000000800000008000400000401000000200001008000000001200000020000004000000012000000000020000000000000200000080000000800000000006000000200400000000080100000208002000000000000400000000400001000000000002240000000000000081002000000000000000000000000000000200000000000000000001000200010004010004000000000008000080000000040000000000000800800000010002040000000040408000402000000000000100000000000400400000002001080000000080200001000024000000000000000400000200000000000040000000000000100000000000000000000080000000000000002000000000000000000000001000000020010000000000000000800000000000000000000000000000000440000010000000000000000001000000000100000000000000000000040000000000000000000000002000000000000000000000080020000000000100040001000810000000000000400000400000004000000000000400000000000000004002000010404080000000000000000010000000000008000000000000000000000080000004000009000000001040003000000000020000806000000008100000000100000000000200000000000000100200000100040000000000010000008000000008100000040000008480000000000080600002000000440002000080000000000000000000000000180000400000000000000000002018000000000800000200000800000000000200040120000008800008400010110040002000000000000000001000000000000000000004000000000000031000100000000280000080000012000000800000000210000200128001004000802010000000000000020010000000000000004000008050400000000000051020020000008000000000000804080000000000010000000000000000000000040820000000004000600000000020001002000000000200000000000000000000000200001000000000000000204000200000000000004000000000000000000200000000010000004000000000000002000000100001000204000000000800000000000000000000000000000000100001000000000000000004000000000000000000000000008000000000000000000040002080000000100408000000000000000000020000000000000040008020000000000000000000000000040000000800000000400000100000100000000100000000040020020000000000000000010000000000001800002000501000000000000000000000000000800000400180000080040000000000204000000000000000000800000000000000080000000000000200000100000040000000000000000000100400000000000000020000000000000000000008000040000200000000000000000000400000000000000400000000040000000000000000010000080000000180000000000000000000000000000000000002800000400040004000040000100010000001020000000401000240000000048080000000000000000400000000000000000000000000000008000000000000040000804000000410000000000003000000000000000000000000012000000000002200000000000001000080010000001000000400000000000000000000404010000000002000000000000000000000010000000200018002800000000000000001000000000090004000000000020c00000080000000008000000000000000000c00000000004080000008000000000000000000000000000000000000400000000002045000000000008300000000001020000000000000000000000000000040002000000800020400010800000000008002008010000000000000000005204000000400040000000000000004000004000080000000810000000000002000000020000010008000800020000480002000000800000410000000000000000000080100000000000000000001000008800040200000000000000c080400020000000200000080000000000000000200080000000024000000000801000000000004000000000000000008040000000000000000220000000000000000000000000000024002000000000000000000000100801000000000400000000000080000000008000001000000002600000000000000200000000000000001000800000000000000000000000020400000000080000000000080000800000000000016000000000000400000000800000000000000000030008000000000000000000200800001004000000000004010000000000000000008008000004800000000000000000004000000000000000000000000000000000000000001000100000000000001000000000400000000400000800000000000080000000800000000a0000000420018000c008000000000000000000008000000000000001084200010001000000000000004000101000100000800000000001000000000000040800400100000006000000800060400800002000400000800400000008004000000000000090000000040010080202000000000000000000000000200000040000001002000000000040400000000000100000050010020000000042000000000200000000200000000000002000000020000008000220088004000000810000000001000000100000010000080001004000000000008010400000000002080200010010000000002200000000010000800000000002000000000001000000000080000000000010000202000000000000200200000000000000000000000000008000080000004000004100000000000000000000040c0020008000000000000200000000000000200400300000008000000010000000040000000c0000000000000000000000000000000400000080820001010040000001200000000400000000000800000080000000400400000000000001020040000001200104000000000000000000000010000000000448008000200004000000080000000000000200001000002040040200004080000080000010000020008002c0200000000000000000000000000000000000000000000000000000000008202000210800000000000800008004000000000000000000000000200000000002001100080010010008000000000001000000000000100000000000000040080800000082000200000000000040000000009100000200000000002000001000000000000000000800000000000000000080000000000000000800000000000000200100000000400000000008000c0000000000000004010000000000000000000000000030000000000000000008000000000000002000000000000000000000000000000000010000008000000802000000000010080000800000000000010000000000400000000000000000000000010001008001000002008000400000000000000002000008000000000001800000000000010020000000000004100100000000000000000000000000030000004800070040000000040000000008440000000000004400000400c80000000208000000000000000000200000000000000002000000000040008120000000081000000000000000000000000000001000000000100000000000000000020001000800000400200208000400000090000006000002000000000000000000000200000000100002000000000400000000100080000000400400000001000810000800101000000400000024020000100000800001800000400040000000000400110001000000000000000080420000000000000000000000000000000100000000000000001000000020800000001000000001000000c200a00600000000000004000001008002440000000180000000000080040100000000000000001000001040001002002000000004000000042000800000000100000000800020000000026000008010c4040000000000800000100000000000020008000000000108000000000600100000000000000002008000000000081000000000004000100100000090000008000002200000000005040000040000000000000000000400200000000000000000000008100000000000000000200c002400000000000000000000000000810000008000000401000001000000a000080040004008000008100001200000001000002080000020008008040000000003000000000000010000080004000000000000000040004001000000010800000000100002002000000002000800004000000000002100010000000000002000004004000100000000040000000008000001000000000400006008040000400800000002000002000000800000000040000000200002000000000800000000400100000000470000000808000000080000000410000000000000008200100800000000900100000000180000800000080008000000000000000000000080000000000000100000000080000020000000000000000010000000000000000000000880002000000080206000020000040000048000000002000022004000000004002000000000000000000000000000008000000000000000002000000080008000020000004400000004000000040000000000008020008000002040000000000000000000000000000001000000001100020000080000000000004000000000000000009000000000000000800000800000002000000800000620000000000400000000000000040000000002201000000001000000000000000000000000000000000000000000000001000200000000002008000000000020000000000000004200400000200000000400080000040000000000080000200200000000010000000000000008200400000000000800100000008100000002000000200100000000000000000002000000002000000000400001000100000000000000000000000000000080000c002000000002000000000000008000000100001400000000a0000000000000002000000000000000000040010041080004004000040006001002000180200000000020005000000000100800000800000000000800084000000000000000000000000200000000400000080080041880000000400200000000000000000000840000000000001000000000108000000000080000000000000000000000000000000000000008400800840200000400000000000000600000000020080000000000000080000001000000000100000800008000002000008000088010040000000000080004000020000000000000000000000000000001040000000000000c00020000000000008000000000000000000000000000000082000000000000000000000200004410000000000400000000000000010000000000000000000000000010000002008200080000002000000000000000100000000808000000400000000008000000000000000001000004000000000000000030000620000000000000800000000100900000000000000000000000004000000002004000000000100000000000010000000000000000000200100800000000082000006010000000000000101080000000048000000000600000080000081000020000001200000000000010000000000000000000000440008000000000000000000000000000000000000000000000204000000040000400000000000000000020000800000080108c00080000000040000000000000000000000080000000000000010400400000809040081800000000000200000000004000000000000000000400000840200000000000000040000000000002010200000000000000008020000001000000000000000000000080000000002040000000000000200000000200000000000002000084000000000000000000200000000a088000000010000000000000002000000000000000000000000000000001000040000000000000000001400000000000000000002200010000000000000000180000000000000000000001000080000000000000020000010000000000400001040080000020000002000010000000000000000008000000000000030004080000044000002400000000000100000000000000000000000002000104000000000000040000000000444000002000080000040020000000000000008000000500400000000000010000000000000000011800000000000044001300000088210000800008002000000000020000000140004040000000001000000000000000000000000000000000210000000000020000000000000080000000800010010000001000004000000200000000020004000000000000000000000020000000000050200000000000000000000400000000000000000000000004000000020000000000000280000000088410008000000000800000000000000001000000000000100000008000000001100002000000000000000000000000000000301000000020000020000004000000000000000040020008000000000088000000000000000000000000000000002000000002000000000000000008000000000000001000000040000000008000000000000000000000000000000001040000800080004000000000000100000000000100000100010000000010000000002004000020000000000100200000000000000000000002008000800010000020010000000104000440002201000008000200040008400404020000000001000020000020200000000000000008000000000200004020000000000000000000000000000004000000000010000000040000004002000000000000000820400000001000000002010000000000000108000000000000000000000004000000000000000000000000000800000080000000808244000000c0000000000000000000000000000000000004000000080000000820800000000000008000020000100000000000000000000000000000000840000080004000000000000000000000000001000000000000000000000000000102000000400000208000800000013000000082000844020000020002000000000000000000000200000080008020002000040000000000000000000000000080000100100000000800000402000000020090000000000002000080000040000000000800000000080000000004002000000000000000200040200000000000000001000000000000000800002002000000000100000000008000200040000000010000080000000002000000000000000c008000000001000000000020020408040080000000000000400800000000080000000080000000000000002000000000000010000080000080000000204000001000800012000000000000000000000000002000000000028000000000080000000004400000001140020000000008200200000000050001000400000410000000000080004010200000000000002000400028000000008000020000000400004000000000020400040005000000000100000000200800000000000080000002000000200000002000000820080008000100000001000400000010000020800000004004020000000001004000000000000000000000100000020000000000002000000000000008000000000101000000040080000000000c0020000008000004200000000040200000000000000400000000000080000000000000000080000042000000040000040000000040000000000000001000001000118080000000040000000000000000000000001000000000000000000110100000000000000000000000000000200004000000000004000000000000000004000000400000000000000000000000800000000020040000000000000020000000002000000000100100000400000800000001000000000000200000480000000000000200800000000000082800000000008000080000000000000000000000000800000040020000000000001000001042000000000000100000000000020000000000000000000000000000110000000004000400000000000080000000000020000000000000010000000000000000000100100000040040000000080000000000000000000000000001200000010000000001000000000000000110000000000000400004000110000000000000010001002000008000000000000000080128040000080800000000040000000000000000010040000000002008c1000001000084004c0000000000080000400200000008000000000000004000000000020040004000080000000000000000000000000000200000400008000000000000800000000000002400000008000000000800000000004000400000200010000000000002000004000100800000000000000000000000004000000000000600100000000000080001000008000a1000080040004000000000001000c000000000000000000000000000000004080000000002000008000000000000000110004000008000000000000800400000021000000000000004008000080000820000000000000000000000000000220020100001000000000000001000000020000000400000000000000000000000000000000000000000000000000000000000000000000000004020000010001000000210008000200000000006050000000010000000020000000000000000000400000000048000000000000000000000000000000000000000400004400000000004040000000000010080000000002000080000000080000000020000000000000000000020000000008080000000000800004000000100000000000000000000000088000000000000800000000102000000000010008000000040a0100200800010000000000400000000020000000002000000000010000004001000008000000000000020400000010004000000000000002020000010000020010000002000000000100010000000000001000080000004000400000000040000000004001000000000a00000100000020000210000008100000000a00000000000008004000100000000c000004000000000040800008004000104004008010221000000002000000001000000000000000000000000000008200000000000000000400800100000000000000000000000840000000140000000400000c0000000008608000000000002000000000020000000800002000000000000200000000000000001001040000000000002020000004000000180000000010000000200000000000000080000100000000000000000000000000000000000142000000000002410000000040080400000080000000000000400040100010000000000000000084000000200000000000000000000200000000020000800000240000360000020000000140000000000021000000000000000080000000008010000201000000800000000020800000000410000800001000000000100000004000000404000000000001000000028000200000004020080000000084000000002020200000000008040000000001000000008010000000000000080000010100000000000020000000008008888000010000080000000000000000800200800800800000101000000000000000000000000100000d00040000000000002000000000800000080040002000000000018400000000000000000400000000020002000040000000000002000000000000000000200000008000000000000000200000000000000020000018440000100800000001000000000000000008000000000000004000000020000000000000080000000020010004000000000000000000000010004000004000000000002000801000000000000000000000000004800000000000800000000000000420012000000001000000000000200400000000000800000000000000200000080000080020000000000200800000000000000000002000000000000000000000002000000000000040000000000000000000000000000000100000200020000000001000808000800000000000000000000000000003000000000010000000008080010000001000000000001000000000000000800000100000000000000000000000000000240000000000008000000000000000000002000000000001080000000000100000000800000000010400000000000008000000008000000000000000200040006000000000030000001000000100100000000000000000000004010001002018000000004000000000000800000000044004000000000102008800000000000000100000000400001041000000200000004001000400000000000100000000000000400002004000000000000000000000100600002000000000000000000000200000000000002000000001000000000000000000000000080000000000000020000000000000000000000400000100000000000001000000400000000002004400000010000800000000000000002000000000000000080000000002000000002001000000000000000090000000040000000000000000000000600000000000000800000000000000000000000000000000001000000000000008000000000000040040000002000000000200010000000004000000000000000000000000000000000000000000120000000008000401000000000081000000000000000000400080000008004000000000000000001000000044000000000040800001208000000000000000000000000000800800000000004000000000000000000000000000404000000000000c00000000002001002000000000200008000100000100004000020020000000000082000000000000000000000000000000000000000000000000400100000000000001000000000000040008020000000000000000400200000000000040802000180000100000000010001000000000000000042410080000000000000000000800000001080000000000000400000000000100000601000020000200000184000000000000000411400000000800000000010000000000000000000100000000000000000000400004000000000000000000100000000040000000020002000000080001400000000000020000000000000000000000000100080004200000000000000000000010000080000000040003200000008000100800000000000000000100000000090000000000000000000000020000400000000008000400000000000000000000000000000040000000000020000200000000000000000000000080000000000000000080400500000000000000000000000002000000000000040100000000000020000000020000040000400000000000008040080040002000010000000000000000104000000000400020800004000000400000010000000000082000000200010000000000000000000000000000000000040000000000000000000000000000800000002800004004001000000040000000000000000000010000000000000400000400000040101000200000008000000800000100000010000000000000020000008000000000000800000008010000004000000000000830110090000000040008040000008000008800000000000000000010000000000000800000000000000000000008400000000000001002008000011200800020001320000004000000000000000000000000000049000090000004000001800000002000020000200004000080000002000800000000000000000000000000000000000000000000010001001082000001080004000002000000800000000000004000000001040000000000000000000001080000000000000000020000002000000000000000000000000000000000000000041000000020000000000000000000000010002800000200000000000000000000000000000000000000220800040080000000000100000010001100400200000000440020000000200000000400000000010000000008184000000000000000000004000000200000000000200000080020000000000000000000080000000000020000008000000000002000000010000000010000000000000000000000002010000000000000001000040000000008000000000000020000000000004000000001000141000000000000400100000000000000080000000000001100000000000004004000010000000002012000000000400010000000000000000000400080000000400000000880008000000000000000000000000000000000000000004001001800000000004000000000008000000020000000000000008004000000800000000008002000000000000401020000000000000000000000000000000000000000000000000000004000000012000000000000000000040000000008000000000000000000400010110000000000080000008000000002000002000200000020100300000004000000a0000800000010000040000100009800000000400008000200000000010000010000000000020000800000040080004000000810000000000000044002000000000000000002008000000100000000000020000000000000200000001000000001800000000000000000000000004080000002000302000000000200100000000040000000000000000010000000100000100000000000000400000000000080000000000000000010000040001000020002000000000000080020000000000000000000000000400000000010000000000080000080000000000000000020020000000800000000000020000000010008408200800000004200000000000000000510800000000000000000000000040800000000000040000020000000000004000000000000000000000000004010000004000000000200000000000800040000040000000000000000000000002000004000420008000000c0000100000000000000001000000000300000000004000000000000100008000000000000000000000010000080000000000440000000000000000000000000000000000000000000100010100000000000000000040000808000000000000000000200000000000000000000000000000000008080000000000000000020000001080000000000000000000080000200020000044000000000000000000120000000000000000802000400200000040000100080040000000000001000000040000000000000000000000002000000000000100820000002000000000000000000000800000000000008000000000000a00000000000000000000000000000000010200000000000202810001000004000200000800200000000200000000000000400000004100000008000000008000000000000000000000000000000a000000000000008000000000001000002000000840000000008000084001000000000010000000041032000000200000000000001000001000000000000040000200000000001004100040000000000000000000000000000000000000000900000000000000400040000000000400000000880000400000000000000000000000000000008000004000000000000000000000000004000020000020000000000008000000008001000001010000000000000000020000000000100000000000100000201000000020000020000000012000400201000220020000040000100000000020000080000000000000000018040000000014000002000000040000000000208000020102200400000241000000000080020000000000000000000000040001041400000000000004100000000200800000000000001000000430000000000000082000000000010401000000000000004000000010000000000080003100000008000840000000000000000000000000800001000020000000200000000000000000000020020000000900000000000020210000400006000040000000000008000000010000000000208000000000000010000000000080000000000000000002000000018000000000000001040000200000000000000000400000000000000000000000000000000000000000000000200000000200200000000000810020000000900000020020000004000000000000000000040004200000000005400001000000000000048000008000000000000000002020080020020008000400000001000000000000000010000000000000000040200000000100100000000000020000000000000000000800000041010000021000000000000000000000004000004000000000010000001004000200000000000000800000000000000000000002000440010000000000000000000000000000000000000000000203021000000020000000000050009040000210000200000048424000002000100000000410000000000000200100400000004000010a0200000000800080800000000010110000000080240000010200000420040000900000000000100000000000000000000000200008000040000000020000100000004800000400100000000200800000000000000080000000200100000000000000400000012000000000000000000800000000000001040000280000002000000000000000000000080000002020000006080300000840000000010000100000000000020000001000000000000080000000000002000400400001000000400000000000800000000004000000000000000000040004008000000000000c0090010004050000000000000000000100000000280000000002000400000000000400000010000000000200400020000000000110001010000000000004000080000000a0008082000000000400040000000000000000400000800020000000000040000400000000000000000000400000000040000000000088000400008000000000000080000000000000000000001000000000404010000800000010000000004002000000000000000000060000000100000000000800000080e000000000000000040000008000000000000800000000801002000000000004c0000000000800000000000000000000000040000080000000000000200000080000042000000080000800000000040008000000008000010000000000100000000000000000000000100000000000080008000008000010000000020000000000004000000000000200000010000000000000000140000000000000000000002000044004000000000000800020000000000000400000000800000000000000000000000000400000018000000000000040000000000408000000000000000000000000010000000800020000000010000000000000000000000000000000080000000000000000000002000400000000021000000000804400000000000000002100000000000000000004000000000000002100000000000004000000000000008400000000000000080000000000000000022002000100400200000000000100400000000004008000000000000000004000000001000001000010000000000000000040000000000000000010000000000000000000000000000000000000000000000000000000000080000000000004000009000000000000000400002000000010000020000012000400000000000000000000008000010000100000004000000000140000000000000000000000000000000000000101000000018000000000000200000000000000000040000000004004100000200000000200000082005000000000000000000000000000000000800000000000000000000000400800000001000000000000000000100100000000000000000000000000004100000000020002c010000000000000000000000000000000000000018000001a0000000000100000000000000000000000202000000100400000000040000000240000900000000000020000000000000000000000000000100000000000000000000020000000000010400000600000100000000000000000010000000400400000200100000100000080004000000001000000080800090000000000000000002000000000000200200000000000000000101040000001000000300000000000030008000100000000008800400000000000090040000000000000080000000000800100000008008008000000000080000000000000000800000000001000080000100000800200001040010040080000000028000000100000000204000000001000000000000000000000000000000002000000000000000000000000000000000000001000000000082020100002000000001000000000000000200820040000000400000400000200400000000800000000000400000000000200000000200000000040000800000000040100000000000000000020000000000000000000400000000004020000000000000001000000000004000000000000000000000004000000008004400040000800200040000000001000000000000000000000000000000000000000000000002000020081000000408010000000000002010000000000001000000100500000008000800000000000800400018030000000001080000000000000000000000000100000000000000000000000000000002100000000010200000080000080400000000000200820000404040000002001000000001000000300008000000000000000002000000000000001002200100000204000000000000800088000004000000000c400000010000000000000000000200000400008000000100300800000000040040000028000000000080000000080004000000400000010040900200002000000000000000040000000000000100000000000020000000000000000000000000040000000000000000000000000000000000000404002000000000004000000000000000000000000800000080000000020000401000000100000000000400800200000000000000800100900041000000000700010000000000000000000000000000002040000100000000000000000000800000000000000100000000400001002000000004200400000001000000000020000000000001004000000000200200000000000000000000080000010000200001000241000040080008002080020000000000000000000000800340000000000001420000000000080080000000000010100000000000020000000000000082000000000010000000008000000080000000000000200000040000041000000000000000800008000000000008000000000000000000040000100000000000000000000100000000000000100000000000100000000000000000000000000000000800020000000100002000008000200000000000000000000040000000002004000400000000000020000000000200000000000000000000000000000000200200440000044804000000000120000000000000080000000000000000800000080000000050010000040800001000000000000000000001000000000000000000000000000000000000040010000000002000028000000000000000000400004000000002000000000000001040100000000000000080001000000000000200000000000060020000808000000000062080080000000400000000000000000100000010000000000000840000000000008000000000048000000000000000000000000080000001000008000000000000000000004100010000000000000000000000010000200020000080040004002200000008000100000000100010008000000000000000000000000001000000000000044002000200000c00200000000000000010000001004000000000500008004000048000008000000100002000000000000000014000000200800040000000800000008000104000000000000000000002000000000000000080800000000000001004001002000000400400000000000222010000000000000013000000000000000000000000000000000000001000000100000000001000000000008004008400000400000000000000020000000000080000000002800010000000000008100000000004000000000000000004400000002400000000000005008000000000204000000020000000000000000000000000000008001000000000000000002000000000040240000000000000000008020c000410000000020000000000200000000000000000000000000000000000001000c0000004000000810200004000200000000000020000008008104000000000000000000000000000008000000000800800000a00004000010041020010004000000002000000000001000000000000400008000000001000000000080200400000100840000400050001800000000000002000000000000000000000000104040000000000000800000000008002200000400000401000000000000010000050050000000000100008020800000000200000048000100008000000000000000000000000000040042000000200080000200000000000000000000010000000000000000060000000000000080060000000010000000000000000000004002000020000000000000080000000000010000000800000000810000010000400001000000000400000000200000000000000000000000000005200000000000000000000000010000000000000200000000000000000000000200000a00020000000880000000000000001c004000040000000000200004000000800000000000000000000100000004010000000120000000000000000000000002000000000400000800000000800000000000000000008000000200000000000000000001000000000200000008000000000005000200000000000008820000000012000000000000000000000200808100000301004000000000100000001000800000000000000000000008024000100e02004004000002408000000000401000000000000000000000000000000004000000000080000000140010000000000401000080040000800000000020000000008000000000000002801000000000400000000c000004020000810000008000002000000000000000000000000000000000000000000000000000000000000000000020000080004000000000000000000002200000000000000000000001000000000000000000000000000000000040000000000000000400000000000000000100000000800000008000010000100040200000000000000000000480000000000100000000000000000000000000000000000010020000004004000000000000000000000080000000000000000000000800000000000000001000000002000000000000000000000000080000000000000004000001000000000400000001000000000000000000800000000000400a800001002008000000000000000400000000000000008000000020200000000000000000000000000000000400000000000000000000000108000008000000401000000000080800400000001020000001001200000000000040000000000208010000000000000044000400000800001240000002000000000004400000000800000000000000000000020000000000008000000000000000240000000000000002000800000000000000000000008000000000000000080000000008000000000000000000210000000000000000100008000000000010200810000000400000000000000000000000000020010000000000800000100080000000000000000000000000000000100100000000001000000000000001000001000000008002000000400000000000000000000000000100000010000800004008000000400000000840000000000000000000000084000000000000000020002000010001000000000400000020002000300000000010000000000000000000000200000040000000040000000000000000800000002000000204000000000000000100000000000000100000440000008000008000400000000022000100000000420000000080000001000004200002000000040008212080100000000840000000000008c0000048000000000800400000000000400000000000200000000001404084008000400000010000000004000000000040000000200010000000002000000000000002c000000000000000200000000401000080000010004000200a000008040400000102000100200000000024020000000000000000020020000000000000000000000000000000020010001804004000140000000800008800000000000000000000000000000010000104000000000000000800000420000000000001004002000004000000000400000008000000010010001080000102001000001000200000100044000110000000800000000100000100000000040030000000002000000000000000000000042000000000000000000020000040000000090000800000010000000000000000000000210000000402004900008000000000000000800200008100800002000000000100010000400800000000004000000000000000000000000004000000020000000000000100000000000040000000001000008000000008000000000000000100000000001000000000000000004000400000000000000000000000000000000004000400080000000008000000001000004000000000000400800400000000100400400001000020000000800000000100000010000042000000000002400000000080000000000000000000000000000000000000000010220080000000000000000040000001000004000100900002000000000000040001000000100200200000000000000000000000001100000100200004000040000000800104004010000000408000a000000800000001010000000200004204000000800800200000100010000800000000000000000000008000000040000400000000000100800000200000000000000000000000800000000000000000000000080000000000000212000000000040008000000000000c0008000600010000002400000000000000008000084002000080000000000040000000000004000000100000000000900280002000000008000000000000000000000000000000000002000004000000400000004000800000000010000000020002000000000800000400000000000000122400004000000001000000040000000000280040000000041000010000000000000000000000000000000000000400000000000010000180004000000000004000000020400000000004040000000a800000000000000000080404000000000000000000020001060000000000000100000000020000000008000001000000000001000a000000800080028000000000006000000000000800000000000000000100000000000020000000000000000300000000000200000002000000000000000000000000000002000000080000000000000240000000000040000000000000000090000000000800000000000400000004000000200000008000000000000002000000000000000000012000302000000000000000408000000000000010000010100000000000000000001000000000000000000000000002000200000000000000500000000000000000108000000010000001004000000000080000080800000000400000000004040000010000000000000000000040002000000000100008000000020000000000000030040020000500000004000000000000000020000000088000800000000000001000210000000000000804000000001108008022000000000200000000000000000000000000002040000000a00028020008206001112000020c00000400000004004080000004000000000000200000800800802000080002000000000000000000002000000000020008000001000001000000002000000a00400080000100000000000020000000000100000000000000000000000040000000200000000a0000000000008000009000000000000000000000000000000000000000000000000410000100000004000401000000000000000000000000000000000000000400000002000000800040010000000000020000000101000000000000200000000008020000000000000010000000000040000000000000010000800000004000080000000010000000004002000002000000000000460020040000000001000000104000000000000000100000000008001000000008080000400000080080200000000008000000000002400000000000400000001030000000000000000000008000820000000080000000000400800000008000000000400020100080000004000048000000000000000040100200020200400000000080042000000008200000000040040000080000000000001002000000184100000040000000000002008000000020000040000000080022000010800000000000000000000000000800001081004002000002010800000000010040000000010008000040000000800000100000005002000000000004000020000000800000000000020010000000001000000000000200000000000000001000000000000010024020000000040000000400008000000000000000080000000000000000000000008080010000000000000000000000000000000000000000000000000010000800400000000000000020000000800000000081008000000420000200000003000a0000000000000000000100000000010000000100000200000008000000002000080000000010000000040400000001000000200000020000000000000000000800000000000000040100000000000000020028100000300000001000000000208000000000408000000000000000100014000020000000011000008004100000100800010000002000002000000001000000000000000000000020000000000012008000000000001000800000000000400000010008801080000100000810040200002040004000010000202000000900040000804000000200000000000000400008040000000001000000000800004000000000000800000000000000000020000000000800080000c0000001000000100000000000820000000000000008000000000002000000000000000000000000040006000001000000000000800000100001100000000000000800800080000000001a1002000100000201000001800040800010000000002000000000000100000000040000000000000800000000000000000000000000000000000200000000000000100000000100010040000000004000200000000100000020080000000020002000010000000001002008000000020000000000000008000000010001000000008040004000000c08000800000001000010000000000040000002000000000080000000800800100000020000000000004000020000000001000400040090020000000100000000000020000000000000000000000000000400000010000000000400040000000000008010000000000000000000000000000010000020000000008000000000000800000020090000000000000400000000000000000000000010000004008010000000a000000100000001020000040002000b0000020040002000004000000008000000000101408000200001040000000000000010040400000800004000000000080000000400000000000001000000000000020080000000000000004011000000000000000000000000004800200200000000000000000000004000000c00000048000820000002000010000000008000000000001000000000000100000000000000108020000000100000000000000000000000000400080000000000000210000000010860004022000000000000020000000000000000000000080040012000042800100010000002000040000002000000000000000001000040000000180000400a000000002080000000000000000820000100400010000001010000100000000000000000200000000200080000000010004008000800000000000003000000000040401000000040020080000000100002080000020000000000025000020080004002408490000000000010000000000000000000810000000000080004010000010000002000000000000000020000000880002004000200080000000000000010000000000000848020080000000000000000000000000000800000000000009000001801800000000008000020048002500000200000000000002004800000880001012004000000002400000008000100010000002000100080020000000800800000040002080000000000400220002000002000000000000040822000000000002000000010040400020002000000000000800800040000000010040000000000400000200000000000400800000000000102000000100000000c00002010000000000000000000040000000000001000000080000004000000000004800000000000000000000000000000000000040000000000000100000400001024000000000000000020081000000200400000010000800000000000000000000000404204000000008000400000401800000000200000000000000000000000100000008000000400000000000080000100000000000000004002400000000080020000000004008000000000800000000000020000000000004000002008004300400000010002000000000080800081000080000002000004000000008000400000001000000004000800000000000000000000000010001000000002000000840000000000000000000000000004001000000000008204000000000490000000000001000000000100220000044000000000000000000000000000000000000000000000000002000000000000000000020020040000000010400000000000000000140000000000000100000000000000100104000000000010000004000000000020001400084000000000000000000200000000000000000008400010010010000000000040001000042008000080000000000000000000004804000000000000000000002080000008020000400000200000000000000000000000000000000001000000000020860020022000000002000000a000400200000000000008000000040010020008000002004800000000000000004000000000000000000020000000000000080000002000010000000060000000000200000040100000000080004020008010000080000000000000000008000000000004002800000000002100000000000000000088000000004000802000000010c0000000000200100000000000860040000000000000070000000880200100080000000020008000000000400000002000008000080100000004000200050000000004420000000000010011000002002000004100000000000800040002000100000000000000004200000000000000000000000000002000000001020000000000004010100008000000000000040800000004000000000000000000000085000200c0000200008008000400000040000000000000400000024000080000100001001284000000000040000000000000000000000002000000020000008810040080001002000100000000400020000100000000100000020000000000000002400000000000008020000000000000004800000800000010000000000000000002000004010000000100210040000000102808000008000000000000900000000000002000000000081400000000000000000800080000000000000000000043001000000040200100000010000800000000200200008081000200000008001000000000400000000000000000000000001000000000100200104000008400000010000090000002000008000090000000000000100000000000010400880020000081000000000000100010000000000800800800400000000100000000000400200002000000008000110000000020100000000044000000000020000200001001002000000086000010000000e000000000000403200001000000000000010000001020000040000104000008000000010000800000000000100000208004000000200000000000040000000000000000000110400200000000000000002000000004001000000000000100000000802000000080000000000080000001000000000000000000004000841000400000000000000008000000002000010000000000000000100000000002000001000400000000008000000000000201000000000000000000000080040000000000010000000000a000011c000000010002000100001004000000000000010000000001016000000000080040000000000008000000000000001000000000000800000000000206010000000000400000000000800000000000000008020004000000000008800008000000020000000000004000800000000000004001000000000020044000000000010c0000000000000000000002000400000000000000002220000000000040000000000000100000000000000080000000000000000020000000000000000000080800000000008000000000000000082000800000000001000000000408000000000000000010010800002000000000000000000020020000000000000000000000000008000000000800020000000000024000010004020600000000000000000000000020000000000800000a00000010000000001000000000000000000400000580000200020000000012020200000000000000800000000000008202080000000001000200000000100041000000000400000000000080400000000000002002000108004001000000000001000008600000210000000000000040000000000000000000021014080000000000000000000000000000000000000000000000000000010100000000000040201000000000000000000000000000000800000100200410204000000000000000000000000000000000000800020000000000000040008000000240000000000000000000000000000000800000000000008030000000000000000000000000000000000000000000000000000000000000000400002000000400000001000801000000000000000000200000000000000200000000400120000000000000000040000000000800201000000000200200000000008000200108008000000000800202000800000000000000000000040000000000404000040000000010040000000002800000000800000000000040000800001000000000000000100000008000000000000000000044000200000000000000100000000090000000000100300000000000040000100000000000000400000000c00480400001000080000002000000000000000080000000000400000000000010000080000000040000200000000000000000000000000600004010008000000000804228000009000404000000000000008020000000008000100000400020000004000004000000004000000000000000000000004000400000000000000100008000000010080000280000200000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000088000000000000000000000000000000004000000000000000000000400000000000000000000000000044000000000000000000000000008000000001000002000004104000000000800000000010000000000000000000000000000040000000000000000002001000000000000000040000000000000200000000000000000000001000000000001004800000000400804000000000040000000000000010000000000002080000080000000000000000002000800000000000000000000048000000008000000008000000000000084000009002000000000100000000000220020000000000000000000020000000900000001000000000020200000000000000000044000000001000020000008000000020000000000040000000000000002000002020004008000000000041000500000080000000008000000000004000010000000100040000000000000008000000000040000000200010000000008000000400100000000010000000000000000000000100001000000004000000000000010000000400002000000000c0010020000000000000004020400000000000180500000000000000000000000000000000000000002000000000000001000000000000000000000000000000000404400000000000000010000100020000080000000080002000000000200000000000000800084200080100001100008000000000000000000000000000800000010002100080000000008000020000001000000000000000000200000100000000000000000000000000008000000200800000020400000004000400000000040001000000000000200000840082800000200000000000000020800020000040000000000000080000040010100000000500000000000020000400000000000000000000000120080002040000000000000084000000000000000000002020000000800000000000000000000000201000000000000000000000010000001000000040000000000008000000000400000000008000000040000000000000000000000000000001000000000040000000000010000040000000000000020000000000001000000000020000010000000480000000000010000000000000000040004008001000000090000000010002000000001000080100000000000000000000000000008000000000001002001000000204000000080200000000000000800000000000000000004000000000000000000000804000080010000010000000000000000022011000000000000000000004000000000200000000000080000080000000000000000000000100000000000000000002000000800010000000000000000000000044000000000008000000004000000000000000000088008000000000001000000000108120000000010000000006000000000000010000000000000424000000000810000000000000200000000000040000040002800000018000000000002849000000000028100000000000000000000400040000000001080000000000200000000400000000000000040000000000000004000002000020000000000000000040000010000000000000000002000100001000000000000002000000000000000000080008100008000000000000000001000000000000080000000002000000000000000000000000000000001000014020081000000200000000000000000400080000000000000210000008010040000000820000000210004004000000000000000000010000009004000000004000000008000000000020000000000000000000800000000400000002000800000800040008000000000000000080000400000000000101100000002200200000000008000000001000000000000100000000080000000004200200000001000040000008000000000000000000000000000004200000000000000400000000040000010000000000000000000000001000000000004000010014000040000020000000000000010040040000000000400000000000000000080000000000000800000000000000000200000000000000000040000000000080000000000101000000000000000000000000000000040000000000000000000000000000010000040000000000080000000000000000000000100000000000000000000020008200000000000100010000000002000400020000000000020030000100000020000000020000100000000000000000000000000000000010002000011800008002000040000400002008002000000000000000000008000000000000000080000000000a00000002000000000001000020000000000000000000200000100080040014000000000000000000000000000000000000000000080100000040000000000000000000008000000000000021000000000000000010000000000000000000000080000000000028004000000000000000400000000000000000000010000000020000000000100408001000001000000000000000000840000008000000001000000000c00200000000000000800000000004000000000002000000000000000000000000002000001820000000000004010000000000000800020000000004000004000000000050040000002000000000000080000000000000000000802000000000000408200020009001008000010000000000000000000000000000000000201400000000000800100000000300000000000100000000000000000000000480000000000000000001000000002000000000000020000000000000000000002100200000000080000000000000400800800000800000014000000000080100000000000008400101000080080000000100c00000000000000040008000000000400000080000000000000600000000000050000000000000200000002000000008000000000000000000000000000000400000020000800400000000080800001000000080000040004400000050000000000000000000000000000000001000000000200800000000001000000000400000000000000000000000000000000000000000000000000000000000000002000000010000000000000000003000000008000040010000000000200000800000200000000800000000000000200000000000000000040000000000010000000000000000000000000000000000000000004000000000000000000000000000000022011000000000400000000000000010001000000001000000000000800808004000000000000000020200000800000000000000001000080002200100008000008000002004100080000400000c000800000000800010000000018200000800001000010000000000000800840002000000008000000000200020000000000006000000000000240000800000020000000000000000000800000000000080008000000000004000400001000000000040000000000000010000000004000100000000010000000000002098000004000000800088000100080000000000000000000000008000000200200010000000000000000000020004000000000002000000000000000000000000008000000000000000040100000000180000420000000002000000800008000020020020000001000400200000100000040200000010008800000000000000080004000000000000000004000800000000000000020000000000880000900000000000000000000000004400000000041200000000020400000000000001008000000000a00000000000000000000001000010020110010084040000000000008000000000040000c00800000020010040002000000000800000000000000000004c080000000000010000000000000200000090020040000000000002000000000000000000000000000000008800080000000800208000001008000000000000000000000000000000000100001000040000000000200000080000000014000000020000000000182000808000000240002000000040000410000000000000000000000000000000020000000000000001000000000020020020000208000000000000000000804004000000000400000020000804004000000000000000000020000000000000000042000000028800000000001000000080000000020000000000280000000000000000400000000000001000000000060200000000000000000000020000000000000000200000100000000000000040000108060000000000000000000000000000000000000000004000008000000000800000000004000000000000000100010000001000000004000000000802011000000000002000010200040000001000000000400000000008080000000004000008020000000000000200000400000000085010000000000040001000040028000000000001000000000000010002204400000400040000000000000004000000000000009200000000001000003000800000000040000000040000002000000000000088000000020000000010000080000002000000000400000004000000000802010002004000410008400000000800000000800002400100004000000000000001000000000200014000002004800400000084180001010000000200210800004840204002000000010001400000400008000000000000000000000000400000000200101004080000000200004000800000000000000008000004000000001000020000000000000000000020000000080000000000000012000000002000000200000000000000000080140000000000400000000000000000008001000002000000022000001000000000000200000000001000a0000000004110000010000000000002000008000000000000400080010800040000214048000000340208000000000000020008000010000080402031000000011000020000000200000000000000000000000000000021480c000000000040020000000008004000000000000000040100000000040000000004000001004800400000000800000004410020000000000000180000000000010000020020002000181000000100000000000000000000000001000000000000060000000040000000400000110000000000020080800000000000000012000000040000040001000000009000100000000002000000000000000200000000000000480000000000020080000000040000200040000004040000040000000000208000002000000000000020000004020000080000010080010001000050000000000004000000018000410000000000002000000002000000000000800200000000813000000008008000000401010000000400106000000000000000000000000000000000002000000080000200002000000000000000000000010000000000801011000000000000004001000000040800000000000004000000000000009000100000000060000040008004080000400480000000080004004000000000000000000180000000000000000020000000000000000000000000010000000000000000000000080000000000002008000000000010000000000000000100000000000001040000000000000000000000000000000009000000040000000000000000000000000000000000000000200000000000000000000004000000000010800000000000000000000000000000100000000400000000000000000000000002000000008000080000000000000000001000000001200000000000220020010008000000000000000000000000000000000000000000202000000008000000080000022000001000006001000000000000200000000008000000000000000001200000600000000000000000800000000000000000400001000004080000000000000000400000800000000000000400000000000080000840000100080000100800000000020010000000000000008000400040000000001040000408000010100000001000020100200000100000000920080000180000001000000000000000010080000000000000000001000000000008800080000000000000000002000000000000000000000000000000000800000000000000000000040000040000000000000000040100000000000080000000000020000000004000010000000000010000000000000200000000000020000080004000000000000000000000000000200010000000000102000000000000000000000200000000000000000000c000010000000000000008a0000040020001000004020000000000001000000000000004000000004002020000000040010080000000000010002000000000020400040002100008000000208000002000001200040000000800000000000001008000000000000000000100000000000000000000000000000000040080000800000000000000480000000000000000000000002090000000000000000000000000000000000810000040800000000010208000000000000020000000000004088000000000010080000000000000000000000400800000000000000000020000000000000000000004020000000100400000000000000800000000000000000000000000000000100000000000000000000000000000000000001000400000002000000010000000100000040000800000000000000000000000000000800080200000008000000010000000000000000000000000208000802000100000000004000000000000010000000000446010000100000000000000000020000000000200000000000c00080420000000000000080004000000810000002040000000001010404000004000001040000000040200400000000110000000800000000a00000000000000000200000000020000000000000020000040000400400080000004001000000800000200000000000000000000030000000000000380000000200012000000000800000000020002000001000000000000800000040000000000000000000000080000000000000000000000088000012000000000600000000000000000000100000010000100000004000000000000010000000000002000000200000200000000000000000000000000000000000000000000200000000000060000000008200000000000002000000000000000800020000000000040000200800000000000000000000000000000000000000000004000000000000000000000100000000008000200000000200000000000120400020001004400000000000000000000000000001020410000000000000800000040000000000000000000000000004000000000000000000000400080000000001000080000000200000000000001000100000000000011400000010040000084002000000080000000000000008000200000000000000000000440008000000000000000000000000000000000000000100000005000a1800040000004090010400000010000800800010000000000000080000000000000200800000020040000040000000000000000000000000000010004000000000000000000800000000000000000100000000000800000000000000000000000000000000200000000000000000000000000002008080080800000000c0000000000010120000000000000000002000000000000000200000000000210000000000000000000000040000000000000000008010000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000004000000000000000000000000000000000000000000004080000000000000000002000000004004000000000000000000000000000001000000002000002000008000000000020400004000100004000000008401000000680000000000000000000000000000000000801000010000001400000000000200000000000000500000000000000002000000000400000000c80000000000000000200012000000000100000000020000800000000000004008000000000000040000000000000200000000000000000000000000000000000000000000000008100000000000004000100000001000000080000002400800000200000000000020800000000000000000000001100800000000000000000000000000000000008000200000000000020000000000000000000200000000000000000000010000000000000008000000000004000002000000000000000000001800000000000000000000000000040000000004100000010000040000800000040000000400000000000400200000000400000000000800000200000000000000000000000000000400100000000000000001002100000000000000000002000000e000000000000400000000000000004000000000000000004400000000040000000020000000000000201200800000000000000000200000000000001800000000020100000000000000000000000000000000000000000200000010000000000000040021000000000000000000000800000100000000000000000800000000000000000020002000000040040000000000000008000080010000000000000000000000000000000884000420000000008000000000000080000000000004000400080000000080000000000000000000004000000000000400000200000000000030000010002100000000000000000000080000010000000002000008000001000000000000010000100000000400000000010100001000040000000024008000000000c000000100008000210800100400000000000000000000010000000000000000000000000100000000060000401008000210080000000000000000040000400000004000000000800040000000a0000000000000001000080000000000000200000000000002880000000000308000000200001008000000000808001000000000000000000000400000000000000000000400000000000008000000000000400040800000000000000000000002000844000000000000400040000001000100000000000800000000000000000000000400102000000000004000000000020400000000040000002000200000000000000240080000000000000000001020008000001000080000000000000000000000000000002200000000000000401000044800000000000000000000000000000000100000000000000c01000001000080100000000000000000000000002210000000400000400040000200001000000000000200000020000200000000020000000000000000000000000000000000040000000000000000000000000000000004000000000000000000000020000000c000400040800010000000020000000000000080040000201000800000100000000000040000000030000000000801000020010000800000080080022000010000a0040000010004000000000000400000008000000040000000002020002000000008000040102040020010000000024000000800400008002000000020001000004000000000000000000000000000200000018000000000000000000000100040000000000000800000000100000100000000000000000100000000800000800100000000000000000000000000000002000000000000000000004000000000000000000000000000000000200200000200000000000000014004000000020000000000800010020000800010000000000000000000000000021004000000008000000000000000000000000000002000014000001000004000000000080102000000000000000010010000004000000004008000000000000000000100000000000000000002000000000000000000000000000041000000004400080000000000000802000000000000000000002000004408000001100080000000000000000000000000800000000000400000000000000040000000000020000000000000000000000008000000000000a000000010000004000000000000000000000000000010000040000000000002000600040000040000000000004200001000000000000200000000000100020000000000000000000000010800c00004020000000000000000000000000100000000000000000000000000010200180400000000000042000000000010000000000400000000000000000000200000000000000000400000000008000000000000000000000000800000000000000000000000040008000400202900100000004000000002010000002000008000000000100000020000000000400000000000000000000400000000000000008000001010081100000800040000000000008000000000002804000000000000000040000008000000100600000000020100000000040000000000000000004000100000002004000102000020080000010000000240020000000040000200000000000008000000001000000000000002000000018004000020000004000000000000000020000000000000000001000001000000000000000000001000000000000000004000000000040000240000000000c00000000000080000002000010000200000020000000000000000000000008000000000000000000000000c00480000000008000100000000000000000008000000000000000002004000000000200000000000000000000004000004000000000004000000000000000000000000040100000000000000000840000000000000000040000000008100000000010000100100000000000000100000000000000000000000000000000002000000080000000000000200000000000840000000010000000010004000180000220000000020022800000000000000000000000000080000220000008020000000000000001000000000000000000000000000000000200004000000800000000000000000400000000000000000000000000000000000400000008000000000000220180400000001002000000002000000006040000880004004000000000100000000000000200100020400000020000000800000000000000000000100010001002001008000202000140400000800000000040100000080000001200000000200000000000080000000000000200000800000040000000000004000000000008000000000400000000000000000000000004000000000001100000200000000000000000000000481000800000000000000002000002000408000000000000000400000000000000000000000000000000400000041000000000000000000008000008000100080000000000020000000000000000000401000000000000000000000100008000000000000000000000000001400800000008000602000200000000c00000100000000000000040000000000000000000000100040000000000008000000000000000008000000000000000010000000000000108000000000000000020000000008030012000040000800000200044000010000000400001800200020000000001200020040000004420010001000800000000010000000810000000000000000020000000000001080040000000010200000000000000000000000000000000000008400003000000000000000000880000000000000000000000000000004000400000000218010004000002000080000020000000000000200008000000000000000000000000080000000000000042000200008000200000000080000000002000000400000000000000000400000000020000002000010000000000000040000800000000000000000400000008080000000400000008000000000000000010000000000140000000000000100000000000006008000000000010100008000002000000000000000000020000001000600000000000000800000000000000000080000c00000000100000000400000000402000000080000000000001000000000010000000000000020000000000000000000000000000480000820000000000000000000040002040000000000110000000000000000000000000000000000100000100000000000008000002000020000000000000080080200018000000020000000000880004000000000000000000000000000000008000400000100000100000002000000000000008000000000001000020000040000080200000800000200000040002240000000000100000080240090020000000808000000000100000004000000800000002000000020010000000800080000000000000000000000002000000000000000000081000000800000040000004010000000000000000400000200000000020000000200000000200000002000000000040040090000000000400100000000400200000000000000080008000201000400000000010010000010000000200000000004000000004000000000000010000000400002000020000000000000000000000000000000000000000000200000000400100000000000000821000000000020000004000024000001080000000000008400000020000000000000000008010211000800100000000010040000080000000002000000000000080000000000000000004000000000000000000400020008000008000000040000100100000000060000004080000001000001007000005000000400000000000000020000100000000000000800000a0000000200004200000040000040000040000000000000004400008010000000000000040000000008008000000000440000000000800000000000001000000004000000008020800000000000100008000040000500000000800000000000401020000000000100500080000800000000200000010400040000820001002800000000200040000000000000000003000000000001000900000020000010000000000200000000002400000000a402000048000000020008000000c80000000004000000001000000001000000800000004010000000000a0004000000000080800084000058004020200000000801040000020010020000000000000000001800000000080000000001000000080400000001000000000200a04000000000000000000000000000000000200000000040000000102000030000800400000400000080040000040000008000000000000401000400400000220000080000000000000000000004000000040000000000002000000000000000010000000000000010000040000080000c00000000000000000000040000000000008010400000000000080000000000200000000000004010002001000000000100000080108800400804400001008000000200080020000000000004000000000000000440000000000000800000000000000400000000000000000200000000000000000000020000000000000000080000002008000000800002008000000300100010004400106000200800000000104080400000000000020000000000000000000000000000000010000080000200000000200a1084000004000014000020000000800080840300808200006000000000000400000000000080000000000000010000000000400000000002000000000000000008000000000000000000000000000000004000000000000002080000000000000020000000004000000000000800000000000000300000a00000000010000800000000000000000000000000000000000000000000000100000000400000008000801040000000001e0080040000000000001000400000100000083000000000000800000000002000000008000000000008000080000000000800a0000000000004000000020000000020000000000000000000000010000000000000000000020080000000000000620000000002008100000000080000040830800000000000000000010040000000001000000001000004000000008000800000000020000000000004000000000000000000020000000000000000010000000000000000000400200000000000000010000000000010001000000000000000000000000000000000400200000300400000000000002000000000020000001000000000000010000000000000000000200000000020000000000000000000004000000000000000800000000080000000000000008000000000000000000000010000400000008000000000000040000000000000000000000200100000000000000080000001000004000002001000000000001000000000000000000000000040000002000000000000000000000000100000000008000001000000000000000000400020000000000002010000000000080000000000000800000000000000000000000001000080004000000000000004000000000000001100000000000000006000000000000000000000000000000048000010000000000000900000000000010000020000000008000000000000000000010000000040010000000200000001000040006000000000000810000000000102000010000000000100800400012000000000000000000200000000000000002080000000000001220000000000020c8000000000010000040000000000000000000080000000400000000000000000002400000004008000000000000000000000118300000000000400800000000400100000400000000000004000000000000010000000200000100800000802001000000100400100008000000000000004000000000000000020000000800000800000020000800000000000000000000180040003008080000000000800040400100000000000000000000000000000000000000100000000000080000000004000008000000800000000400000000000000000000000000000000010102000000000000000a0000000000000000000000000020002000000002004000000000000000000000000000000000000004000001000000000000004040000000000800000000000000001000000048200100008000000000080080000400000000000000004000400000400000200004022000000000000000180c40000000000002000000010000008000000000001000000000000000000000500008100000001000080000000200400000000800000000000000000000008800000000840008000040100100200000002400000000000200000800008000000000000000040000000000000000000008000000000000000004000100000000010020000000002040080200000000910000000000082080000000000000004000000000002000000000400000000414000000001001000800000000000000000000000000000000300080208000001100000062400000000824401000000000000200000000000004000800000000000000000200000000000000000000000080002000000001000000000000000000000000000000000000000000000000040200000000000004008000002804000000408010000000001000004000208000040000002000000004000100000000000280008000000000000000000200002000000000000004000000000400100004000000040400000000000080248004000000000000000000c00001003000100000200000000002002091000040002000000000000000008000000000000000002002000000000000000008000000000000000200110000000000000000000080004000400000000008000000100004108100008000080000000000002020000000000000010000000010000000000000000000002020002000000040002000080000000200100000000000000000800000000000000000000001000008000000004080100080004802400000000020000000000001000000000000420000000000110000000000000000000000000104000c00000000000012100002000000440000000100108100000200000000400020000800000000000000000000000000000000000000000000202000000000000000200000000004020000000000001000000008000040000040000030008000000000100200040000000001000000000000040000001010010000000040000000004000000000000000000000000200000000000040000000020000000000000880020000000010000100400000000000400004010020000002080020000018000000000800400080020000004000000000400002000004000000004000000000000002000000000000000000000200000000000000800000002000110000200008000000000000000000020000000000000000000010000001880000000000001000000002000080000000000040000000000001000800001000000002000020000000400002000000000000000000000000000000000000800000000000000000002000000000020800000010000000004000000000000000000100000000000000580000001008000400000000020000000000000000000000000000000000000000020000001000004024020004000008000000000000000020000000000041000000000200001000000000000001000004000010000408000000000000000000000000000000000000080002002000000100002008000000000301000000001800000000000000001000000414000004080000000000a88008020000000000000000000000000000240000000400010a0010000000014000000040000000040040000000000000000000000000000000000000000000000000000000000800000000000000402000040000400040000000000000110010100000000400000002000000000000000000000000000000000000000000120000002004002000000000080000000000000000000000800004000000004000000000800002008000000000000000000000020000000800080000100000000000000000000000020000000000000000000000400411000000001000000209000600000000000000000000400020001000000000000000000000001000000000000008000000000000000088000000000000000000000000000000000100010020000000080000001000000000000000000000000000000008000000000000000020000080048000000000080002040001000100000020000000000000000000000400000000000000004000000400000000000000000000000000000000000000000100100000040000008000000000000000000000040000000080010000000000000000000002000000000000000000000000000000000000000000010000000000000000100000000000020000000000000a1001000000080400000000000001000000000208000000020000040000000000004800000000000000000000004000000010001000000000004800000000000000488000002000000000000000000000000000000400000000000000000080000000000000000000040000000000000800002000801000002200000200000000000004000000000000000000000000000000012000000000000000000000200020000000000024000000000200000000000000000001004000000000008000000000000400000000010000000001000000000000000000000000000000000000000010800000000000000001000000800000060000000000001000000000000002100000000000000000000000000080108000000000002c49000400008000000000000000840090000000000000000000000000000001000000800010000800000000000008000000001000000800100000000000000001000004000000002800200000000080400030200000000000000000000000000220410000000010000000000000000000000001000000000000000000080000000000008000008008000020000000000004002000000000000000000000000000000000000000000000000000000000044000001000040000000000000000100000000000000000000000100000000000000020108010040000000000000100000008020000000010000000000000040000000000000004004000400400000012000000000040040004010000008000100000000000000000800010000000200100001000000001000000004204000460000000000800000000000000000400000000000040000020000002808400000000000084010000000000000000200000020000000000002080001010000410000000800000000010004000000000000000000000000000008002000000000220004000000004100000000000000000008000000000000000000080000000000000000000040000000004000000000000000000088000000000000000000000000800004404220210000000000000000000000000020000088000104000000000800000000000000000000000000000000000000000000000000000000100000000000000000810200000000000000000200000400401001020000010000001800000000000040000000000084080200088580000000000000028000000000002000000000000000060040808000008300100000000020020000000000000020400000002400008000008000000000002000100008000004000401020410000000000000000000040000008001000000200000000000000004200004000000100804084000000100000000000000000000000000000000400000000000000000000000000200000020000200000000000000400000080000000080000000000000020000000000000080000000000000000000000000000200000000000000080018000000810000000000000100000020000000000000000000000000100000120000000000000000000000018000080100000000090000000080000000000000200000000000040000080040100000000000008800000000000000000240000000000040000000010000000000110000000000002018000040000000008000204000000400000000000000000000000000004420040200000010000000000002000040000000010000100008000000200000000000000000000000000000000000000000000000000000010002408000100000000000000000000010000080000000002100081000000000000000040000000000000800000000000000000001000040802800804000102000000840220400020000040400000c0000000000000002000000000000000000010000000000000000000000000000002000000010000000000040000000000000000000000000000004000000001000000400000008080000020000820000000000000000000000000800000000000201000010000000000000000080000000000000000000100000004000000000000880000000000018000000000000000000000004000000000000080000000000000400000600001400400000010400020000000000004000000000000000000020000000000000800000400000000000100100018001100000000000000000000800000000000000000000000200000810001000000108000000000000000000000200800000000100400000000000000000100000000400000000000004400000000022280000000044000200000000000040000000000000000000040000000008280080000000020060000000010000000000001800000020000000008000080000000000010000000000010000088000000000200000000000100000000040000800000000000000000000002201000000000200000080000120000200000000000000020000000000000000000000000400000000000000000000000000000000000000000008040000000200000010000002000000000c042012100000000024000000000000002000040000020000400000000080000000800000000008000000000000000000000020000200000000000002000401000004000001000000000000200000002000000000000000000000000800010010208002000000000001400000000000000008000000010020010010000000000000000200000000000000000000000000000001200000000004008000100000000000000000101000000002000000000000020000000000000000000000000000000002000000100000000000008000000200000000080000000000000000000002008200000020000000000280000004000000000004000000400000000000000000000000000000400000000000000041084000000200000002000000800000200000300000000000000000200100000000001000000060000000000000030000000100000000000000000000020000000000001000000c0000000000000000000000000000200000100800000000000000004002000000100020000000000000000000000000080000200002000000008000000020000200000000000800400000000000504000000000000000000000000000000000000000000000020000002300008000000020810000000000100000000000000000000010100000400400040000000000408000000000002022000000000000002000000020000000100000000000810000000020000000000000408000000000000000000008100000000000000011000000000020040400000002000020000000008000000080100000000100010000000000000100080800000000010000800000000000000000011040000000000000000000000802208080000000000000002000000002100000000000000000000000002020800010000000020001000480000000004000000000000880000801000000004000200080000000000008008000000000000000400000020000400002000000100000008000a000000010000000000000000000000000040008020010000000400000200000000000020080000000100000000000800000000000000020000040004000002000000000000000000000000000000000000000000001000002000002810000808010000000001002000000000000800000000000000000000082000400040000000000000000003000000000000000000000000000101000000000000004100001002004800080000000300000080040000000000000000000000001040000000100000000000000001000180208000800040040200000000000008000020000000000030000000080000000000080000120200200000000400000002000280008000000000002020000080080124000040000000000040000000400000000020000010000000100000000000000000004000080a000000000000000000000080000000000400200000000480040000d04008000800001020000000400200000000000000000000000000004010000080000000000000000000020000001802000000000000000000001000000004000000000000000000000000000000000000000000000000000000040004000400000000000082000004040000000000000000000200010000100000001008000000000000000001040000000002100010000000440020000000000800000000001800100000000000000008000040010000000000000008000000000000000002000001000000040000000020000000200000000000100080000000000010000800000000c0000200000000200040400000000000000800c000000010820000000000100000000004000000080040000000000000044000100000002000000000000000040080000000000000001004000802000000000000008000000800001800900000000000000001000010000000000008400040000008000080008000000000240000004020000000100000000000020010010004020000004000002180000000000000400000040000080010008000100000000020000800480005000000000014000000400001000000000000200000000000000000200800000200100000000000000000001000000100000000040000000000000000000000000000000000000021000000000018000020000000000000081012200000290000000000010000000000001040000000000808400020010000000004020000000000000000000000000000000000000204000000000000c00000000000100000000000002000000200000000000000000000004000800080100000000000000000010008000800000004010000000900000000000000000000002001000000800000000000000000040040000080000000020000000400000000080000000000000000000000008004000000000080000000001000000000010000020010000080000000000000000000040000000000400100a0000000002000001000020040000004000000000000000400000004004000000008020000000000000000000020008000000000000000004000000000000806000200000000200020000000000000004000000000001000000020000000000040000800000000000000008000220000020040000000000080000800000000000000001000000000001000000000002001000000000000000000000010000200a0000000000000200000008000040000200800002000000000000000000008000000000000000000100000000000020022000200000000000000000000020000021000000000001000400201800000000000000000000002004000020010200000080000040000000000088000000000040000000000000200000040000020000000400001000000000000000000000100010000004000000400000000000080000000000000000010000000000000000080000002000000000400000000000040100000000100000400010000040102004002000100002000000060000000000000000000000000000000400000000000000000080090000000000000000000000000208100000200041000000000900000000000100040000000010000000000000800000020000000000000010000000004000000000100000000000000004000000000400001800000000000300400000000000000000000000000200000028000000000008000000000000200000020000000040000000000000000000820004000000000000000082000028000000020400000000000080000200000210000000000001000000000000000040200000000000000000002020001000000000002a0010000800020600200000000041000200000000800004400000400000000009400080000000001020000000000202000000000000000002000000000000800000001080400000080020080010000000000000000000200620000004080000000000000000000000001100000040200000000000001000004040000008000c001008400020000200000000000000008000000000800004000000000000000000004000000000020000000000000008040190000200000001040800000008000000200000000020000000000000020000800000000000004000000000000000000000000000000000100000220080000000000000000000000200001000000000000000000080002000000000200000000000040000000010000000000002000000000000000000000020008004004000000000000020000000000008000000000000020000000000000000200000000000000005000000200000004000000000000000000000000004000000800000000200000000000020010000200000000008000000400000000000000000000080002000000000000000000000000000000000000000010000000400000001000000000010204000000002000800400020000000000000000000080000000000000480000240000000020000000000040000000000000100440800000100020000010400000000800000000000000088000000002000000000000000008200040000008000000000000020001000000808000000100000000020000000000000000000004200000000000000000009000000030001004000000000040040000000000000000002000000c40404300000000000000080800020820000402000000280002080000010000100000000200000400000000800080000000000408200048000800000000100180000000820010000000000000000400000000800000000110000000000000200000080400000008000000000000000000408400008000000001000120000010000004000000003000100000100000000000200000000000000000000001004200000100000088000000000000010100000000000200400000000000180000010000422c000000000840800000000000000004000400000020001000004000a000000000010000030000000000002001000000000100800000000000400800001002080800000004008000080000000000000000000000000800000000004000000000000000000000000000004000000208000000000000c000000000100000000000001008000000000000000000020000000040010000000000000002800000004000000000000010000000004002000080410000000000040000088000000000000002000040000000800000000000000000000000000000000000040000000000400001004000000001000000000002000000008200000008000000008000800000200008000000120000020000000004004002000000010080000000002100020000200000400020040140080000000000008000000200000400000010000010000000060000000000809000000000000000008000000000000200000000000000000000020000a020200002100020000000100004000000a000000000000000002008000000010000001000000000201008001000000000000000004080000000000000040000000020000001800000000000002000000001000400000000140000000000018000000000000000008000000010440000000000088004000200c0004000000000000000000000000000000000000000000000000000000802004100000000000080000004020000000000000000000009010020000400000000000008000000000000000800008100008000000004000000001000000001000000000000000000001000020000000000100000000000040100000000000800000000000004800010400000002010009000800400000000000000020008000000000000000000000100008004000000002000010000000000002000000000000000200000000000000040000000000000100000000010000000040000014428000010200000000000000104000040002000000000000200000008000000100000020000020000104408000000000040200001000020000000004001000000000800c000004230000800000204080000000000801000020101100200004000000008000110000000000010000101000200000004000000000002000000000000010000080000000040001000008000800000000000800000100000000000000000000000004000000000000400008000000000000000000000000082000000000000000000800000000000002008000000040000000000000000000001020000000000200000000000000000000080080000000000200400000000000000200000000300000000000000000000000000040100000000001000400200000000080000000000000000000000000001001000100000000000404010000004000010001000000000000000000000000000000000000020000000000400000000000c40001008000000000000000000000000000000000000000000000100000000000000000000000020000000000000400000000000020000000000000020000004004400000108000200000800001000002000000000001000000000003100000000000008000200000001000004100400000100000000020000000000000000000002300000002000000400080040000080000200000000000801000000000000000000000010040002000000024000000002000804000110010080000000000000000000000000000001000000000400000040100000040000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000200000000000020001000000040000000100001800000100000008000000040010008004080000000000000000002000000100100010000000000800000880000000000040200000000000000000400000010000000000200000000000400800000000004000000010010000010020000040004000000000000000000000800200000000400004010000102000000000000000000020000000020000000000000008002000000400000008000000000001208000020000000000000090002000000e10000000000000001001000000000000000000000000200400000000400000000020200000800300000000082200142084080400000010000000000400102300000040000000440010000020080020000000880000200000090004000000000000000000000000000000000040000000000000000000000004004100000000000220000000000000000000000800000000080000000020000080000000000000020404000200000800000001000000000000000040000200000000000200010000000000000100000000010000000041001000002000000000000000000800080000000110000000000000000000040000000000000000000001000000000000084000000000008040040000008002000001000000002000000000000000002000000004400000800000010000010000002000000400000400000000200000000060000000000000000000020000004000000000600000000000010800000040000100000000000880000000020001000000002411000000004000000000008000000000000000200000000000220001080000000008004000008100000c0000000000000800000000010000000000000040000000012008010000001000000600000000000004002000000000000000004000000000000000010000000000000000000000002000200000000000013010001000000000000800400000000000204080008000004000000600082020005000000000001800000000000040100000000080000000100000800000000401000000000084400000000000020000000000000010000000000020000000080000000a000000000000000000000000080000000000000000000000402000000000001000000002000200080000000000048000000000000002000100000020000000000200000000000000800000100000000000000000000000000000000004000000000000000000000000400000000020040000000000000000000000000000000000000000300000000000000000000000000008000001200000200000000060000000000006100c000000000000002000000400000000082000000000001000000200800000000000000081020000a4000000400000080000080020010000000000800000500000010020004000040000004000000000000800000000080000000002018000000000008000000400000020000000000100200040000008000000100000000008020002010000400800000000000000080000008004000000000000000000000080000000000000004020001000000080000000000800000000000000000000000000040004000080800000100100002000000000000401010008000200000000000000020010000000880000000000000200000010000050800004000000000000800000000000000000000004400000000000000000000000000000000000040000000002000000000000000000020020010000200000020000000000400000100000200002000000000000000000000100000000008000000210000000000000800000000080180000010000000200000000200000002400000000002010000000000000000004000000020400000000000000000000000000000000000000820000000000000000000000002000100000220000000000002000009000000000400000800000000000000000000000000010000000000000080000000010000400000000000001000800000001000000000000000060001000000000102440000000020000000000110000004000000000000010000800000000000000000000000000000000000800000001080002000108002401000000000000000002000008000000000000400000004000a00000000008000000000010400100000800800000000800000001040001000000000000100000020020000008000000008000400800800000001000000000000200000000000004000200000100000040000000000400040000000210000000000200000000a000000800000400000002000000400000400800800080000100000000000000000000002000000000000200000000000002800000020000100000000000000000000008020000000000000000200000200000000000000000008000020400101000000000001000000400000001000100000388000000010220000000000001000000000400000000480000080080000000000000140000000000000400211000000080004010010000000000000000040020000000000000030000000020000000000000000000000000040000000000000001000000800000004004000040000000000000000000000000400100100400008014000000000000000000000000200000000048000000001080000000a000002000001001000402004000000000000088001000008000000400e0002000000000000400000000000000000000000008000000000000000000000004000000808000000000002001000000080400000000008000000000000000000000200800000000000810280000000002040000000000c000000000000000000000000000040010000000000000000000100000000000000000000000000000000001000200020000000000000000000000001000000000002000000000000080000000010000000000000102500208002400000080000000000000002000000010011000002000040000000000000010800904000000010041040000000040004080000000000a0000000000000100000000080000000000000002000000000220000000000000000200000800004200020000000c00400000000000000000000800000000000000000200401000040080800010000008000109004000002000000000200000000010020010040004000000000004080000000000008200000000200840001000104000000000000000000020001000000000000100004000000102000000000000000410000000000000c0000000400008200000000010060004000002184000400008000000000000000040100000000000000000002000002000000000004000000000000010000004c000020000000000000000000404000000000000000000000000000400400000000040004000080000400000000000000008000000020000000000000000040000008000000000402000100000008000000000000008000004000000000000000400000010001000800000001000000080000000000000000100000000000000080000800000001010002040080000402400000040000010000000000000020000200010118000100000000020002000008004000000404000000000080000000008000000000000020001001000104001240002000000000028008000002000001000040004400000000404004000000400800000000400000000984000004000000001008000000201440000000001020000000800000002400000000000000004000040000000010000000000002000400000230008003000800000000280002000000000000500000004000200000000800010800000800000100001000000000000200000000010c008020010000000000000000000000000000000000000000000000020020040400000000000000000000000001000000000010000001020004000000002000000000000000300000000000000000000000000080000400000000100000004010200000000018000000080000000000000000010000000000080000000080000000000000000000000000000400000000000800200000008000000004081010000800000000000000000000040000200000000440000000000000010000000000000000000020000020400200000000080000000000010000000000400800080000000000000400000080000004100004000000100010000000000000000000000080000000000800000004080100000000000000001000000010000000000000000000000000000000800000000000004214000000058000000000000220a00000000004000000000800000000400000008800000000000000000000002000000000000000000001000002000002000200000000000000800004000000000000002000010000000000000c000000100000001000000001000004050000001010000000800000200000200000400000000000000008000002001000002200000410040000000001000000000100200000000000001000004002000004000000000000800000000080000000001000000000000200000000000000800000000000000000000000000010000000000000004000040000000000401000200000002100000800000010000000800000000000000000008000000000000001000000400008000000000000000000000080000010000000080000000000000000000240000000000000000001000000040000000000000000400000200000000000000000000000010000000002000000000000200000000000000001400000001800406000401000004000000080000020000000004000000000000000000000000200004000000000d00000000200100200000000020000002000000001000000080002001000000000020000005000004000000000000000000000000040000000000000100008000a0206010000000480800000000000500000000004010000000008002844100000040400140000000000020000000000000000000000000000100000000000000000000000000000820000820200000008120001000000000040000100000040000000000000000001000000000000440000002040100000000000000000000800000400200800008000044002008000800010401000000000000200000000000010000000000100000200000000000000000000000808000000000000020000200000000800000008000000000000000001200000000000000000000008000000000000200804000000080000002000000002220000000000000000000010010000008000400000100000000000010800000020000401004040000200000000000000000000000802000000000000040100000008000000000040000080000000c00000800000000000000001020040000000004002000000080000000000000000000080000000c00a000008000000020000000000404000400040003000004000000240000000000000000000000000000000000001000000000400000000000040400001004000000020000000c000000021800000040000000000000000002000000000100000000008000000208400800000000001000000000000200000040000200010040002080044000080008000010000002000002000800000000000002000080000009000002400000800204000000000000000001000000000000200000800800000000000002000088000903400000010000000000000020081800000000001010000000200000000000000000100600000000000001402002000002008000000000000020000000000004000000640400000008080000000080000000008000000000000000000080040100000000000022400000000100080100000848000000000000004000200000000000000000000000000000000001000000000800000000000000000020000000001000000000000040000000000000400008000000341000000000200200000018002000000000000200200000000000040100000400010002000400000000100000020008000000002000000000000001000000001802800000000004000000000000800000002000000000041000000000000008000000000000000004080000000000000001000000000000002000000000001810010000000000000600080000000080000000000080000002000004000088010000010000020000000000004000000000000800000100000004000000800010000000002000010000000080000000000000000000000000000000080000010000000000000000000008000000400000080000800040000100000000000001000000000000000010000000001040000080000000000000000112010000000000000000000000000000088000020000000020200000000020000000d40000000800080000004000000480000000010000000000000050000000002008000000000002000020020000008000000400001800c004000000000800000085020200000020000000000000000800000001402800000000000208000000000001000000000004000000000000080000000000000000000000000000002000000000000000010000008000000004000010040010000000000000000000000000100000000000020000000000000000006000000020000000000000000004000010000800000000100000000000000000000000000008000000202000000000800000000000000000008000000003000040000000000000000000000000000000000000000000040100000000000000000000444040002000000000000000000030041020000000000000000040000000008000800000020000001000800000000008000000000040000000400100240000000000001100000000000120000000800000004000000000020000000020000000000000000001100080420000000000000010000004000000400200000000000012000080000000000000200001000000042800010010000208000020008001000100002020000000000004200000000040000400000000000000100000010400000040000000000000000410020800080000200080002000400010000800000000000040000000000000001008600000000000000000000000000010004400000000002000000100000000040000008000000000008000000000000000000000000200000000000000000000000000000000000000000080004000000000000000000000000000000002040e00400000000000000000000000040000000000000000000100080000040000000000000000000040000000080200000000000002080000000000002200000000002060000010000000000000008000000000200002440000000008000000000000000000000000400000000000000020000001000000000000200000000010002040000000000008000040000000080000000800400100000000000002801000000000022028000800000000080000000011000080008000000000000000000000000040401000000000000000000001000000000000000000000004000000030000000000008010000000200000000000400000000000200000000000000000000000010400000400004040004000008000000001000000001200000000000008000001000000000100001004040000000000000201004000000040000000000000000010008000000008000001000000000000000000008000000000000000008004c000000000000100000000000030000000000000000000000000000a0400000000000000000000000100800000082000002c200000000004020000040000000000000000000000000000000000000000004000000020000000001018010000000000120400000000000000040002000060000000008000040002001000000008000000800020080000000000002000000803000200800001000000000008000000000000000200010000000000000000100000000800000400100002000080000000400042000000010004040000000000000410010004000000000000801000000000000500000000010000000000000000000400020200800000000080208800000000000000000000000000004000000100100000040000000400000000000280002000000000000001000000000010000020402000000000080204000040410000000080000000008000000000010400100000000000000000000000000000000004804000008000040080000004000004000000400000000400000000080000000000000003000000008000000080000000000004000000000010400000008000000000000000000000000000000200000000c0000100000000000800000000400000000000000004001000004000020200000000000000000004000000000000000008000000000080000000000000000002000000000000000080010000000100010000000048002000000000000000200000000000000010000000000000000000000000000000000000010000000000000000000000000000000000080000000000000000000000000800000000000000000000000000000800008100400000840002000100400000000000800800000000000000000000000008040000000004000000000000000000001080000000000000000000000000000004000000000000000008000000000000000000040020000000004000200001000000240000000000000000000004082000000000000000001000080020006000004000000000110000000000050000000000000800000400000080000040000000002008000000000000420000000000014000300000000000004800000000400100080020000000080002000000000020000100000000000000000080000040000000000000100000000000021000002000020000800000000000000000000000000200000004000000000000100000002200000000100000000000000000000008800000000020000000060000000000000000010000001000080040000000000004000000001008000000000000000008060000000080004001000000000080000000000000000000000000000202000000100000010000000000001000000000000000000000000000004000000000008000000000000200000000000000000000000100808000000800001000800000000000000000000000000020001800000020004000000000040000100009000000000000000000010000840000004040002008000408000c000000010000800000000808000000000200010801804000000000000040000000000000000000000008022000000000000400000000000001000200008080200000000000000000001000002000000000000000000000100000000000000000002000088002010080000200000000000000020000200c100000000030080000002000000200000000000009000000020300000000000000008000105080000020000000000104000000010010100004002000040801000000048000024000000000008000000800000000000000240000000000000000000800000000000000000000900000000000020100000000a000004000000000000800800040040800000000000001000000008000000000012000080008000000000000000400000100080000020000000000000001000000000000000000080010000000000000008000000010000000101100000084010000000000002000010000000000000000000000000000000000000010000000000000000a0004000020008000080000000050000000000000000000000000000000000000008040000000000000000008000000400040000000000000000000040400000000100000000000080410200001008000000420010800080000000010000000000002040040000200100000102020000000020000000040000001200000000000000000000020000001008041080000004002400000000800000000010000000000000000000000000000000200000000010000202400000000000000000000000000000000410000000000000080000201000020011081804000000001000800400000000000000010041000000003000100600200010020000000002800080000000000440000000004000000000000000000200000000080000000000000000000000000000002010000000000000004100240002208000000000020100000010410000100000020000080000000000000000400001000000000000000000040000000000000000000000000000000002000000000020000000000000000000080000000000002000000000000004000000000400000002010000000000000080000000000100000000002000000000000208000008000001000000020000090000004a008008040000022000000000000008000000000800000400400000000000800000040000000000000000000000002000000000402000000020002000000000400000000000020010000100000000000000400000440000000000000000000000000000000800000000200000000000100000000020000000000000000100000001000000000000000002000000000080000000000000000000080000000000000200000200000042000000000040000000200400000000001400000000000000000000000000100000001000108000000020000000000000000000000000100800000000200000100000000000000000000000000000000000001008000000000800040000000008002000100000010000000000004000000000200403000000000000000000000000000000200000000000140000000000003000000000000000000c000400000000000000000000200000010000000800000000000100000120200000000000008800000020000100000000000000000240208004000000001000300000008020000000000018000008000000000000004000000002000000060000000000000000000000020000040000002000080000004000000000000080000001000000000000000000000000280000000002020004000000008000000000001080000000040000400000040040020000000000000100000001040020004000000020080400401000080040200020010000000000040000000200000080000000000000100011000000000000801000000010008004000000000000000000000000000000000000010000000800000000000003000000080000000020020800000000000000004100c00800001000000084000000000000000000001000000000000000000000000000004000000100000a0000008000000020000001010000000404000021000000000000c0000000080000002100018004008000000000000040000000000000000000000000003000000000000004080008000002010000800000002000000000000001840000000000006000600008000c802000000000000140000400000400000000000000004002100000000000008008000000001000040000000000400000000000008080010080000000204000180100140010000040004182600000400010000000040000000000040000000000080000200040000600000200000000000000000000000008040500000000000000000000000000000000001000008a00200000000000000000000000000000000000820400000040040000000008002000001000000008000000040000001000000000020020000a000000a0180400000010010000000400000000000028000100000000000000000000002000000000080100000000000000000000080008000000001240000000000048000000001000000000000000000000000000000000000000000000000800400100001000800000000010000000000080000000040800010000000000000000000020010000000204000000800000000000400000000000800000800000000000000000000000000000800200000000000000000000060000000000001200000000000000020000048000000000400290400000000000000000000400004001000000000000000008400000000000020104000000008020000002000080000000108000000000081000000000000800000000000000000101010000000000401000000000000000000000000002000000000000000000000004000000000000008000000001400000000000000200000000000000400000000000000000000000000a000040000000108000000020001000100001000000000020000000000000004400000000000400000004000000000000008000000000004000000200000000000000080000100001000204100010000000000000000010000000000000000000000000008413001000000000000000000002c8090008000004000011000000100000100080000000020400010010008080000200000000040020000000000000400000000000000008400010000000028004002080204000000000000400000000080100400000000010000004007200100000010008000000042001010000000001000000002000082100000000000000000008000000000000800000100001000040400000000000000800000000000000000000000001000080080000000000000100140008000000000000000000000002080020400040001000000000180000000000020200000800000140000010000000000000000000080004400000000000000000002000001000810000000000000040004000000000000000000000000000000000000000800008000020000000800000000000080040000000000000000200000000100000040000000000000000000004000001400810000000120000000000001100000000000000000000200000001001000000000450000000000000040000000000008000000100202000000100c000000021000880200000000020000010000000000001000000100000004002400000000800000000000001000401000000100008008000400000000000020000000000000000020000000001000000000000000200040001000048800618000000100000000000000800010080000002000008000800400000000200000000008000000000000040000000100000004400000000401050002000000102000002004202000000000000000000000000000000000004800001020004000000000000000000000000800000000000104400004000000000001012001000000000000000000000000000000000800001000400000000000000020000200080000000200000040000000081000000000000000000490020000008000000000050000000000000040000000080080100000020000022000000000002000000000000000000000000000044001800000000100000000240120000000000000000000400000000000000010000000000040000080000000000000000100000000000000020010000000000200000080000200200000000200080001002000000200000800080240000000000002000008a1000020000800004000000201000800000000000000000011200000000008010000000022000448000d004000080000020010000080004000004080220000000044040000000000400010008010400004000200000200100000002000000000000000000002080900040000000000024000000008000002000200000000040001001040200000000105170000000800c200000000080000008800c0000000200020000800020000000000001200000000402000800000400000100000010000020000000040004000000008040c04000000020088000000480000002000400010000000001020000000000000400000400020000000004a0000000000000000000000000000000000002002000000010000010000000000000008010000400000000080000100000000000020002000000800000000800004000000001000000000000000100040000000000000200000000000000404100000002000020000000860000004000000000000002000000000002000000000000010010084000000140801100000048000000000000000010000000022000000000000210000000000080000040204000000000000040000002000000000000100000000000088c00010000000084000000000004600002000040000442000000000800000020000000004000000000400000000000800000002000000004000000000a200000800800000100010000000000000004000000000030000000004000080000080010010a000000020000000200000000000020000000000000400080000500400000200000000000080100000000000000000000200220400000000000000000000000000040000100000000000040000008010000000100000040000000004008801000000000000008020400000000000880000002000010000000000000000000000000000000000000040000002000000000200001000000000040020040000000000020000000000004000000000000000000120020000000c08000000000004008100000000000000001000001000000000000140000000004200808000000000000000800400000500020000000000000000000000000000000000000000000000000000000000000000180000000000010040010000000000000000000c01000000000008200000002000000000800008000020008000080000000208000000000000000041000000802000004000008000000804200000a00200200020000000000000000002000000000002000000100000000000004000000044200000000208000000000000210000000040000001000002004000080000028000208001001000000000000200800040400000000000001004a000100006000000000800000000000000000000000100008000808100100000009000000000300204020000c0000000000000000500400802000003000000000000600000000004012000000000080022000000000010000420002000000200000000000000800044000040144000000000100020200000020002000000000000010000042200000004000008000000000001000000010000000000040001000000000002000000100000000000000000000000000000000208000000000214000000000000000800000880020080020000008000000000000080000000000000080020200000004010000000000000200044000000000000100000000000000000000002000008000200808400000000401000040000040040000000010000000000100081000400000080000001020040004001a00000000000200000001000040000000000000108000000000820800000000000000008000000080000000080000000004000100000020010000000000002000c000000000020000000000000010000000000080000000000001000000000000100024004002000000000800408000000000000000000000000000000000000001001000000000000004002000110000800200040000000000000000000024001000000000002000000000008000000008000000000000000000000000000000000001400000010005104800000000010800000000002000000102001000000000800000000c00000010000002000000000c004000100000000000000000000400005010000000000000000080000001000000001000800000000000000000000000080304000000040004010000000000004000800000000000000000000000000000000001000000000100004000000020000000000000010000000000000000202080000000000010000000000000000000000002000002000000000000000000000000000000000000000000000000002000001000000000000000000800400000004001044000401000040000000000080000000000000000000000000000000080100000060000000000802000400000000004080080000000004000000080000012000000000000000000008000002000004000800400000000022000000000000000000040000000000000140000000000000000000004400000a0000000000000080010000000008008010800000020080010000004000000000100000800000000002080080000000000080000008000000000000020000400040006090001000000000002046000000000000800000000000802000200080000a2200000000001000000000000000100000000000000001021000000000004000800000001000040000000000020020400000400000000080000000000080000004000000000000000000000000000000008000000000000002400020004000000024800000000000002000a000040000000000820040000000010000000000000000083000000040000000000000000800000000000080000002000000008000080000000000000000000008000000008002000000040000000000000000000000000400000000000000000000000000080100000000000100080000004000008000000400000000004000010000020000010000000000000000200000400020000020006000000000000000000000080000000400000000000080000000002001000000000201004000000000000800000000000000000000000000000040000000002000000404000000002000000000000000000000000000020080000400000180000000000010001000004000000000200000000000002000000000000200000000000800000000060020005000000000000000000000004000000000000004400000002000001400000000000218000821000010006000000000000400010020000000000000000000000002600100000000001008000000000200000000000200000000002000014400040001002000000080001000000010000810000000000000000004900400040000000040000000000002000000000000000000000000000000c0000c0000000000080001000010000000000001040000000100008000000040000000000100100a00000a000200000000000000000000000000000000001000800000200a000000400000000000100000000000020000000000100000000000000000300000008000000008000000000300020000000000000000000000000000000000000100010000000000000000004000200000000000000010000000000010000000000000400880000000000000000040802000000000000000c002000001080000005000000200000010000000800002000200500000000000000000000000004000000000000000000040000004008200080000002000800000000100310000008000000000020001000000000088000000000010002800000000040000000000000200000000000000000000000000410001000000000040104000000000000804000001000000000401100000080002000008000000000080000000000000000000220000000000000000000000000400040000008000000000000002400000000000000020000080000010000000804000100000800000200000000040000000000000840000000000000100000880040020008804000000000004000000000800014000000010000000004020000000200000080000140000012000000000000800000840000000000000000000400000000100000001000000000000006000000200000c00200400000000040080000001000000000000001000000000040000000004000000000000400000000400000000000000000300002002000000000000008000000000008000000800000100000000000000880000000800008000000000800000000000000080000000000000000000000001000000000000540000000000000000c200000000100000000000400000000000080000000004000002000000000800080000000000000000000000000000000089004000004000000100020100000000002000000000000000080100000100000080002000000000800080600800000000000000001004000000000020008200100000002020080000002000400200800020000040000400200000000090000002001800200008000000040400000000400001000000000000600020002000000000000000002800000000000008000000080040000000004000000000001000008000000020100000000018000044002800010000100000000000020000000000000000000000004402000000400010000000001002000000000300000000080000000200201000000000000800000044000140200000000020000000000800000000000400200000080008000000000000010000000004900000020000000000000008004100004000000001201010200400000112020000000000010000000000000000000040000080000000000000000000000000004000000030000000000000000000040000020000000120000000000020000000800000000200000008004000000040000002000000200000000400000000001001000c00000020000800042000000000000000000000000000000000000000000000000000100000000000000008000000040000000000008000000000010000008000600000000000000000000004100000000000000000080000080040000000002000004000000000400000000000000000000000000040801000800000100400104000020000000000000000100008000012000000000000000002000000000800201000000000008000000000000000000000800001800000000004000000000000000000000000100000000008100082000000000000000000000000000400000000000000000000800090004002000000700000000040040000000000000000000000000000200000000000000000000100002000000000000010020000000000000004000000000000002000000008000010000000000000000200000010400000000200000000000000000000004000000000001000020000010000001002000000000000000080010000000000010400000000000000000000000000000004000000000200000008800000000000000000200000000800000000000000000000000000000020000000000000000400000000000010802000000000000000000000000000040000020000000000000000000000000000000000000800000008001000008000002002440080000208000000000040020000000100000000800000041100000000000100000000200000000800080000010000800100000000000010000002000080000800012000010010000000000000020000000010000000000000000000000008800001000000020000000002004200000400000001180000000000000810000000000000000240001020000000001004010000000000c0000000200000040004000002004000400200008000000000001200000000000040002000000000000010000000000000000000002400000000000000200040000000008000000040000040402000000000000000021000020000002008000000000001000000000000000000000000000000002020000080000020000060000020000000000000000000000080002000020020020000044000050000000400a000000000100400000000040000000004400002000000000000000000008000000082000200800008200000000000040000000000000008000800000000000000000000000000002000009000000000000004002000000004400000004000008000000000100000000000c104000020000000010000004000000000000048000800200a20000008008000002000000000000010000000000000000000000000010000000000000041000000000008444000020000000880000000400000000000000100000000000022000000001000100000000000000000000000000000000080c0000000000000000002402000040000900000000010000400000000008000000000000000021400000000000000000000000000000200000000008020000000000000000000010000020000000000044000000004000428000000200000000001408000001000000000000100000000202040000000000008000020000001000000000400200000200000040004000000000000100000000000000000000000008800000000000000000000000000000000000000020000000200000000001004000000200112000000000000000000000040001000000000000004000000400000030004000000000000010000020000000002000084000000000050001000100000000000000000300000082000088040020220000000000000000000000000100000000000001000000044000000040000000010000000000000000000000000100000000400022000400000000088000000100011020000002000000000000000002000010000000000a000000000800000000020000000004100000000080000400000000000000008000004000000000100001000000000000220100000004000000000000000002000000000000008100200002009004000002000800080040000000000000008000040000000001800000000000000000000000000000000000000020000020100000004604080002000081010000080000200000000840000000000000000100000000800000000000008000210000000000000000000000400000000000002000002000002000000000000200000000000200200000000010000000400000000001050048000020004002000000000800000001100000000002000000000000000000000020000000011000020000000000800000008000200004000000000040000000000000000000500000000140080080000000000000100002000000000000008018000000000110000000000000000100024000000004000000000008000000009004088000000020000020000000000004000000200010000000000000060000000000000000000000000000040000400000000000011000800000000000000000800100100088000020400000000000880000000020010000002100004000800000000000000100000000001000008000002040000000000200010000000000014000040008000000000000000200000000000001200000000000010000000000000000000000000000000400000000000480020000040000020000010000000000000000000000000010000000000200000400002000000408400005000000000010400000000002000808000000000001000000000020004000080002000a800000800000008000000000000020000000000000040000400000000004001004000000040201020102806000000200000022210000801000008000020000001000000000000000000000000008000001020400000000000001201001000000200000008000000200000000000000020000880000010000000000000000010080000000014000000000010000000000200000000000000000001000040000040002000000000008800000000000020001000000004200008000000040000008000000000002000000004000020000004020000004080000100000010a0040010001200000000801000800001000000000000000000008000000000000000020000000000000102000000000000000000000004000000000800010000004000002000000000020000000000040000000100004004200808000800000000000002000000000000000000000000080000020000000200000000400440204080000012000100040000400000800000000000000000000000004040080000000000000000000000004000000000000040000000010000000000000000208000000000000001000000000000000100000028000000000000220000000000004000000000000020040001200100000800000000000400008000011000000400000000010040800000000040000000001008814000080080040000000000200800020000000000002000008000802100000100202040080000028400000004000000000000000001000018000000010000000000000000000000000100000000000000000000000000000008000000000020020040000000004010000000000000000004100000040080000100000000040000000000000081000040000008400000000200100800100040000000040000000000002020000000004000000000004000000001004001000800000020000000008000040000000008a0002000000400020000000000400001900000000000000000008004000004004000c0000c000004000010000000040000000800000002100800008000000084000000000000000000000000000004004000000000230000000008000000000a0000000000000000080002050800000000000000000000801000000000020000180000000040000000000000110000000000020102000000020000200800000240000000000000000c000008001000000001000000100000800000000400020001100080000200000008000000040000000000000800440040000080080000000000100000000000008410000000040080000000000008000000000000200000044002008000000100008000040000000002021000800000000000000000001200000000008054a000000010018000000800000000000000000000000800002000040100000002000102004c0100012000000040010000800000000010000000000000480000000080004000000400000009000080000000020000030000004160000000000200100000080000020000000000000400000500000000000000000010000003000000002020004000080224000000000000000100800000200000000004004000000001000000000000200000000400010000000100000084002000400000000008882000000101000200001000000000200000000000000000000000000000000000004000000002000100000800000000000000000002000000400000000000080080012000000000008000000800400000000000000000002000000000010020000000000000040088000000010000000410011008000400000000c0000000100000000000000000080000000020002800400200080008000000010009000000000020000000000100080010000000145200000080000000001000000000000000000001000051004100004000100800000000020000000000009000025800000022004840000000000000004000040000000400000a0000000020000001040002000200007000000000000804080000000058001200000008140000000000028800000000000000000000080040021000000000000800082008400000400000000000080020000000020000000000000081006000001090000000000000000000002000000000080000000400000010001000002000800000000400000000000000001000100000240000000000020800000040200102280000000000020a0080000000010000080000800800400000000000000300000000001802000200310004480100000004c0000000000000100000000000020004200000012c0000000000000202000000000040004100000000040000208000600100008800000100400100000000088000000000001200008004001400000000010000000000002000820200000001001000300000000000800402000000002080008000000400000100020000800000000080002080010010001400000020000200000000100000000000448001040000000000008000800020000020002000010380001400000000200000000098240000200401000000000000000000000000800000000000002040080000002400008000000000000000000000000100000000018000040000000000000000000000002000000000000000000420000008000000000000020000012000004001000000020000004090000000004802010000000002200000200000010008000810020040000900080000100000000000000200010000000000000020c0841004400048002004000000320400800000020000000080000200000000800000800c8000000012100004002000000000200000000000024000002000440000000000008000000010000020000000400000000400000004000000080000000000000000002000800000000000000000202000000040200820000000000100000000000000040000000002000000010000000020100000010008000000800000002000000001000040000000000100000800000000200100000000000240000040080000000040004200808000000000400000000020000400004000020108000000040000020000000000000c000000000000000040000000000042000108040000100002000002020000100000400324020000004000000080120000400010000000000000008000000000004800000000000000000000000224000000000000800008100000100000000000040001002080000000000100000001000000000000000000000000000000000000000400011000010000000000000200000100000000000000000100020000402000000000040400000000002000000002002001000040800000000001000000100008024000000000400800001890000000020000000010010000000000000000000000010200000000004000800000000040100000800000000000000000000000000000000002000000000100008000008000001000000000000000010008000080000020042000000000200401000080201000000000000510000004000000000000000000000000400000000000000000080000004004042000002200000118000000800001000000000420020000000000000000000000c0001000040000000000000800000000000000104000020008000010001000000000000400c20020000080000000000008000000006000000000000030000000000002000008000000000000040000000000080000000004000000000000000080008008000000000000000000000000000000000200000820000008000004041000000000000200000020000000000000000000000400000000000080000000000000000080800002080000000000000010000000000082000000000000000000000000000100000000000000082000001000000000000000000000040000000800000800100000000000000010008000001001000000000200800100000000000000000000020000000200000000002200000010000001080000000000000208000000000040904000000000000000800000000000000000000000000000000000004000000001000000000000080000000040000000001000080000000000210004800000084000000404000000020000000001000200020000000100000000202000400000000000080000000000000000000040000c800000000000000000040000000000000000000004000008000000020040000008000000000000000000000080000000000004000008002001000000002000000000500000100108000000010800000020000000020800000080000002000000000000400000000000080800000000000000000000000040000500000000000010000000000080004000000000000000400020000000000000000000000000000100000000000000000020002000112000000400000040000002000008000000000000000000000000000000000000000000000000002020000000400000040000000000020010000000000080000000000000000000000800001004008000400000000080000000000000000400000000000008000000080010000000004800020000000000000010200000080000080000000040000004000010101000080c6002008001000000200800000000400000000000000000400000000000000000040820000010022002002000000008400000000000000080000000001020000000008004080080000020410000000004000000000200000000023000000010000004000000004000a000000100000000000400000c0000400002010000002000000000000400000400000801008002002000300000000020000000200000000000000000000000000005010020000200010000080000002000000200000000000000000000000004000401000000002000200000000900000002000000000000c00020000000000000000000000000400000000000000000000020000400000000000001000000000000220000000000000010000004000020000000010000100000020008000000000000400400012000400000100000000000000000000200000004000000010020000000000000000000000008000000000000000000300000000000000000000000010140008000000006000000000000000000000000020000100000102004010000000000000000044800020800400000000000000000000004000000000000080000004000802000000400000000000100002800000081000000000000000002000000020080008002000000001000000000000000800000080000002000000000000000400000000400000180100050000800008000000000000000000000800800000002020000040000000000000001000000000000000000800000400000000890000800000000040000000000008000001000000000000200000000021040810000800000100000000200000000000201000008000200002000800000800808000000000000000000004000000000000000100001000000000400004000000282000800000001000000000000001000002000000000000000000000440000000004000020000001100000000001000000000000000000000000000800000000000000000000800004020080000000000000000000000000000000000000000000004040000404000000000010020008200000000000000400200000000000000000080000000001000000000000000000000500002008008000000200000000000000002800081000000002000001010800400000000000001000000010000004000000000000040000000800000008000002c008000000004000000000000080010210000000000000000008000010008020040000200800000000008000000000000000000100000000000000040000000000000002040000000000044094000000000008008c0000000000000000010000044000200000000000000000080000020000000000001000000000000000200200600000000000000020000000000000040000002000000000000000020000000000100100001000040000202000800002000000140000001000000040a0000000000000000000000000000800000800400010000000040000000804000040000000000000000000000000000000010000000000008004000001040000000080000000000002000000000010480002000000100011000000000000000000000000000000000000000000000002000000000000000102000000000100080000010100000000000001800000000000020410000000010000020000000000000000000000000000000400000220000000400080000000010000010000000000000000000000000000000000008000008000000000800010000000000004000000000000200004000000000000000040408000000080480000000000000000000000800000000000000040000000000800000000000000200000080040020200000001c00000000000000008000480000000010000000000000010200880000000080001010000008040000000100000080000200010000100000000001000400c040000000c020210000000000040100000800020020020002000000000000422000000000040000000004100000000000010000020000000240020001020008000000004000040080000800000000000104014000000000000000000200000000000000000000000008000000000022000000000040008000200002411080000001000000200000000800000000002000064000000010000080080000000010004000000080000000000000100020004000010024080010000000410000000000000044010040200010000000000080000004000000010000000000000000020000000a01000000002002080040000000000000000100000000000600000000000000000000804000000000020000000000000080008010002000001000000000000000080800880000102010040000281002800000000120200080000400000000000000008000008040400800000020004000000004028000000000000000000004000020020200012000000004802000000100120010000000000000400000000400000000400000000000080000000000000000080000000000000000200000000000000800010000000100000400002040000000000100110000002000020000000400000000000000000000000000100008000c000000000000000000000000000400000000000000000040000000000000001000804000000004000000004001040000000000000200000080008004200000080000004000000050000000300000000000080880002000000000000000000000000000020000000000001008000000000000200100000000000040000200000010200010010800044000000080108000000000000000400001000000000000000000000000020001000000000800000008000000000000200000000100000000000810000000000000040000000008008000000200002000000090002008000000000004000000000000000000000080000000000000000000000004000010000000000000000200000008000000000000000000840202000000020000004000000000080004200000000000021020000001001000000000000004180000000000800000000000000000000000000000000802000004000000000000000000040000000000000044010000002000000000000010000000000000000100000000000000000000000100000000000102000080000000000000000000000000000000000000000000000000000000000400058000400000008400000000000000000000040000000000000010000000000000000040000000000000000020000000002000000010000000000000000000000000008100000000000000000088090080000000000000000000000000004400000010000000002000000100080000011000000100000000001020000000050000000020000002000000008000002010000000000000800004080104000100040000000000000000000004000000000000000088040020002048000000101008000000800c21000000000001000000000000000000020040080000004020001000000000180000808200200000000000000000000800200000000000000000000040208000000400000000200000800000400000000000101000002400030200000000040080140000000011024000000000000000000000000000000000000030000000000010880000000100010000040001010000002400000210000009000000000000000100000c000000000000008001000000000002000080000000000000010000008600000000000000000010000010000000c00000000000000000000000000000000000200000000000009000000000000028004068000004000000000048000200080000000000201001000000000000000000000000000000000004000000000001000000000800000000000022000000000001410000000000100000000000000010001000000000000080000000000000000000000000080000000020008000080010000000000000000000000000200000400400000000000002000000008002000004000022000000008004000000000000000400000400400400080000000000000000000060002000012002410000000000000a00008000000800c000000400401020000000000000000000000000000000000800000000000c000000000100000000808000400002400400080000004100000000200030004000022002040010000020000000000104004000000000000000800202000000000000000800480080000000000000000800000000000000000000002000010000600000000800000000000041000000002000000000000000000000000000000600200008000001000000000400000000200008000021000000008000200000004000000000002010000000000002000000000000004000000002000000000000000000001000000000000000000000000002000004000000000000000000000000000000004000000000000000000800080000020000000000000000000000000000000010001001000000004000000200000005000040000000004000000000004040000000000800400000040000080000000000010020040000000200000100002204000000000000000000000100800000080002040000010000000412010100000002000000080000000020400080400001000080
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def merged : parentMask = (mask1 ||| mask2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2
  intro i bound
  change parentMask.testBit i = (R86RankSplit.branch 1287651327 4 lowWeights highWeights (1287127040+i) || R86RankSplit.branch 1287651327 5 lowWeights highWeights (1287127040+i))
  rw [merged,Nat.testBit_lor,h1 i bound,h2 i bound]
  all_goals simp only [Bool.or_assoc]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
