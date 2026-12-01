import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x300100020001100010180020804000480800410401000102200140008014401012015801046020008120400080024000c600080020088008004113808020c00001404000ac88a400008000848200000888880240000088104008800000804401000c01028084440020248000012000000082c0220000020000004008004448200c031000000c0001200040008000280401800000010300140008002000004808000030010008020a0008008001209001009802007002200102c0000024800800100500404000000002a20804080000040800084a02480000192204408108002454000002099008000008002000020401080002004000100024001a064060002010442000500810000003820090000008003010608000030012d081012a0000008000000006081000002000301800000210081400820200c00050060400100800125000000000425006c14310040800882022500000001000820408808020102100008000003040100400004534800c0a0600060002880000816001000108000000000002a400000041a400a000080900400402000000408214081038000804022000000200020e204400c0800002218088212008002808007104600924e41080a000100800400108100485001800800000000000040100880008104c00409120200809004006100401600044020010814000004000a218028040002480000010002849120a8080611440700008820200c08000c2100504220000622042004800044200000010044801084806200264008300c110021051920500440920010410000000000000680002001200480200008040101000000010004020000100000c872401400084108080821010000020000a00042084002c48000000000120a000100080400011000004000202040800000800080000001000182040510000402080302000c205010002a02410000000020008a00a0020101403044000420000080201080304040008c012000220411010401000001002a810000024040508000010018403101000020202400201004000002000188148004000000400810410108481400408020000c0584032200a2000804001210001110801010080000003380100018e0880800041000000120480091008300008000c000000108014002002090010000801104832040040000001c40080194402208000100000000042244a08490020d103000010000204c70011000800091124410008003000821008080018201c0400000010250000c2004000014000200040003044844080102810200040000040088400d040100451020004000001000400400828200000480420004000010004008a100002002038000c202008040c0040000214410800811001003020090000800200000120088840020000000400040c2140006008820000810008000404081388410000160010020040002008004000100000000c03208110a0a0020402100009020480001001040c04400050000000010880040081000100000020402202000004080000008808208011010040000800001301220000220a1010000c21c0222200000000420000020201000800000003a10023880000044002c100064009052200000080a010812c010024020000006200110008000010221010c440800000100000808004202019400005003002a0000220000110202440010208c44c00040600880080a4808d00c08a2400212c00808c60992308000000020a0000000002811200020002408010040005042000001010405141060aa000002405049900000200000d02286004860021880000004004200004ca040102000000010010000080000101900000000400000601000004000608900201510000100125000108000c200218190000821000000400004100820800100000002822000043022a88000220500900840160042300000000000000085040006220438801821821040082104140000030405c0222480a10004000202400c4000000300a10040028000600388064e040948000810800041089004c0126091800d000040000008804001205020a0080010088908880e02118101004080300200890408010605001002002000400508040011225022181006010804406a03000102e102440008104000201000000001000090001201180000010a00802200000048002440200028080640200841000800040c00822000404002000008001208401400068080008a124000000404088101008902012004802200200000000008c020000020c4a000a8084e00002000a200080002000000980240000000010040010c81008100200019000a0144002021000c68002200802080000300104048200000033240804403000020020c0010012004000b0000180ccc1040120008000049002400981000410120400880304400318000020000000000000002401142021001000010040000008000001040403644102020c800218024c801000e1400009404044009000400800020806040000080402000460000081100004080208301480022110202089204010480000824081109000e90010060020802002210481180a25400a81000a00000440200083800408803050102c011600484400003048230ac00010900a188000648001400112040160080020090120102200202000400200c00608080022008040000c0020a00000104040080120420208820001000008006404b5040401145002010109209000441021044020c0000140d044860000041808688401300012424841001004c2610012003002400002202004000c01c02203a800024202201000081204800880000001c8000800b000100210a208004400001a0080001040600c000002000021041000000010202004034040080000004010800400000912241a040000005800800882240030040421400000010046080009018488009040092000008004110000020040800029000200000000000a822480030810020802040080005000800120080882040023080400002021041922412020001002108400008802405021002002082b200202400020020802001004004006868006002000443402a08000ea248920008246010100a00220003000080000190060000008032c010263082000c0200094610008064112404000014808000400c008000000010c01040120004508020820c000000110008040004003010008400110001100010100300000000040400001000004282200104440a3300018000400200a1830000000014208408000000041120008000050a2400004518004880080200120803120210000000000000000000004000400020000040024000402008004401101028204010000400012000900081000000000412085001004220018001043090001004082000501088052200222000202468000008010800400001000108104000000400680000000000101400000d0020001030011808000020000100040a0800000000048000200000500468049020000440002040240000004c11001011020008190004004400800041004481305090040800140820081001180180800014002101000020080008201a820000014108030060002455002400c107030004002020508200000004322020000000038000010004102008100800020000801000020020000010403802481001000000020020010000110001a010460801022040002000601000c00020412002003000202010010000010000a002123800000200080601011000820082204000254000008080a2810020000049004000003280110000000008028848040000018001000400a0000100005014500010c0100048110c000000000000050040020028100840000400500000486024400b81004003210804c00010400100110000620380432842001001000008202303080000400402900008066000300000002012000081020040800121e0001060001440d000200c20082842001100882204000001011289440080806280000000b28000000000302000012004401e10010040180200080004010011211200042400000090100440100000360010022180044c00220200220080000600040000000100010000980a020000400004012288100010600820020184c2040004100402000000100820060802000044c070100202034000a00001901800200000304084400010600880c00080000820109600480500c5100048000581a00020402000000102221110484080e0800120404018232018804920082c0080010020014022801080811204c3100180100440040080c0018090c000080902000020003000000020010001210c1008200101200000900a01c0480040008012440000018001400000c000800140200220653120081041004400410000900600200400110404040d1000100080c8402400024010800040004a080189001420101000200480000280100c002000054204011080902000001008800501000c2814008020000000400000880000481201020400008890000080048000808001060c000019a103002042000404920000000200012014430000807408e0048801440040080001000104100201c0120c20104080005212501001b000022000600400000041170200000000000000000980000800c010004220c00021000400440104609cc01c0000088024818240000914950020204080808098000a4c101202801004102100080120240002004000060100200340820800440840000000880180010000082440201440082641140200004450100408906111140000010000228040110041008000031012c30810000880002000190410014008100044040010422403008600044031200009004001250001c0000200c0000a4001208010009020201006080204c1000800120084002411080402004000100881208230010c0029183600b00c1000000090100c204008010048010010000101042002048000008200001002100800010400c0048018008000100000200001000401000000400400418010449a010000001401004000600000c00400440000c040044080380002246202000102000080040a0020020400001090a054078480880000822c51010400814000040006410000a6008108100100800920428000802082008040e10700000080040000000020000120000402002c02000100000240219000040002412012008806018008100140080a4400a0801302080200c2522a41041180030200500010000800202808000101000840400182051200010108880020011424002240000000d004c4020800002480860406010a040430815040800010000810000000003411001a41049441000882000000210000000200082100209282008008410a003202008023040d0880020080023850014400000020801100046100a8010040040001042010082000202408510000000009000003000088240010104000007002200029800801000000020002000140000801041a000da40e002004200000480401040008400000000018004d0000204108200002010093040120082000000c09420000090004208089080a0100083006500000280040419400800202100b00080040000040040042000080000800200a000024004400082a4910808600000101806021400040400850849000000000040600100400a0201294148340008a32800a124000040002000882208020000001028140080000000008690000801230400a40000204010004000001801a0400000010000007048004a00208604a008010009804c64464000900400200133000102c0080000a0011000d04008000441202050a10010200000410814416420208b054411000300000201005200400000410000888052804400500e20c000488041080802010000000300800120804000000004000422202301a1010023000000a009008080012040020800204240504508a000004c11010c240820802cc002004001200800cc020008012210001241840010a21000812c88100000008810000001106110405000880010020002600422000000001014001000009020010c0160002800000230600c000000600e090400100000002000080a0022500000001800001000c0200001420408004009000a0190400002401040402a02095900002600102210018000084082024500010000a00c0000081000401400210000040080208100010240014050020000800400108000900400000030000400001010010008802800248900d800021280400400004410000000400800840026000040080a02480a4410000008c80002400100480010c900a0230104004004006c1000401208104084004004c40001828290940a000000020201524000020800240043112100000010319020410c000209c00000004200000004004812000c01044200101381000600010260081200000008a03000c10208000100180010100001342810000406061283000081400000402120044000040200200200200200a20200100060080800048020000008022040a0000000000030490101840000021c209424410202008004010110820004800a020000ad016442000018c000008c200208500101e008800001c00c01800000000124019020044022808006800000000826c80200000004004000110001200500c00040040040012010020088400141000101000002510100000030220000014826608214011000001284080040000000a00020021281004004000008018000200208024010040000000000460400400200801a00190220090000002142011904100088b080000104020000002004040000010004030040000040006402800000800018a008020081080000b800080200040228000001200001060800040640100000e4000018000004800401420805080024104040086021012044021022204000000010104510240000000011104842001020201500002220001000120a280100062000230008488084000080100a5810102000100800000801000002200002008018061003000000400001000101100040020000800000880008804402280800a0048530200008a080023000001480000040000a104000200010500000c6881400009204000000084002000400900048000000000051000000028200040280104930004104200400840000201080808102000120000008524000040048114c01800000000080044206010008204050008800042100000002404001000062040020880000c001022000284004424092801100020130008820000026040208c232000201081000102000410120000045b00006012000004000100c0000290004240022008084424002009030180613090004000204000800081040c6000990028220000400045000e00100000080402120808030800002039020002400300ec00002e8040511046008060000c0280000840008000060403140002000000628020c24c2100011408024020000892a02008040000500008000000000000483508000400601020010200000002100100421000c210020a04000262084040409a00800080004204102004800401100008000150220080404000130012002000006106024410200020008000000008001200400012001004c40026902100028044120401200001002000000000808400049049004602000084004480010410900503000910000880002042404000010280e000000602031508012200000807000200200c01a608c3400801b4049014040820201042080888220104000200080008828202020804c084000400c080030e2000982400100100808441000c00400800a0001024000050000400010000c017230020cc0104009500180280204040080261002302800040804401a001a0140412b20400044000004048400004080000008c10812000000080092101c111000001640a101088200a08a00000620401000a000900140088140000220500081856242122001000a008000089000020600340800280400928012802160000000405a00005380020821022410800300000003420006800911003940104220801000100020082401000400005400420080000000000088128010080640100098024040c000100000222c0002000084008004440000801142020245408200000004043021000002001004800100040010040002000090000102400008202808400124000008a000200100010660800400488004000300005001a0000200080000c4000490008828819010001002008200080088010000004808120401042888c050101004000080821003910080200000002044040a0101080004280800000050000020010100800400051000000003100080305830208000408002009c000044904c003081800004004600020461080410040020008020000000005010100000080140040000000834044006001220042014000040408000510089000000032141202c40000b84240001004010080000000000600000000891800504081100000004000a2040000140004800400000402c000480004040b244c0000d002008000c00201401088d0810408010040008000000000020000000000040400000016010807000060412000a040041401000900004102118000a0002220000000a201000000000028808044000004420400000000000001b04500040220a20012040003000000000811010a0200c000144180004040100008040000081061080600601208410000002082a244c40620014200802008a00a208424800c2008100480824000000401400006204800000400048000800000000204001900001100000000800100010400004002004404000200003419040000000000044204004000008008400000200082088002008000100000200000222020000001680000020080052802000000048423040a81000000000102002822000c02000400086a4808000880004002080000600000440984041001100008019000005004009084280080100240000000190040180420012458002411831002182600000020020081422911000800093001400421400000900042004800800400441804001800010520020001020100114005046000070000d84b1004048284008420203a608004009e7302180418400001400001104400a0040400045042080008000208000809c104000800000824043024000404012a20082000202808458a000014410200820000091106a800802202000000018040881e30840200004221080200000840c004000000100000090000314001010c200004a00082401c000002c088040001000080104000000150000061020800080000010001000000000040080200000308800001000001000108000510020800800800020a1920001230100104000040020000080020184000000000000200014c000412000000002a10010a00140213060898010012420000000004060423000000000000000a008040008894408002444802004080c0100001800000202208b000044011000080880001000000880000000000100820432040040b8a09800040400824020200000010001440004086000000004102001001100a00090040000424048288001082040002b13028000080000000800100200002418010801861404009000002300810604812000807888c00000020180400008002100200420020080200c10404100880102100200858a00000010004220840000e003200106204018200c400000d1800006028300000031400000400080100a12412a0000410c004003a4a8144000008511a00800021008ec430910041000088800284208c2a02086001820000a0002030002142302c08000000000c00149002008118800014880a200002008090c2000a09400060004000244006020010204c108000010025082000000120402100010000000004021400908001200c0000400800014460000040600018004280020003018260062001044800680000000000011020000110208a14040180c0000100001a1842005002008c008000080081340010200008000003004c1000080804401249800000800000002208080008000085000440000080000080400020000000021000408002501321110008000220000888020100004000120041090000066030100010808000004090104000080010000818002032000404001000240b08010000260100489004000000020567000000804806200001008411004c00040c040043104018304000010201400020040a000004184400050010c8821002200a00804760210880801000400008000002490000000804004002020002040008020210406404a0008002000200401490a02400000040803010283281010000102000440802001200480012204800000044028410000200510081001020580612200022154284800000805c4054600040c1902a20000004220408a002088d400aa002288400048008029400004089820080080020110001b02028a084210000040902000400068001001114100120000008081000004000800200000208c0804402020000908100100010400610044080080010004402602600426006440204818420010008400040003001620022910040800000222500004c480280802004080000020002204284100400108000000024088011020112400001c00c50200100000080100000400084020c0000200000a2c00080001100801000840041000400119040400029806194020431208010400400124040008020000008484a81000000c8000028001800808264100240802000100002000d000060138080000008180128040000460100000080404130008010000838000800000140510220c0000000121010030008000084040000004010008c20c001086400000013240000609208002c9200102008000200802419480028040408a414802000040282000c00840001002002023100000080402022000002400001000000001482040800006044000018820400930408042200010201808540000a444000480500804100802400110021020a0009200200008000010210804020000248a00000040004180000000201110a01000881120001000600010000104600082000000810001011008900042022000004080020000020008040200100010018022000804000080080110100881200900a130000521080120000420000258c000024054019020888810098204092800900440040500880200034c0841000800040128400204208280004184c088400089004880400002400801009a04809004010003009201000004004000080200050c00c02240020100004020020a2800000220000004128c02003008140008001110c00000c04000019000840a2000008008028018000000c020009000849004899204022042459144880010040300109000000400100200c1102000011a800140500000000c0020800000c41460026100000200820400100810001004000408210019002808022464008000800380000080000821402004002003409208000000280321110021110204000040802c0000250a20040000010008448810c01000044249960040040044004c008010860008011120000042021000b800000240002004818040920040000001000001004000000000002008440000001000000118042812031500020a080400a004d400009014010000000008089180080300080001040070450000200210203408080000140a10040004644110000001e31800019200192202200020c2428040400400000240240011800000100008801000213000000004000410010a000410010210044002000012600000002000020010020024091000000040000408800001080482220108000008270100000002411200210010000042000041000048001060400001100200080000220000120000884000000000100080004e0000008140048a004080401410051000c07000640100c002200400800800080000041022024a300890440d0000801800501244400000420859000040204102000808808c00608080100100680302200100401400860104a82200110250210004000000a40104000441280001000000100040000090822400000001200120000000231082600047000088000130409c0240020008210020020400400000000010408200202010404000000000001004600000a522401522001010060002200a001210000000008000002813200000014104200828041240012506000000000408900400c4800000004014002201800046240040cc02000000801402000000019a8000002000100401000610000c0102040928080000408021000201001401000000004002000000880000040080002000022000020440a200000000004094018008440001000080040000004004202000090800240100c002000080000020004804095020011000840804000200100824501144020000002830810000c0400200e80004021010808b002046080083400800600200400400042940311014000000500302010001000100c8200000400880200010400a0000106204804003000090010040382c40100044040212800401c00000c21b90a0081240009004000c08801c81000400300000800009020c01440000180503104190008080400020448020003004000000c022002a00440004000800000120012400800007d00001000000700210200c30400401100008000012a00000441003208004002420100900004800025003408100400000001404803a00000040028904004000821000000080004c2014008020000200000000890040040080081004012550100000000000920880004000020000440003111014100100400004c422a00000000120000c000080180000100900000800010800000102040010100000c000400000090000200000080000002080000d2244002000010420420400384400200001800002c00000200880200010000000440000000300582200081000091a00006211800009300010100c0004000000408024200000640120000000000040c50200480040002000000010ca0c080000020000289104090041520888020044900001000190000450104850040080006402044001420108501820081004001004080020008240800ac108000000004040805c800088800090000602b00a0084044004101a4400000400034819400800000003a102a22400102000c000000008c180204000400400000000101104000408111000000041400400202002242081010420020120020094008024001804000020041980400000802000008001025010100080010000208d42400050100c002000020002014640032200a4044a002040201508200000400000000090004b04000401400100080006160014090d322000108000004000080801c80e20002920000800110008098004020001a0082880000010000006080a0040000400020c00000000000110504400002950260000010080000082008012004006c0400004100000008090b8c00a0004006080008c00050084010a000003008408143008200000080001000400044002018498800880644050258000000916240900400082000000000082000006000000000408004000c92101001400262c820480403040000c11000210020661a0402c00200e3001824000000080500400000010004080806588040c204000a00400010015400800cc02800005000400040010080100020000000000500c00001904080210640000010000001022000824200000090002180124010048080222200000020400403000100010000090008000060000050002002414821952408200101308000001000500a84308088400180000000208020000012048102026010800b0844000000202018c0005002089000000020010080a000008013000108000114000211008080080080006200001008004e804100000800003000060040304002020040220001180400004010208052800040000000008000022080201026004002200a4401000204a00602004409010040000104002000200000000c0020004000008078420010100401940082081c08b0841122462200081010000001c1000050800019000012000200001400838400c08040110000080000200101800424800400100481000204010820a000000402000004001040010600000840800ae0a0038002140082050d044510000000208910010002480815004140080280088088c508000800004500080804148020001000840008400200580c0402204889001102000090080430010001050008082020009800001600002000800040200000000010182841088002300001010004260500100081000000000001002810001900020000003028840045820000c020800106883000400000810660c020441001880184608004059200401102a00a04090000f00800c000400000c089004c0420a00040200011010414000a412011024d49003000008080e202401801100200001045000000002018020000086000140002a004120080204404130010020004333090644084008001081c400011090000040040b601800600404200a10408060801100401081280200010028c402e0100340000040010101400200001000c824800640810c40040270002880008024048408c2000040011000004a206210088000404080209006901005080200400200010000022080424008e208108020908804809004130028400061018081020004082000004210094000020080060110000010000002028820400000080500018000080000a400640320040000088800008004004080e0084002006013800003003000410010000018a800620c092000080c01c100112000c10641000102000108412000c28000000000229002500000000083445100218008540a000099800002040041080100048100080080025020081008801110200200000020a010400000160004180400113020010000a0200018000410000022800000400000008804240000040002010024280802041000000808800400001009038801108100110000004100600541100002000108840008880000421024002020188008050282008220012101810000c0000000004014200088008000802c0022000460006224005003002002280a0b2000700020120980020400088c8006400c01000802e50342084030842012001800300408100000c000010200013420080041080289010402002001d02001804084b0004010412044304000010800c40000400000000210000829b0102884a009000400000024034402002810000002080000124880444440000000090440920000000006101000c00102210000000010000880014004044400004c0002a10000001100400000010020005000110400000860002000800002020008060001400820000828000104080800241010100000008a4001108000100000000080710445020000004048100004008004021020118020708004050454221002000000024200800000c80601220880800200004018042800102100280c02040010c08408281152080800000020000700c202a20100200001080a0084000061214000104080001000008040008000000008001088208000480001220002044100008006208820080000082404408201010a0400041298000a00520000042044000034018a020002400013440004000000000280410a00880000000000102008000000800440000400548000a00002020008000800000000204100211000892000088002180206004a0000190480104000424808c12411480400404100a04400cd00240010110050040000022000820000800890c80000040010481040002000000400003011226000021600000000004041022008000008200200000000000000052014020000001012c822690840000a9140422000008411403000880c21401109040042218080008181070011020e8048222001108140021101011002d020008050400800081940d08400001000000060100000085080301008700800248102900008084420400004002a040419000a02602800282232201000080040000002008020091001200000580000082010480000830085800000020009106000060041021480820000198004000a0008000000004390000001402012103000000200000008900010000049000a10409000001902000662800194819000000042842000404000000504000008083020000012200402800010000800000190000180c08464008820002020050024029004800a000e0024000000015204900400102080000001910000300400220009000100200010080000e00010001136002004108140208620000404180200182048030000001e4c104003014804002010020001040808082818004105000281800002041320000402100800002041402200240000208420100080100001304030210d002004004000802208000000228601300a50880000024406000008800800040022001102010004000110400008006028000004282088010418800a0201000100010020400022002904418a28000004012010880000140670162480060004140088005000208800c0012020189000c008044080c08021084000020104c0400080002000280001300040002d100c0006004811100100000000601040004008128000041210010a80004802200000021c0001014000000000000088065000001020008144000050001008810200300084800440020000882118000021201002a02205220880000080060404001020000088001000404000e1004100011000004000560000040c0900008400001401400800486000002800000620000080010010202020200001480185084040204001013000400110000004000001011000040800000041008420002001100c0000208012440005002000200000000100200040809014020008c00400010400000000000084018800104010000002000040180100200120080040061002010004800802001a002800050020020882800024008420013b30801000300488410000000404000110080208800110006042082881080110202020040280400200082804880820001000300b00202020102250002000104008800000104005880200800800204821000103000800200110400029018140a890421a00041088420910001147a001800001c08804280400408500240120010000000350a04404001438041120000000030009002000820000000001008400800c4224203c00800020c8002008000419020010006044001100000800000000008034024002800001082800410084850000100004000400000002800101004000100800018c4000204020441a004000000c2140180400000021011404802081400414000200220400200008420403284000c000004001100028000801000000200002440100020142400004400100108300080040020400040a10000008004010120c800820000600b800c000020008001400000404004a400080104801020144100080000000040041000800000000082402110240c000280020000030041004812290400000401400190000000000012601001104100800100000400020080010084900c4100600001000080221b00102019005000009800802000000880a4006000110000004002200020a400001000080ca08001c8000414462020000004005400801116200601091800048850201229009020002000c800400001280800080000011028c900000000c00c0204000009204040001005060040004088008000c000405041151640001000000000440c00024423048180004000404100001c00007046080010120a608200840000140000049000800a100088004820000000008081401109001006040020000140811100018304202400000000480041100103004040000020108001120100000800000cb4810800081000000800400021000082085282000000402000250010000040242280020008200010028801400092000001082320108028020220001206000400400046020200000081012408020001008000244c005049400800400608000000400100000104120000c000c08204000000800c080220410000010400318400800600000090108000000018024c00804900200888003110120140004002000004808200310200c80800020100000408020002000822039000841008000080820001080d301800800809002100008000401811021080108000000000840020001400001404401116000400040800889120000012800c006004001080cc0202010c00010000012000019000800042400000404400010040000040100004200004000200008002040144500a0000000000820c0000004800200312003000121068000a00000004044000400004c02018c06002010212000100014000030040004204000008c01c018200000c00000000180000600100008000000000014800000044108208080408011b001200000230410150540003010003488080180008000400310c1044200410481900480c201c001200c20480000044000400000010200044006900000830008000500008484020200000000022000004000201008000053000020084000400210080008108600091005440004012000004000010050130840c002085800001020204788008601110c00442e40002408000408008000820cc11000100500092640020150408002206093290400080800084c000800208001080000040000008022020002000000088040010001009b000000202400c00010400020001000c00000400202034402000000004400000102400c011122011008010000100e000024c000000018204312400802880c0041010408880820001005000811010030820000044508004806000000040020004000012000490008c200000000600b12851208c8200018100001042000240008464012001080400c39020c000080002a18000808400020010000400a02000c0040800a20008090010048000470441001120034048c2002800110850604012880150040002108808000002040001880010a290004048400080700000044820288000e00084051004800102000040000408024090a000a041201c824480a2e3021e008000001210291500000000002084282100880020866010c400800000000401800080300210200040000881000100214000626412000001000880208202a085940098202c002000010048240000824208430018108210200042010014020100088000000400000d040802000b000800000200b000006002112404004080000000000094038000000011202400000b0046200001000004800280331204888020088000090080000008004001021101000000000104c300800400009c100248001030000000010008414008004800000080040000284300600100010202000821010208058000890000002800002010a900000020004001008000c00148000040000001128c00820001004000000808000802400049060100088000008a20041820215000004012008001000040450400080008440204000a0084004800089050811011210800080600009000018006801001010880800201000040020040008040100028100000021080a080880004104000900480288a1000480b0000161140024062918543010c102000008481401000404000180002260040820002004000010a0c0088006000d20a000002900040201400190400030100000420020310100088402a1000440008122000209409100400000608002080102008400000001098000002001018200802101006040040004022008008401100000a04100000000086c840000000000060080000010004000c0000000080024898400320500820000020280002208010844424011000014004002110800600820e05000080820002201001140401084180000310088000000000000000c000040002680010011800400202040100004080208225012000008114e8020800444812003008800000000320000020200201800000044000000000000040000045820200204000980000022000008000000848c200800400800d040860061204180080020050120c00030482006008004001288000000000280110040208000010000004001002040010040020800004140000000100012401530800002085222082804400931420004001100020880480000100010800058010010008303a0088004908040c89603001802880210084004200000120200828001008008044811408020000001080000008004209010c88820604000000004042100002200091005080288d00201110201900a4000008800240080020302008250400810a49020801082004000002008c800940002cc0000c222000000000800001010021204002200005000800480800808080405920050008040002418028000000041000100600300020004004030000003081104400060408000120000010000000000004440042202100001000200008088262000081801002a02000020230000200100c000000900104012000020000000001010240000000024241002000040000104010020402401804440000000204010444430100881100000004100004a00040800104048200100800100c484000002000010000004c8a00004812a0810000c000000010000020081004001002000200100003a0000204300102001800402100100908008000820100180208038100128000041000300840001000000080100020000828840004200180200001260082401000001200005800400000944100020010080000020014401210420080008d02850240a48008028000004000018404680b0100100140830013000808104800220c90228502040041a060840001186000104001a00428801802000090040100000030040000049400400401008804880000005000008000820010041008000002800800344090180800000811000002000145440800800010019090248220002008000122a81000a004808080c4008040043890001ccc008201040838004780001090280202000815000810200020814000c8a221082260802204080000000411300000460c40014180031060204080800c200000000009020000100040e0402101440001003020810020890004102120000084010410010245000205100000824041024000004122000a08c1480100080100e840010100500828002002000106c800041104400106000000500440210828080000c064008a00000030100001400145028820000241008000008460100000000c404001800148001440000040006b8001089848241806000006000601000000420000402008014400020011080000088340120002820411001008005000205000001504c000000400401082000207000109010004006001020804021000102000611020120000000005200200116002462000100084200081000004c04000104818200000000100081082031000485002a8020008030008000002004c509002020041804082010010410010000520078080000000008000240003040462402100140010100628010040200040820000080400114440020000002680106040801c00a000026002021440800000020010004044002200800887c01c80404a200600000c0002003004008240c020028022005402281204080004038000010000802104003040002210002000c02018280088340200048c80022800010002000002880080002808006000000106004e2401000080100000225410a000d30445800004400000910c00208000000080460024001020204318c0030414c0100004000080040000040898460126080000009100000104820120010108036004000300c034000000209200000860500300190050100280024042400450000008a082880200020c00b0090208240000003020000a80000200000000021020a000380021089181004102001021400001029301080020800008040c40802091088a0042000038400004480184000200000200000040082140800400004008020404804401004aa0045010041051a41032000080100004080040000182009104b14400008008001044c00021180000d0048212101000404804001000005000010440410000912101001000022208a82e0024000102204e00400000a1080040800000814200402002800108200018003000446804010008400903280000000001200020000044010970026805001100080080816000811c0104249201424021404380099002c0e000400800049a2100619004900012244000004080400800004020000900008000401020808c000034021024801020051802010c0437204003100002104000384620004809040011000002200000661882a00c20045220180000020803101004484000400490800400000000100308100010000010401101000080080040010a100308206800608802008010201000400080000808004020000000000020008000800000100000180ea027006062000400008600a4088080000400012401a00006105001420080000000007000158a06400310100840011020000406048504020a2881240002000012204e00000454000002004500400400620000088000002300081000002002800044000100010401a06240040024000040108002000841000006140005204081040401081482000002004030108400c1000002138121200010400435882000100000e520080c0800087001000000011000020080040005002a006104208086820024c8008000400000000010200000000000000020040020000084041080801001050400600000c020410020002802100400204808002c2380a002000c010000200020c024000c10000400441120080010000231510200c000400000420001001022500040004310008210060c00080006000400a01c000004040001000000000000584c0841101400040c002099188800004800140490000002000502282000800301800000448104100102001200480004007200000004400441002080000a0d104001a208220b0901044008480300e40080040040009021004014610400400020040144010008000200100d000000008200c1234900040000200082004802502440420010000000010925000200c001044010020023014100c00502020200c0000100040080104400400030d408800459280081100000090c886000700c1005040082018d0444028001100008806600830000440000028012200040000a20a004202430000008100404010200000051224000008008401201020802020200900002504000188004000050a2100210000e108280c0800012001080300002601a104c00200100a0488060800202008000300000081080040040800004204000000000a200030402000200000480000000a0010e10043000009000011a068000a019800500000010000802141300000090220000001100040400001308813600410000010020102012900000a000819204403420002000c00040000028100004000501800011100600080c000400014002004081202000000b10900040a00000400308a02020480802800100065002008204c00202c0050000404104010d010e00822c2020c001142080030808220500000448000000808826400010001b04cc00040000000100200300012810008060a0800c842008508124838200220020002020000008800c040112011084000005000008d100000014020200250010102000002000006000808421800c020020042041900221300000090028010000040000002000a6009000000200832206c03200002c4088e0000000480110008224003c8c0a2010818005800000000140a0202820000008001e0184800040a302450170240062882084080048020028064480200000080380180006004001400002040000210000011910000000004100500a02090220403800000000188008060000008001020a00030a0000440022002008000010a9000080006004800040080060004480140100200190008411808a820408c020820440400801080285020010012a012040087d00000088d006403000004000400410080040241002006060208801410800000200005082044002010000400000472001100580402200400800816104000000002700008004800281200000008182020480108924045000104180005014c000000100800801803100060010804012c0783020480004221010020000060200281a006000020100028040220008008960100000820004c00010004810088102008808000806008020c00004239800882000090082100204c06030010100005c00400000049011020008020002408026010400208000100002a8028000820000a220a09020800040082282130210010410862001000248b2000000884110000021088122020080080100080600110008000020004000060000248a08104c10247100000000204194202208000023404022000240010880001000018000008020800e2002008028860480240400008002000944409020409000310001083100026020114000400201220e5000030000000a00001100001100000444000240884004801000080200020040000040000d000000882000012000480b06000005b08004000008810818000812002804004000009320200006800820014000206040000024840400000004000000100424082100000004060310300895960040014113200050014810040806001008400040000100111230c1202000280c08280800080000000108008e030032500004080c840000010080202400004000002410820110450804000406001c224000201403c848a004080100030022012004805008400040000000001084000201410211810014008e09100002100000000098000008040444080002001000091400102000000280000808000008e220a1000040140908021a000000010980044009000408008000270001a008a0090100098010040000000040000a01211a00480041000003041028008008c05044800801020080000000004044220431440000008082404000a00000000000088020081a20800000401100800000540206100008000400031008906000004c09204048034080200040c0002000842100410184108290000404801008200186800000040000170aa010000200109000000020001000004030100004002001000002088009020400000c20084800002806000c4004000240a20208d44902002a000000002080000000002020a0000800204080400410442200080001040100218200241004000640000080001080132400100000202008000420240200060002280120100060014800000002000108100110c082000188a0410260003040c84010014801c012401101000048008000812010806619051880000000201210604000011002040900010c10c10010800840180902100000402048010100008008016c0001400000060900040001002100408902000000000020400001000008484002c18400100c0008308408000000020000040080080094009014000220001041042000d01084404008188400a00a4302008004001020a0001000802402610201300001040000840001000001000d02008900024020c010400080000100002900040000040026004c26001010a0000058100000028840010a8900008002000209c010085006200160600a0004410044000120102024410400200000280c022000102c10020040080008104400004c01400006000d820108006080204110244271028080000002420000100c105010200ac00000000000122400100000244410400030400100000002000506040000820080001800148104040c1009b204884000500000828200060041100020166080040000001b001204406080200840001080152410802288001908100080010020c884028011000080a00620050200060024a000095808025238003009004880000804000800000820042024012001005850c0800010400001210040409810440800104306261000000d00090020008106400215003000cc10421200402340044000910228040151050000840008080a04c90040420000040000000000000c00001000008002008432110120055050080004800011201820000200000104002000100204002040060040000002010000041441020000008199807000400000400020010000204000400202000000020604108008a90280000048070010100004000000220800a0402030010000200040080008803202000008000000020002000408104000000010a201002000000001a0400800100001080802400b640000008002120a0000090004811000080e0003000400200020008881000250001000498c0001800502000000a018001008c00300a00400000104120008009822810080000000000018400c002480000098024025002001004026021301001800088022900414000918c050000010030000080802601308100420000000410086602180281040810008a0020140230034002000001003001400000020030800000003000040108000020188900002202080800008a0101000100844208000000a7004200000004800260180008080050800000020840000000000000408104990040c0408014c0000000000001000010002010020000000020080804a0196300000501380004000008240084440002004400000c10002000000100008021000808801000000221480200641000a00400891204088c0c1804011101000000402a00200002100000000000b091200100044213000018008002000000100400002000400082240104000c0000000800000241002000041861000800000401010000100080000008220408000c8200108900008248000001008440c023000100000000e0506020208011008080001841000000120052004080000201021491000802930380708418040000000004804016150000c0000228001018048010400804014002401104a00040231000090000002202008440002a008000000022c081420c208010000081a000002008005011400d80054804440000000010048000083000000400800200400800102214804012000004900200008608100000000028000010100006011801048c8204000820c090240000c01d040070040021024001008030420000000320440000101080008029010400000010200240180004040000860040002b1115001002200102451000800000011040800080040240080008012098800203020189002084001200d0800a040c001980802011214040600440012400200000000200300000012002040124020214000004000200041300000000c60000001064108040020840300c09000c00200401080811048110000238404006002a040c0014270200018000183880002080100030109408000044100480000112000900200001008801084000100a00408000006010020020040102000080400110080015003082021004084081000c100004980010000000800200006801002003006020800c000000000400600511800001000080002405020100000405000000080800c000220208021c0222000010000007102208404000614a189010018008850402500000100010825000020010980a003002200011000000001080880041842010104010000001000000280149089008804908410c040010a800040480010040021011000884000060820040040088400820200094008020088001a00000c002008c4041000032000401001801014200002600024000000040000412000c03180101008100048100b0840404100004a0080000004112000200410100000100020100014020002206010045200049100000180009100080820281028000004800003400000082000000044490020022000020800100000004282040011001880000010101004440012041000ec110000030048000040000000000008000888022001000005064401600200040800200000000000210020011000c0602310010c00281102040001c40e000000600045001000200800000b02000009004a1040004000200040200001140040010004000220040100000000020000004710211820205920803000008100200200021040081123082000801602608000400040108088200000802810800002084220028004400204480020020124c014001046080008000000040000080a0010231010000104400400080880001c601060000084000088080006400118022440001000000880a00310008100000000018061002000021002c10012092c84000002210400803000000049010e00000180e00008421010100000001420000000c21030000882004022800000801000810204b8004c00ea208204c40200001040000400078000000015000008000000600020310402000400082888200002210102800406210800068000009000108400611a018000004092480020084200108002000c04008140908480002100080002800002082040002010228800c05008049900000424000880081807049046008000603200810008d40100002004210200030000802000000002000040228018060c208080080069002800430000a304020008080000001011810088202009130c800600060070004004000088000000020608140084080388000010660220a8080240435200410040064000000408008200208900800020060080100044204081808c0001030100205401900000840000008018104802e1181000100000602800020040000104100002100080000000102200208704080000411000004010050800000021040002040040899060004c000000030020019a1204100008d00001048200000000184001a2c000000a043120800001080004100200004022040000045018404000640a13804000c90106018044002210000807000661480110010200300020802000002008000080004400020a0e04000004480024a010001802020402000106402645020060c80012004008820021000440a00021404019300408050000a00888042083400100420000040400444004000640011820000721c40280000380d0022c0100008808120200a020000001041006008004080000a04000e4028400084c08034000020800008495004000009406021000002000010c10000c0000434480000080040804908402000000410000200000002040008910001240100360121100c200060004011000010000009842ea0002080080010008901061a444040000021420020024002004002001000002900001184030120001000800031404600000200c00402110000008244004011000ec000800000800228030000000880009008380c00020040841604826002018009a008000001081020200000124088224002000514004010404090004002008820001c000201140c802211000044400051200000000062c0080080400042010000000204082098000438000401a000001080001000004208010a040400040208808048044121001012200404014000000400000804a00200020418000c03004000108402009810c42082000206010400880000800300442a4010008800144250029d00008048001840002022000000000004010800010000002090100078000624223000401010140080400250000080860090004080204000400000200216200a04180040000080c00000100401005a0410004013001a4200821220800040000200008000800403808006100050300008008050000001040820445011080000028000031946018000080806801000000300c10609220040000000422082004218100204040c02060402008006018000000141444802000500c010089108a00800a4002000801208002060a084848000420200000064109088010600058610140283842101041801300140622c8006c002008201400a1020080090006400002000022c4000000a880302210001048162400004045001600000c418000003000800000400180004000002072015081002001021c10020100000010008020010208000000200110800022200b0410000002410800800000440410000080024080100000800010a40002086100012120088420034000480000082000004410000108130088020001000020806440021c80004094124100020020230042404010801000210000260002800822142801000040000004000e161000422300100404000080800280004011042080000260000800000000860000208010222000808c02000410a405100410009000000060230130080804000000008010010800800080005000400a00a4000182000804045080089000804004401004040100202080a011408820142840309104098408013040190500902000010200180c0112100304000000201020084144081010110000052200003500400041c0080004020481208d80000c0000080208000018001051000002104280000c1400a4120000001010040002112001020027c024011000001400000c4022010210001800080140388240830688010010040020002c801044208020009400982000021384940002022408814200404819804400000001204c100000002010420040500080100000100810040810000004700000200100020b0800010000820409103108080000900802000802040091008a02400401201018081002050010048000000104085c00008a002000040080880a02408020010000003024800000100404010020ca208000240600400c000000300c044048006000008402000000000012016802082800480a02248800c00020004010000004d880780022420112080900000242809004a08621050024080000032000800002e800c002000000000000408c0600110100081000820009041104404018000004001100140400200012118c004a00031041804506000808380202600002011880880100480004022400818c4000042000000800800c4121118100090000040840082001000004804001000128404010180090030803081c01000802400220008000410060041006000004a000000000c890000008004003000401100000640998000100c00004000800008005004840222020ab000e00c0004020600500004c0002140308300018050830000102004046400000c000204408a689818c0001000100100320140880008823000a000001000082a0040460a50000100040822420000400001040000008000000818a0a060886000010340004e4800044004400002502b0840054200080004803601020850802800210200000012010000040422400009040840060001080810100100008000020020280000481044510000014800800108044000a000800600012000002020000024204020000000000018004d000401000008024003104600004a00000100040142482010440001400102808000480280000210030000030000d00002000000000600100080806002020008000803002000914810414002010018000006081008001000108a484a06000400104a0682000003c048002000442000480d100000000102600000000a0405806008200009000800800002020082008410204000000822045002081004480040200040000020121004000c00002200104c002000400004008220120010860009241008a0008041000186041110018000008020002008820124403104000248080c2800b001042041a0811000010000009000402008419048800000022408010600106019000005000401a0c840200601004c0000000408491404100044982084408100010000820008000180400618030010000040004408000122040404000180082100b1040606082000b048800300001800020601800008004000204440a00404001a004200412400040040240000008110840440008000004001400000401802040000000004044024200080800200000500900065400000000a04800800984104300400200400240000088000808111710500c20030002800010209008000040440010009081040800000000200660c4c1004080000010000190020282000001000000801010004c20100000802448100202000000c10218a20100001810240400200012018400044000448208801214024800000044040004000400c0024108020220002082a080000c050000001441010041a00802222408000c001621401001a8c040840008000070000000000024004000000090a21018800000200102018000204002b1080000c0200039324800000010080a0806080200100800000000000080100010015005000802040000422021120100010026000000440000200030000402801100180080310a0000840e800002001c000000d0000208040400080012004440000110400880142c00401004020088091100100009080000380708020014800024202082000a0000023100480204110000020002404220001024091000080000800210850005000001a0080842060226000014800801801060842010000120082808130011c00022c20400200010c000d4110800004011000482860000240006481000002341900000221000c1202414013090080c24000000040b000800004200040780251440200200088000408aa00000000100220010000006044800204000c00040800c8008800400019000290004300190022400013020000802000300200400000000081000480204000024402402100500200000188020a00402010000000002002040020008081000044184004102001400400c41002000400300040000000000802060800204000400a505008404000c020002200440000880000000030401422020082008c0c208105428014a000240880d0030004800031907100000108800021090088001481121043000000000200a0280124090200008c20810121d0084404414012000030150000a080000600200000300012350098048800008008400003200000005000449a008008400124908011880020046422406000011500400c4028002411000410104228800104820510004000040a11400881014940601000000002100100104006120408040404000001000081050a00200084040506602108600100d0980840000000308408200402001000086013000000030040020001104004200a000000000419020004008000004128004028000891080825000000000000a0804080000000210008124081040a002c0010000b000000000008044000000501000320100000004a08c200211000021000008004000921000000009028800002800000000081c0200000900282650011901004040000208010024a000000830010000200180020040300000030048022480940000420e08000c00100000006098084010410000082210040000408060018030880422080009118000010008401840000001102008004000404808020000200301020180240080008000003000000a02000200080800040101100184100408211048804402000088700080400200242444005081220004601280000082003140080010000008000040c0104024004981000841000084004826004004c20002800000408000052000c06008001b40108008100020c000810a0482820080020200000011600000025006011020050812205802004002200000041088410000001004423204a100010100800124c0002088084400140100404801100400000040000b2100d122048002000102006201c400200000403211c00882000010110080000000e06004804001048208400000020c90804098000008509001004d04404190060002008028400800800800082202080158e1800002010402848010000000041404211900400400006008040044411100001c02250051820000420008000000004804849000004400020090f00400a0008080100048a000080000c414200000110800108008000010c01020042800001081600404000028030404800225282080100c000000002414c320001404800003002110000120410020080020020050088600000100820040100100084000768400c00010020023a08100000004228000000c020500020000244824010001000200000800088620000000202000011120000301c08000100400021001d1200209400262000000250280080000008204830000801031000c002c0a002200810c0c62100000004406c4200004000000288001808b0042110804202400233208640000000a08804a0020010218208000000200000c000410041004102380210008004404a00080800201014000000080006068214000002838000800001000241160140000020600080c6000105800010c0000041000914810000000110400a0010520000401200182004208020923040000400100204028100160480c400812081000486002088004001808423001080808180204000004320010820080244220000a00860002c044a000000130111206000202020280080208000810084112102408000400000400600020002041002a00401000409800600802000880408020000000058000007008129410402300a400800040001ac09c02000802a02000200040021001050430810040004201040040840000300009020020020c12008004400101b00c404000020888c10010020220026020010018204800002020180f02000000010140488010080000003012040004100040102099040048002400806003100000004802068000019020604020000004988000b8110081020002100020020098200c0100082208009072c6400020400c800642200100022000000401000400502c03160000200100108909c000000000044000000000040881240300000890440000000044052000000104a1ac701290984803010200081400400360000844008004012802c4441000120400408000008810000c200400021000060819000000200062800000020000484008c104200101000008108000480008c0002400021005000c0940009040001000001024012c2200000000814008008082000001084000000a101800004400440011810100000445009001102401430180280008082000040000010205000280080080b0042102010d1400410020080040000204480008002002020401100480110005018020026000204000000080000800000120c8040000010800022880100a501084880020110040820060000004040000000008000480b51020082088004410003a500000420003001400040200100202411010000c000440421880004020041210488804001020c281000001020180800400620000000021000000004002c000008a506022606000000007000813000000200010088041024a1000000400000150002500020902a16400420003800800180080000300000000a50400a040800008000881080601608a004000100000000800445005004cf40000000010048c00000001008d328022008004002d1020400148008421090804801202201000200008600030000080010c8100201cb40100000090400210042985a04000200800c07401404004480400f42100001841086200408606010200880020020080184008004400000a02004002200860880100240800000000000000048c000003000001401812c1004412028500401801000081000000000600a728004008100824004018042c24120820004c1202098000800100080828802040008180000600802040008040802408300202100401220280008080000080040100088080c08807288380000284010410001040872000008c000004509820820890000000800000000420000480010001800004223308250c28242400000022354100004020800020880000040200a002028c0024820410181202007400022040400000004040000102250064400402100800000a08248c000c00020010000000000142208900080602081020c0430200830000802000000102030008401000100880006018204460401001000080260a00048004008000022400800004081a80040022030010a00004038488804000000010020c008010904001002400300008040091001080480102a0000000003000084400501810002001000c0100120230440a021002085040000000084024280010040062000002030020008202c0984090070200410401044040001800000012200800000042420801009404010000001000448842120020288042232001020000400000330c01080810000001000400010108440080041020400289100000098002018408000886881000004008410021930480924100080418224800810000142020184810c80000004000800202080210404243020000041004006204088480c008400001100c000218000020000202608050c401108000300040601011480100340800011060820010102a049250401000101200a0022020004002600400a004820490d000088800011000c00000010004200009004000800048004400000501200c92a6100004800200001000000004900080a0000220000142200800a400000400261000040001007010000000000000240000000100082300001060140400848102810000180420000048000040a00022200088040020410801000010020992608040400004888000600000000200400001800000010010250000002420080200e88200000000088000000080000824000000020022010010001040000002008404010449018082480048100181023002870008804002114208021440080110004000020020008002242006041800018400900a840020001802008002110102001100800800880020482120210040084608000001088201202080100800200012c000c2030010004045002442201000888008900080040002002000011000002400aa00580208009021c481008201000068281140080008640140005040800042000002500200060000010040002409004090600000004000000000084011000010011044001406300244400040080040cc00000122200044000800110000400001c9300108810010000808a04000210104880a000418000c1200000028c0220004200800100010340003008824a40101480c0035000000448004800000000000000120094010800120040c0044003200010144000100082048002200400820200400103810010244020804800030001680000000200110000201000a040030810006200108041022000000800012002260008201000010011801420c052803840002000a008880000400110028400a030808000901000282010400200030c4900802500218038cc08200020000086060100040c8444402000810081100028000004804000004800200000201011480000102000002000040000000880421301010018210028d00800800140000000292084120700041402922411014024800400800003300848000000010004008000080000000000c0820007021008106400240800a0008020000004422020000020800444020009000000030800029082002a0090001000000006003804010000101000000000000488820001010002000010100000a0080000000204000010000400410109210000008044821080000802400104100800600800aa0020010024000028004a122010800e000240200400020500201801040081000800060044024100014850000c0000010000000020042e81001a1401004000002013401000080200648200440000880001014000118504604401001280102e000c080018010000020804000000004000090024110002004050000801800808044144119010248010100024802007201300001e10051000048106024003000a22c020001418001001000310134300000008249024030000400010002039000400a6100c04004000e010028a01040c0104000800020000801804098c000000088002404138200e0140020010020008000c1002e1000982200d000000000001420000000040102088004008800019004003000000040026098512010820048800000102088008e10000600000040400010018800000830001a01000084001020000c000000040025020a0000c8060c500240000080040001010000204c00004400204800208010180404002000140010000048e80080000403410002219044021008400801081200208500000090080040200002000a00004002800118000b000021040a904400040010b0004210400014000006001100200242518000040102107450000c04690003804e410002000000098064400020031c2a100800001080008000020410200040083080240800112c04808003401100c00004000014c6400000248380000800010808020a402040808081910003020c0800002000030220090000003108a923008006044b0000540080004000010112000c010000a880450320024501004100000440420080000220000c80040088004011010420440800002000300000488201c209128410042012000000000200510a000400001004400008000d88008000400010001010020081480100080009aa04200c800540500a00000048041080488011284206081046091209a88200000008410040000022088000004410000880180408200082000000002010c00886000000008000020011800024240804050004000000e0004312030040041802644c1008108008061040211004006401000c00910005081342040200000100020202400000004020240810200000240900000a032000a01003010400001045040060040026c8000c208100800040800042000084000000110010008088104003044808a200290208801400201140060180a000000040000020070200020803094c001240000220008008500010000440100001080402000a108048418a0021004002002220010000000060000000a0806230401004040000202400800914202080000d300400300404200841230c82040100001c80200810808011008040042882020024001030000020042080200200e001801020000820a040c01904040400001100814010800805042c08000201098400000004122040900080200088000400005892080000100100001128411000002c0a309000502a000800000300d0200128405000080009800300200208204a00024200000008000002080230010c400011400000010840015000020226008200040842402344409200100100041208020040002208000080119000100041000111000058130101c000020024002041004408004500640810080010048120000010200021048200204080041320000200000002001004000020010004022c6b1000c000802000000900000011200280a002a0032384040400200000000c00c40a0308004000000000400c06045020880604450122010024812000000128082400020100000000200002008022410ac140880044011400900422820440100088403740010e04028023022010126400004800000000020a880000810081c00010000005160d400001804041006100000400100c00220000100900064000208080505c000000000905080028043002c6020008806080011008020400014040000200010014009401000400020000291001000128c8200009000000630481120a0004000000001000410000280080200020053038000000a00004001480130048810044024002042801802000211100c0442020091040001020504800892240000008000002002100000407400211d0010004000008041840001000080c401402008920006200841005020006000088804000202000880082640c5405040c0081002060834020004420501200080010000081100042088000204014008000480832a01240000300288012080024511000006108101008a02010060210000088160000000007001c83000008000590010010a0010010001c1008040010200014008002010800200060018129080c400100000001814032001004002100400000284413080000c8022401600800886210282000000020000000002084002000000200000023010440000010104440800420002c000002c0200280048000401482400008620114200000040810090004000d00111008042e000000000800e430c0880180020020000c000202009500010204000000000008000080004000008208100000a00024001c4410480870009820000442000804402001c11090080104000100010400080044481080480808000880250821110051044016080404a280810802800820010400000100008001200413084020600802000208400b200011c0500464080296151001801000902b00500002184830010000020008001021100412a00c000440001500200c84000001408108200020003002621000108301800000041040084024001080900800000021c800c530019001000012401204100080280000811044000010010080020040143808012180019000100010000081c0244200000100870040805402002004008000800c0046005000c08020c8080800490028000000144804480508800680301200001080040001402001000010001808040180020000010000401008081060480200000401010200010000004000058488040a080609000005202009300081200000000600040013100018000000220541000002000084089000020008c0000402140110000042201022001040100100080002010030000000008a0100000040880001090a8300800000000180400044500088082234012407208100020060ca2244100025040000102410024c048280800040000500000000608001023402080100002070800004401020800180680200981000012204012040000001418040a020413220d8044044020690c004000000400800486010020008802000b204000002860028001101022091084404802413205080802000201030200900000101045000011200100810028141114006000000880000c2040100000010000010419a08000002008002000328080002484004004008802008c002c0500080aa20108204081400010084800000122004000080810200300000241110228098200100000000870a000201000402000c2040240820800042842004c100240020000041901804002000008180a0002c000001001800046400000180a00800144448015010200803020000500010020002201000280104400082010624080e4890000c04008003284021400010a4110000104000048440802001080101212280000000a01801080004800a010008020400244a01000c812405010000140000290000048000800532004004001000480150a40320100408000010008000100500011040880020042108000240020011007440000108000c000211800120002000102800d04a1d122c010800020000000819104000001204880002022084496022002003200000600000280d000130220420040000004035404d0018100010c20440030030040100c04008200c00601301000482280200080c0004280208001000410000022880300001000091104c80201010244900208128048230040012801102812300080000a4ca00000005000102080008000000400480040000000000080040220482a020004000008016000c002008188240800001800010000280004808140010001802000186000920700822c4201844002001000e00002420406100400081001030061c01080700402080480020014814082002400004202200011808040004100100140000100880020400000040a208810000100010010680e00821940020002410004003a0000200001500400001000a0100b25011c080208a4004004842200018800804041820000000040180a10400c0000200001000010012021884c200220202008000000101820440040042100000004002000040100044548200480204010020060020003001290a808804000000880a01080005100045940088800082102200100012604800080002004014200900440002000820000823081504082580110008810000a020000004042508008005000002401a400822081800808804010114048000018820801102000a005008e08904200400800880000104100200100000010000010480104007d244480000900080c002814300d8062010318000020210200008000004228080000020010200882000202b0000000000102010044800c00c080411000411100090240182280000018202400801000005208004001000440f0244a002008130081620000002310002000000020c41000c0003808288840c11150046040020000100600020808000800001010000100529030040201041140001000800a40020a8090112880006000100490040901100c00220002084404040080308a0048240002144000a02005100000040040060000000002102008008007021100019480080000000c048200000080008002044188882800010200d02100088200004618012900003000002008100002804083182040095402002010200105800020880005240120100000001020008000000608080008802209031010bc0045004019044000020800700a00600008220028421042000800000002008ba0120000102040008000010000800c20080031384010104050281081061001004004040080210400860000264000288006040002008040000000200000300400020000008004102112100008044c20c600000400844880100208000190840004040010002010a00181440c000100a22003000000085088000100030003000800001804000404200010010045032001002006600708000c008000001000001020208100000210031420000108800008902c00000000001002000100000a04044009012821000040141120000420500010c0440100130810020060031804084401080100049100044202000008c03851006680005000028440c080081001008a002400000890001000840190100220011200800c40c00200980300382048108040000802220044100008200c8800080004100c084002081005008000c420000132004282240040850810070000048101014000008800001a0101002000912418000704600000800402044020010000002062080004020000100480d09943130001480420030c01a00065280088310c0022100000005402000000008800400001184801020000011800000080000002580080020081000802004019810082a60900000000001022088000010004c000090020440000c4c0020800009042000000100000400020100130010000014008800a0060000012c1404000608100400000101020600005000020005a08c01020000040060004100180820101841080042000000004080614080020001204800120210000712200c24024042340010408200058513008806410100404c080400a0d80080400010000608800040000181980440000000000802200400044003a20011008100402000011438280010000000020202001400014040b1002000080010010114018e82400008842062003100508200520228d400c00000000104804222220c08000004582c021000150040081080002200a00900020006520050648a0981008901c100202090100000000000020180808002800400400210609960080002801102308520494200400000002200000c000000701040400040800000040244000010021014020081040a8120040100401a00003208200c0000022000008400008283080800000a411000004508280210008040c20010940002013300000c080803020008801ec0800800401048000100042802000944080406900020500050002004201000220200800200002800182000020800000500004c0180100000440060c02000802004800625314001200008300008210000060260108026340100880040000030480020001000026000401008081022041088180008300402220248112401040084000201201010002840007001208c021009018010000491200881041400038070008000001c90080800200000200400000080823040002000300020000161820800100218089100200408000051004080000100400000800000080000088012108a09420020e41240000401000101500000006000104000000100000c440a0b004844000040630088000010a043000000002230000010000104a04000a4048004081000d800008182045002c4102100004400020059000080a40284000a000e40000000000000021012024001020005000802001030800c004c003000008000401208000221460020800008020000808001500000000b002228000002100008200000038008000002003a4004441020001081842000804000800011420080092a10320000000192000000000000440000100421088024080204101100008055c1701000140010006811082000048442004100440020a2004a00000c96300a0802028031010000860404151120040000220400000040102080500080016000000401048280100080040000010808000c01040902400b20440100000800806084200004113c618149820801c0482000002000019804000881010000044000020011010800001001095002200010040a80400020100850480020080050002001401080080008010950100000000409100044000003900482000100000000304000c000004001002005008102080000c04210001530004020048091092000a080210008c031020483040000820400600900c800210050560000000000040102022000011000000a0200200441c0000200184500020013098020a005000020220208049001404021010000080000000020090020040000000044102000504084c22041400040000002001400030c12100122000902080100080002000003009000880080c040050804000818000420040100400208228100001000802000003200100029a10808000004002048200028200c108000a14c02000091808049300490000020001811008000801000000894600000c010900001020080040024008014409800000b0008a0006842100a106000180200114c80040100000082200002201800021a000809204112000000004000240804000080029010000001400202040860042020880108aa06040200000000021120390bc0000088000402000570a20082000080025010001000600c1804000204100040001006a0310481082000400001014004000200400840225012180088114010800000120002200000800200010400002024400100840400640000000881200120000091018031050000022120108000448400001001000088a030008002320220008000840c000020801400002000904191000008810040a0440380c04800040021000000184000080100c30002890000102040002080415220000402804000090000200640225000100408200400126002000080000180200000000019101842000080000102410200040000200102009140003043013000a00000400020a440020219020004000052000482000000001800002c00000001002180288a84000032400090800400080280008080c0000008040400f036010040023c28404a0821041028000800000034200020200280210450c000ac006000002000c18000980440000080140020000000060800400400e04501000000920022000000012018200a0009070088000002900010040409009000388840400000090020a44140000088222001001009020201200000004400062000c080081021002000800620100200c0204900140010824002008400000204444080009000032010cc40020131060006005200005001480091200802020020000401000805002000c001008402401480000430020041000004200010004000600400000041081180000081024801a01000000200208f00000100820004008008910040080000202000100040003100020000040021088001044800284882540062001020400045020000808400001020000800180200110048041121002000004411091880400000030000804240100008006a0022d0003005801000140100088140920001000020a04208000204c011019101400012041140c40000048898008a0c230000089002502200080100e200508200204231800000004004000040088002802021500000000100021040a1000140000000400040000820142202094240000082400000000001000b380000082000000000000000a200043021080008030894000001e0058002230800a01040010900000000400100000204000000004000000108800c1080004002000010840102c0180000080060000000202600002000004080008008001040000000140000c040019c01020c024020002000140000000408000000c1012a40400400300c0008008804020200600001080480000000814400001100001041012100300a0200340004000004000860000800002800040001000402001000420104400300100810c1105000600c000000081200002c68400088080000110802282000800401001800200000a000000010e040024040510201000881100218020001000408000014002981008b0000012000000008080400000c018426401001e02000410100100080000a10020000040081384800000000040000404000002400242032601001402208000020190042050244088020100000c080004800090300840180020067004000301000004009000209000000020000120412204440022008000002540040020422048100018108051040800404c8040103008008060006003c000146000480140d08000608400080600181200008062000001810006390100301940088042002020002000080000644c0020680804001000000a0400040210100000020001200204000022400100010008038501a0104001100041000c121484a00008222020400120060001080010004100100650c0000006312000000408400081a0200120000084444000100b0009040200004288040c002041108408000120308040a820102000802400020110800000000040240000000000108d000500a00200c0200421000000480511880b014802002000008010440010000004000102093300020000002801422200120000082000900001020001000180000440000210088001404022041810805202408100000a2000413000086c02008000020400305a010060080288008104000000009c01210410300100000001210010018200000043008000400700180800441820da30400600020010000200004000400c0040000000c0010010080180400a0001200000000400000801001082000391408302000004800800000100180204c11100c00252002000001044000000420000040400000040410410008000000008000389108000037210010c8000c0900000041200100000a0820080000022904c34002000006c01041001100188400131080041020020501000c000220006054a0a0422000700404000000000182010540880023020a6000100008000014000043008302000020410060200000000006240162828000042001000004000300180080000000100000108002040020400010241000000020200c14040a0480201424804010860100020200000081400c0086281840080800010000801460001000100400450000918048282000040400000401201000002002080014009000020000001804408340004100010201040000102020006040020403002200000000222040000040002001140000000803240023401400000021008106000000002201308040502020100c0100130012008000400650020002401052052000010140400200d001400000000100080200118120081024022000282080000100002040480014100040a2aa880284000400020001044000002600804a0c0041000040800040023040080042080010001040000110000f0900000010020880010000c00e003c00120004400000020884008208800010408c80030800400100210140800008045002085002000400088100c42100401000408040081c00801420090210a002008000500120860220230810001045480241002010e202088a0440040080a200040440008180080000001011000e002009000200100000001a018800011200000040106000020804024030401000026002615100914000002002c0004e10a1000060002001010004040803081200000180100000044202108a44000704c100105002210c02c410a08000240800280000200212000004020010840042002b021082000980600810008004404060000000000010000240045041102050500c000201008c8044010000008420a000002208401002000080200080000018004400220188848c0224040020080440002000000401020a0000400414c0000800000400010400aa004100080800080321060000151000000108010420002000009281024000050008138010901000202402000000100842202000080040407010040012000c0400000200a3001b00088020200021801008089080018002c000008001c000009008001812004101100800640210408810008002045002001000000b00402020000120801100404410000000903001100100000488108000020402001008026410411000408c000200040480000200104000220000409402840020000000000008400000520000111008100400020201d00400000020038088000002088042004000208108000010000b300000d0854008208800000600c004000040a0010000000005000010008600000408a0000090208102420011602801080002110280284000820008000864202000104100200411000c00204112400900002180008080887280004904080000011482080000100000048028410020008020020000000204e008150055224021000081984100104b101080000048946010000081012802300404600400024ca004010410808240000000180a0000022901400080c1600000061004080051008000220408a08808040204280004000451044022000a02010100000a0000c02000002010000c04820061000508000880020000040c00020c086041803406c1000021024002099120010000810bc08004c04101188102000100090404000100413101408004000000a82450030040080001040010804044a0006028080080420200809225206200028c8060021400005400000a818210002011840200000000200100000000000020d0000442a1408804000400e14000c010800c018420040420800080a44280202081b20d1002001102c08000000100499040420004209000612200830080010125a22000060408180000040110104200000d11a388a2088a249004100800000022000001402040048080480008000800020001000022000020000000001c000308401140004d000000000b400005400043200000140000040800000010001108000100a002000a00489832200040245030088000812000071f0208a100810400500260ca00c102000100900b9004010002000201000401800680000604108880040001002040108006e0100040202000305004cc04102c0300002380420002010120800002024900608121c0000080000006000c0a2112001000801402401100ae0044b0000c80040082008220640100014106013070020090a0004880000e800000063100100008024020000004006094020000a68042148882000004005812401010008c010040000000009004000000009001800230091120482000a000040024000101801000008020000100091500611802848d0200000490000006000801044002200040a000820210680101000040108100640030428010080000401100006000440401110102024000010000800001002000100010220110084080280028800102001010ca0800c00084070ce008a016498200800400800401010000894200100050000198000000218280014c000020040404840400300000080000a00400020980400080000002200008000000440006503000a900400010021000401824000040500300008020080802080080100040c0401588004100880000812210000800041026000400408200400200801c0080450c4904000062110a0080046003404608426002000800100010400000000038001000045001001200100000000300c31004000092418000020001210020400209160018808022b20401008a0240040000402004000000000901200a41000080048101318401800c1004c02e04520200081400080088080104004210020480002c0136400308d8024000092000804000020080040011200b000200003009a10300024049040080024010000000800002000004001204000820800040420080804006000a02410000400010a00000100108002800000000001204080006011c00040080009005104000001000880810088220088204000b00010240100404908100a0000001001000100900001010c088200000204c40200022008000040c10001100800001a0082000060400200000000400040208c000800500880000046100000000300000018000800c010030006501100400080400000080014405004110008000002820080a2009c20004082045002450000220200420001010060004020100000800441420e00102400010089400010020010801000048520002000009122080620101000d0400d8104024091001c02840200004014004000002810000202000082200403600a10c00240200088048004220000008402041081000000010010001040808000201004804c02001000840050100228010208032609061080010000300800840002011014020002008885426900001118ca010000000800844810028000000000b0049048050000001010c0102501100001000081000102040401021090400400008021001082080000100200b2002040000417000a010000000a0100000004200820004040400002001a08240400010000140200000010800681003008000484908009890890006140228005000600000000c0040000110164846309000440000044110100044010002000008d000040400001840000104900080401000823040a0000801228810204080031104000010009892005002108000080e20000000080006042080000048000042020000cb13021204c485641002004100041000c080400024804000981242008000400005600004100084840004100448c0050001004810021102000020000020008004020010411100803000200104804002802040800802000000000c020000218000c00861000801094102122218105010404000001882401010008420220000000000405222100000c40041018081000209029002900414004100106480000e00510428020001090218006022000000401000a000018000040000500008008c0001100202800020112200046000120000a000020000041011001200100049000080110080264031010009006004200210000040c00910140000082000208220cc00300100802001004184000320218220401004812280804045d00401340400a22000100140264090040048200802000180101100400c040084000000900800008000004082208001009820440a00808320008800002018000c20002700000000400004970800022000408001a0182000d0000400012012000000000010144244000031000040000000c00010002040001140001004018220402020471248002000100082680848020813000400962404204000008000000800228020000105801080000000c0014400822021200088002200000843000830981100084000010000401205040004010440000400000020002302042402e006108000000001a080200c20080220040d000000300803400208008130008040810a4008002048000330100000214008008001602a40000080004110000000400000020b0001080010012a4802408402400a0208a0b00080605a00008000005000001001200006a00200100800c012020a0940002100010401800410000040002000000480282810840101000902400000b0140005001100418007c00100044090600201000000028802008000000000000080400420001010088010008810a00000001028081c4000000408000427000100804088200000008090040a100000000098000602010000001000480100049300000084120021010101000042c080020000008a0000005042002010008c002408033010000009200840000018230000000062004004480c280023020000804020000004044040490008a0c0044000000408260000210004500004000810600e0100000200008000010d4480002010210084048008000820010c004003a105002000100010004624004000000101494400000800012001000000380008a1040000007490800401a8008015200002401200c00100002200014004030000a0200010404014000000080200000000801202000120100050000b0c0a041003002b022c0200001050c4080002020000070210000000000800030002400020001801000802004000020000060002000800003288400208800100801081191884010020020000020000a0201000040102408000408120681000000046084000120240104000022010820880880491002001009501852410040400001804300000241000880000000310408408821c8008048c8830040120410104000214002440001006000001a0040b5008c0a080c000001a008600100002820040009900000000000800008041002007000004096420410000803240002800000044094081400002000480180a04000160000882040002000048c00c0000040008008010006060040440030002000048108028020002060005000c0200142000882200410400800902c20000080002220000250100400002042034004102800a0008000000d00089900420000650100040280090400064001811044808004000000020020100a000400a00042040000401800028680c094a10808000002203000080d004000109800c011000100481000000000101008000ec200022004201600000000014058202006110800228020000000805000000012000830ec00010842071020880c0020810c180042000030020000001010000080a00240120140002000240008220012001008020001309d065008000001008430820a000210800020020108104004024010820c164044298002840001002410900000000000044020014020308020c108300801142401004000684100108000411222800000002800482004090001041104092a0c000002103440026000144108000050410100040000025488008106601a0001044228110001208004020544b020080101000002e2044420010000084000600900c10c0000288008a4000650080080050021001064842004008080004400908000440160100004002060c000009008c01020800040800214222800800200121200020000a01000910600241080100000006101c0000000080020000184000004000044001400200100a0802000114a0900004020a102541000000180400040210089134000180801208008000100840001006011400400004021040050401a8a300100880020280000000000043400a04a202020400034440210020000080000002001100820001080000180104200000420420010080081100006c108200000210800000089422084900048020200400000404010000320800c00000600000024000308804404020810980021820382150407a200300580010440831008002000480009000000000080400000000002001c1a00022a0800848c00000408200090000602010080046006081000000020c00100110024100020800205412400801002012200904008000220000091804001000000c0600300000084a400009019404002012016020000001004004640030401020000a8600ba1200000480160080200020a008000010c00c07000100002080008001380001000000224000002000000840400084402980400304008018c4200020010100440000020880004412008090501000348c008200020800040584010004780a000200000408020002000011010020025000080224040020050000800c02019000d0300100120040040001400d480000001801a4080441900000049000002012100004080000908d04100024110003000004001088404410200000200949208115058100609210000001001000104090844b00000800082140800008600401100c00800088042092000100100850002802008010280080000101840c00a0020000000418a212008000013020110020000205920018000800000200104402201800000031000003010000144900021120482041088508400000000810804001300100880000328080100060020000288001004001240002000002020110020000042c50c00c2200040188c9004804424080c0012000408000828402a0100000008010610000c00000600028000620030000880024910400104200d210618404004026102000a0c20050000804100800000100001240a80058005020001108000000400a0000000000200019220000241a0001020000430000084104900040000c0000004008001ca04000a0281000041004180004041802080000800141100049222180010100004000110418084840004001500010000010011528000000008008000002018850020000380084084008000080028002020a200040000000000b34020002000444340640002008008c00000000000811000000040030e48001009004400441701000880040010200081034080002010a208010000200820000809500008102904008004408002080100010000010428808a6000010a0e902c10201a0044e000000087010010420018050083f50010904a10010140002080040310000088002282c000009000080040088088604240002040860046008080010108000c10a00082b36012040844c0240000c80000140000004001000000000122001210000a2100304200400800010810c00280140102110241000000a0105000000308400204000127800000812c002020088000020002040100040180804059001018011000100004030080420009018000004044006083040000626203040404401120498022010000030814000b0400005001143013000008f00c01201984204088004106008841000080000000901800898011530000880024800000000080a04c0020000020404010000004062002008404000029004000013000003014012408c0000094488060100000000004040060000010010b0200210800000300140a20600060198094006900088220c000000028044110180000100408a4024003000c802040010400181c18200100402004208901020600a00000d00440801c002004000001010c008020092001880900480101082a009082005410200000c0100000007000120c31020010000010005802410a22200a840000c00ac050020810008208c0410200062098004888000080004800e081000080000c000200000000000080804004602000110d001114410204020242021400800088201a0414304830010004801005000140082040300008010020010000084200400109140140046114004000224120100810804a024000004800800b14008000202130810020002020002300100a010000000401420000820084160305108020000820884000000008000a0090018100006000004010620100000008004810818d04088108001080800100400001000003880086044003018008800001001800800202800020000022003000000804000608510480218400000200304001010008001c00a000400900005000942400008018880490001002804a8482000000000000000002500000000028901080000600000120014005b2200003401000040800004122080200208000401300a000801001080006400000010038028000063000001202242000010200181500004008040025805040000463a008c0800000114110004816002000004000b00000810300280014001402002c00810808804400100140040288200c8000004000c1012041042000026408000000800c020041007005084000300204800008040800824400280400410000024001058b00040004040802608004504000100200042a00000000e0001408800280a320a40000000080000482188410210050208000001020241004000020c0002001100342030018240a0280009100000320802000100010000008000000080a005a5008204010084d000000011c228000000010810040a000286000308322810804841404008804c02081200160c0408000000c00040c104000140820402400004b0401142201802001221008100200200b4184d0810aa00820002c000420a0000c004000a20110000000028400814800001a0480001000004593004404403000201002008200058004404001248914800d0020018040000000000401080400300d00802c0000028100000200b050600300e002005980861433200a00800810a208e1009c40020000010005800001000040e0038410e80840040010004200428170418240000024000033000a00e10000804040000040010408026409804000040000a2040064000002800112409000008024400000600404010021411000900001083b000080000000480800400000931424c00000000006026c0120000000c00100800000100012108200c2025902001002104010414000020420090244006400014008800548083000182009a0000002448e2000800128080041028218020100220801000ca0640042120410ca040940000000608160c0204026712200380e840a2100085022400008200000004c019800a481010004239000104045b141102004b813401200010222001a0040006c12200228842809040088082300200000090020000100002000000100001c0032400010800420661408000488658a40808008040400008801080040400880a006201000c008024e41008c000c000002012004868002000200020100101000c024200002104000004004009000200001001040102000010080200c6282100100000024808800004000911000000208c13068900000002000000000008c00208000040000008000088002020800040036520000000406040001001440020020084020002041800084100510140000a0804002011a04010600200000040000800000018054610008000c01000840100008600100002040001805000002000200000000081808400400001060841010080000810211800800094042800049002010005011000802000050100044020552005020401103a0180421100020990081128002300808001000010408400082010c804300020010440160400001009e8808000000000100008000080008020a50000180023042310000004a1002a011e20a404008000100000840200400651800040200001000041100000802000000000020110100000224000080090004400301000c0181208090000004601021086000040000010004050000010042000010001140022000000100200002300000500800c0e80004000001103000810000303200110000240051030008000001002002c0041822008400004000000000082121100010d0200000100000000c00480800000040000200048200000001c0280200104490c4800200809208142800010012080104100000000200010280100100050180004010024002000885000c02000900000040042930144024303000048842c800050020e02000040110000300204a08008102402300807000412029320000aa040010088104401104400184402724118048000084001406002202200081201c40062004040180004008008281004101400180280000001444001000010010828800200000c0020140230011c200080000243040a002001000c05400400100012e00001001000100204480804400400a004000800884260210140040004000029020200010009e012040022004800500a04181200410120810604000000801c80b00000000018140000000018040061400910101000100800000000860000000004103a00108040071c0200010894070000000008000080241838440000000020490000000a1a0400404001081804400204108a240006210100400840600900000000000502008800000020480100000000300000204448022001004802011000000480400800002080407002201212800200001100000200018018c48020014404008a0c0004008008000c00010000000a00010010340002010014a0a02058000080080b300010000081000102804084048420080d810002a4480006004204010001000000002404000020000804a0000080080000c00800240000280080001824402800800000100800010248000040002048004011100428600140c200a1240100081011304042001800a00801000104000020120000200020002808204b0060210008214418400c0000080208008308c90000806002602002a04000080c10080824800042049012008000c014022091002001442000200000604068000000000840088008881001011420884101100084008000030224500040022100284402a20c01040000200200801000040a000019044451602620a0008008000002020800c00408108081a00310000a000260901040020254000101000800803080000080010410000000020080115002109130001000080420001000208010420400488020081400080202400208100040800006200000000200005808c20000a04100044004301100844b44800304a010040000208022008204000080040862001004018004604080001000220220110058008048002461c4000120000108014000211000002400480940880000010288010048620028824080024088100000c000d81000800000461000004804011102001001020004020a822021510040108408020c4200a06012400404c004004010211810480102128204000008011400000000181000000410c10008030000822045808430804001100908440b020200000084120080008400180509508984001311150c44008040c03080a80110c1012e001000080200880088120208810020a01001400a22150420801c00200081024080200401608420400604000942000000010080080000004000800002b200201008840400009000020400001104004462002400c002039020080004a8600001001080010b264220824002002400008281102000080002040100000001005800000000000340408000000068992200000002030410800800000c8040048110400200704404801241228d0040000001004a280020040100400009400000080202300c388200002208060060000051205008002d010008000800000208010001400080004080024012049001003800004100204a418000100448000092020000404110808000000000009404018220210030800010c0300090000010200420002010104003000000801f00000100000100088001400004010040000200008220c004422010023420282110080208004008004461020003080080486010000128090000004308048000000b014008218010100800144000000000004020000020000000209042400040080120800008080080010000640001400005104080500988004c000400806041021002000802004a0024088080020005001220882000009102800000000540914440800000220022d00010220800200000842802014000129000c0200200148204000001860104007000084da14044004000304402820241004000100048010010902002120200e4040a2248865c802a00000000aa001001009210404a110480008c48040000041004008301440044431030881009003006010240000406000004058000818408800000100140000004304020000008402510000010004002004001400420000000001000010000008080480242400040020000100004100810200000000502200821040200040008205000001108000026802220094180d02008000004000001810040094004020284006410220000020012200210400c004024800800800410204084000001020800088002000082000020422000101180a8000010000004400000ac40102007b0120040004020000800408c0520891008a0a015012401000400202004000000210092120048002080108480000800010080010500010000500022801804400000203404080488200000020040342008200100250149a818400004000191540000150020c98805000010000008600000000e000170280422400a202200000c000060803001040000100118021010a30003404000000000080000600044104107200302008000001003200004002300081808051000000000008400400640001000202a508840060040000188018014000001000000002002100000ca8a1300a008001820001000000c18008800000800600a04000442803051000004804240944084e00050428048002113014008000002800c0280000062448010800000100000250004000000000050000000200401408081060450802000000010000410820800000020080182800040200008001040382242040400001400c000820000010000000000118a00000000040005202111001019620400000000048900004010408010000002501080010004100010a00041038041002000000200000c002400010060140400420800010084000000000800022000004600000000020000a0901800041a00040020002c0400001000000890c0011421800000a02101000c4004000090004f00110108004000400484000004026100009000812700000080018000180141001000012010a04000240c01004800000110240100004000020a02c0100200802908000004100000000000000000000000040100260302000800944006003200000400280000162000000000000008c0144000190081002020028210800a06001a000000080000300000040081406018081214030000000700040e001012420000880c0000020c02002001a0040020009020012005108004408001800414811088020000300008831100106400000201000290014000018c00008102000003480000008100600b00000020202100408026002000000604020004010010020000004082000800000088000082000000000e0024c0300000002002006410004800282200400000020000280008049100800000000806060000000000080410004123000c410032c5000410000400940800180880000000005000a00002020800001001900000012040022400880100808681009c00100001300200200811000c00c00000024282040101350030000000264010000004c0220840004008082010000000007440da2000000500400002021022000845000204000000000000330400220244802000000801002400000100200a0040001000c010224000008420200000181c0000810001080222000000961000110080011020020080654102080420508e0042000408004a040018010004007000800000000a08130c0844844002008000201500400020c0e00400020808a0008000008017821004001008041004200010c8a00080024050408000000190080007004000008c20e222200000000480280000044000100008008000200010000200480100000800020100080040000020004040900002110000022020000000060860100000000000010000000c00041200080414008000800000000060000010b80000020800000011200008001400000000008000040210650608000110001d040000030c000044000840008000a44200300820420ac0100100400026020000200c0240000024000451040008020200202148800810000020080000124100000000020068088000000080010200009402040000101100d2018402080100110010440104000a00844200100004828002012002000044004000082000a04118000800041000910010001402001801200000144004080040840d04882005104003088d0002024028008010400002200810804000000828000060004100001042004306410d01218000000060100200018800011008048040010440008008209c290190110050060002001000008100500000a00028064000200000200000000840410108100000000100002104000000008004c40000200000102000a000880000002204010200100008010000146402202e10420049000082008002000810402000000e000a01c43005100880024101008800000804041000140000c000000800047300200060080084008000488000c9000401300028100408400000400001101b00000000208000000000080000400240808000802000002008480280000000020040200a8040c40980884108046208a100000880000003080001002400000118808220000100800000202148001009802a00020050000101000000020802100800002001200300010400000000081004000200c80002010000c14880000020010000b00000802008044492328000c160e80201110420000001840ca800080800200000000406008000402201000040188200a048000202611008800044444240090089000040802000800000000250804001100491104000802002048800201c000c80600020000890100200020008008020800000200822900a0000a11c4200808000000030000000400000201010080060042a940a0102400020810080020010022048c00400000010c2000402010201898241020000002500122010002440020081002000002210000018800010000020204028019004428900001004000024300830002804803090008c0c1128000200000500210020002021f202184040808000110000401060400800504000100520090848531800100010a2401a0004450200000b008000000010402003000284021c00260040000080006000208810000422000880040000404504844440000080041002080214090000010600012820002010004b0000000000040091000000000801100004280000a00000000020000000008104080000200000840480100182104011440010006004003880000104284100c10090050008504100002820201220102080440000000800020004000000006006000580000000300080084001001100804000c10008000c000021040204181000220000028820004000084022000008011400019004109040200270000c0000000001001048440100a0100180200040054080040080008118024c000400a000000300020000000002a01000100200120114804c029022010008011002000000000000040005140040400088004104000400000800000040000a00301501484001004000008020000000005080a000000000040107100000000080050008010000000000000408b80440800000008008020011000080201100080002240820021000200080002000840100001004440000040080008060400000850010000101700402260010102000068088008c10020003100010081020000000030e0000000000510000022058088c02200a04a08000010000200c2000018000009c008a004100000210218000801000001220201c0500108005003580c008010000400a6900000124050012001002000209000080430c10900002200202009200628001c0040000098014000000000c36a002000c0028000200880000803040414240400601201100000001000004840001000410000aa00601018000082001080200020a980100500410430000000000a0401000081002002000210008080005000100000288110000540440010a009448040005a902000002800008010010008e020000000000680100000a00001802408a040000a0400106000000002c2443204010200068014002205806051004a9800006000000006018200100040800010110000080000040011000c06102008000100000000100010204200080080004402c000006800408101000080400124000000802402004004002014040020880442022082840024038208028044001000200001300024004401010401008100204c0224001001002000800c00104003902000340001000000060d100000800081010401001001103400620001000cc004010808825100400184804240000060032000002180040002800200204408002000048008000207000001001000241244080008000400c80000003001000000200300200000800080410044000010422000000800400008002440000980000a4000394840000e0802304804e00a10000000580044100b00008400001040cc8000112000100208400a010830002221101140800002800004903020003000080400000a00010800024800200008000030200000000000012060500000000008c180028000519000440002008106900104000040000004000008002400a0201184014112640808a018020801012002000141000008400010304101000802410400000811800250000100028001800402000800002000004000200c08e00000030000120a040040004841000056105a4100004015011000060020802208000101010000100841124001004002100000204c000001a4220002400000200020c00000481110000200009040c8804001020700400860000080040000008300018000201040000080000100c000404000003000043080004812008000010108800406000040d1100010002098204050200058000024001000080501044c020880008320240001a1000202000028020051003001204092c00001c000110208000850d00c00108012000004420c018c080140000a00820000400004b0040008200112004000004101200040a10200200002040002220050010000802042082220000401480c22000082020006002008102420400002844500000008120000020000000108000000580400000002090000082203200221098001802801182005600110100000020100240000000910000800400c8180010200801400800049014000104048424452220011084012810300000c8200042000815001102140400540184005040028026c12c000400804043c018040020001010008220480201240c3008002001000c05000083104048104a108080000000020050000002000a0411060000020082480240c0040088dc20000220380040020010000005200101310008a26300021008440024000090000040200010008002600100a80808000002110000820010106080006400000688842621040101019000706010408002001000280080220318444001448000c94201006400040010482000000120408800840418000000820140000c000040b1002801024900010000000044001900040222240000000008c200004080800032181808001003000800410200100000c80004800200000000800088104048104188008c0002011210580200000018c8006006400008000082600502100004006110000804804003201000000000910030100000003080a0080003012b0014800014000880000001122030000004016001904000304402000000000010000000060112058031047103681a0054a000000000c09014402408000004000008820200820221000190c000100060134000320018800880400000000400240000080400008101082108024400400820000022a00a2040820c81006101880201000448000124208803080040400a200100900800100882850180200002000122411218040c60200200308020181001902110808110100240000800020091200250000891808001004000000001020411848500404000002240008820080000002101000000080401000010c200008020090440021008000180c00020100000c61010308000200000000831800c902200a420080040010001400000110208002501810080200440008000000801010001000080004004040000000880005000000084004000801010040031006440002260000041802800200000804600100000c0001000000000400c20000902004004000040001000040240180200300120120000824129600040408000201900001022000340008200110000110000000220000204400000100c100020000206000a000080080004008130880a40c010220412006000001800088000101310000080080001400000a088823080008222000208a02000100001800000200000000908144000100000404212060488120000400410004022c2002000000000410002000000000103300204202802000000221000002000000008441104000000000010008c0800000088004000900810000800000802208020804000000c024010000ca0410000102090044024000000001000480202000000002022080040000000002000020800000002080500380100420124400000000000002550204902040800008000020300014002460000900240100404000082010000022000000004106e0120000000500000000200002120840200004a2008440802800001200008421a31804010480100408040000000000200440480101400008020000809022010200080200010210003040005041190001008000020240820022002000014000630102010040000000000282050c00200024080002904180809800c0000000002403060013300000000020008030400011000000002102180000000032200840400100001204044484401008004080080008200014400154100002000001010c80280002001820252200200010080020093000a40004000208000084060241000009104100100000000421220000220004100112080074010000000806020140c08c0202800880c0480000082100000006000200004426002002000810111000020080010002101000844421200800220000100010421024010008848000000000000400000020401044402004608004303000100c200002000100800000202008800008820000040088006010000000000008100800044010000004008000800000400000000002008020000000082002100004000000400010020810004020504000009001000401004c802000110884010000000008020800000006004000000848009041422100203820400420002004804001401140000050101c08002c6a002310808831330401c40c8204c0202c860004482001000a449210081200440e4004101008004400180401100a00001105044010220000a04802002000000000801298010806002801200408298e09045c100400000200000500200004000080022000001111003010284e00284c00000099000ca800800000c6020050000040010890041125202802200102050a004600520080200820240108115d2004088400000400000001000c09d020001000000200100288000041401000000000011400a040000000030840000941022080000100004018021923800018024800200b00000000040004042004288800000000020300890000424320000040020038002208000002a0100082084008c48004004400200400069240100420800400803000008408000410820800420002021020004002019001000802021000000080004020048000000880000005c00200004408002020010008200400041000004003008100000182600930000020172002808004a02300100000000024010210041221000000801001000100204200000100050c000040802000022180a000021005802008400200004401280001020010002c40824100401600040410008804480a400400000001000180008104a002022182000010008010030800071c0000cc0022800000080000400000060040320054214000120c02101444022012200000400000400108444061008020a00002c012a000440040900020100040000300388010000314000440220002880010000201d01000cc1020a0808c8a80409004402402080002108000c0830108040000204013c02049004200800820101400208800010820001080050827088000200c0604850084088b024010300010e00000800908040000000002041020c001020c18040000000084000003600100000220000000088004a2001820080254300d992002200404010400420249090600200200080c0000205206408000800030204000c001000200380000000015010000800000001040004010000004000042000098804040009010000000081000088000201d200808100201a40000000122225010000b00000000400c000800000802400001000080082002800120100004280a020004800480020020800100084104000008c2000b0091005900000080140010009000802041800134000020a084800004442884000040806040100b81c200402000000205400010080000011010488400881800010880100400308008250180a201800012006000080002000080004200000008030202001000025449a000200040420000001004200a004000004201410c1840109094808600003021800240401306000048082001801148822082000100410403040000000a00408006200800a5064804482008000152d00002032102004e0040400102008000c200010880500380610850011500a000380902001600100400020300050080ac00201001020400500600200ca0840020000058002410098400c0050100030000005003101840000000240089011020100106008265200030000a000102082052000002000a404a8260020200001822002000d000010002020208c0010108288008200800000140045842090200400211001000001022c00015401024100000100100c800000500400302108030010044402048818000926600a019001108000020480000020860000000054000192c448000010048c012895008808a080822180010004040401000c04000005420018000008013000100400200a30c0821802000000100008a00000002400000000200a0002000000c0020400000000c040092088c050005020008000900802101c06000200120010100001804082001401100224480c0428050020400004500000100800a002801a800881601200a020044600240800800200204440064022118809000c1000000000008004000014000001a0000083260032003002800002008000000a4040120109000084000800124084200082004548148000010020400040001490480008000000040020010014008000030402002488000282182008638c1000400280744308012482802020110000448404200081000001000080088008010000088802004200085480a40010000080014000080800000250410000008000304000082040c2442102120505381010090022071012000a044003018004020000400010204000200000000180008002000002002100080200000a501150c8a28100002500002001e218000011000801020608200000010881028020000000405202220000400202121080008202000000009400020000808002508000800040004868082208400088200410f0000004000a4480040002046c1002006280900482001800150800000010118000080a00000021002400800208058400520020000000044000000000400100052c00040102002080000902001000800220100000000022000208220010202000004001044800004000004100004082400e215000000000000900204100400100000080481000080000c00800080860000060801000302200002000000040602001000100001504004002000005000002200208205800020400000110040062808800051801002000040089000010010000022102204008100400609c00500000118101009422000019200200000205a0000000000088006040d0008940041200010294148001000000000840000000192008220200009008000000300040020400024110000c00000004009001000100880000200000480044010800001200080481000220008a00820100088040002010000004000401400082203300801c201480000011000400080000280600228080b0082000000800810000841349000008002040800410800404010080508c0010211180002021109000880684480081000400200000208000008083004900240000a181104c00020000441cc022410008002000020220080820128099080000000040000500000010304000405000120414104048000801008a00000000480a010001200402000000004a00000022022a040004000000c0c8100400001890000401041000000010144030000100002090041101410226c00040182008092250000035808848910402080000108181410030183400000016240006601000002100040202021008b000200118419000036008000100001118008000004001140048908003a98004084602042440000280102418400040000080000002010901005228022232a0040600000800824080820000900850000002000c0100009200080260800000088440100000001c8081108202400001001080a8888220000014481c48802101000aa008010202010a00a001005202000004000200000224400000018008810000082844100040000909c00009460003102000200000490440000c302888800409040088000412600000020010004030000102a00000801c0040000408000809005100208040010000120041040200048802004000008105040a100043220002000010080088c0000100114088000000c000602008004100080004022000000008c042010001000020000000c104203000080200c041100400488000020128101000005004048c104020000000841602c8001011800020022204c0401010100000000002008040000200541004000000204113010001000000806c0620c00028280002018890008804481000981a00801086000000a434120050201004100010000a04003609080080120250000444000000000000002601800004608200200038c000220d0000002804002214048040800030150000060004008200c1a40000091001206010401003001c6208114400003001080820004502004034082cc224d000018002001810400424580008000000000320010004003044100204b01408200c800401000a00000200408400190480800000009002832481001020800000001100042004002010201a2005000000001280001000801001301a000048080400181000802040000002800420008001500a0c02002200000902000c040080440108001000010c0030002500144c100100400018806510000421080088002780020408248100040620000000644001624a00080080108100080001290043205104c01240080010470050030018084001005400e006002c000010000104200404480801603800004000810108084404002081002008000d0008040a8a0080000001020220000004004010002004002004010008002000800061801004a404887200c00100200a000020104821000000021100088004040402201010102040301a0080018a0001001000200320000018000708000040828000488080000268100880080004102002008228c084006000000a40000002010100a34800008010400800041b0040000000124008900400008403000e403100000103020080180080206088041001020000044002400080080080440a1300000404410c00800020240688010014244010200c002240010626920420128801f2000004000010010800110802000080020000000041a2000100240080040000500000800020080000400a1008940450000000020081400830a01280006000008034018001c000020010040000008904000c0050082000000011020021000008020400006003120090050043004183024124308000100882062040080c1021202000008c483401080400200004020010240201200800004404600000200008001080080000648212440820220000010002000002021000401044800088200000112020810000820180c1a0000800124048c80040800a00114c0020200800000002010000001400080000100c104004201800000202020000012008003008800400800440220e000020000040000000080000100088002008940d0000000008080810006000180000040200090000088020000028220004100201b520020000940804083005000e000000440004440080610120000264000008808000080404000000201419020412801008a08800200001540100c00015180140004044010810080000007000200000600002000080800402000004200484005c08842000001000000000000000001000c81100880810210249448022c02005100040024300001008800040100020004420020814208800004490a008020701000041024020020840008101000588005801840000000100048100018020c300040010000004012010000140c010080190804401100000000004040100800004081002283200440130000404220840010000000810000480400c1080180000010c10020020c0284200000401200c08400010a42008301230000000000920058002060c012828000802a8314800011010010060000008000182000608640010410180022100000202610a004c00629820000850000801000000100000400120810004003000018048400044100008000200c00001000c0000100c8264000005400000000400000581001040001010206040408c18140800000080002040040810008000021004888020400010400a40120000148000200042000600c460000002001a052002000008008002412100480400000004108000002a0041040120140190148030081010008084000200080000800000800000120000881100082080110880802690224000008040041800000002280420b40010420000002002400006000440808000000100000084800100000004042083000000284240021801000000011008200000050101400080000100100220528025400040810000022200e0140001000000004008444000188900000980000310108014c00042881040400008188000a001000011888702c00081082000100204000404020080102800400800010800023800020102004a10e00010481108020002800000001212002020804010100000c9020496001888088000100802424006011105842020010210808000800010900240000000908020020140388000182000000100820480060494048000200001209a24000164600146280041822010410800004001886200000a00000001080021006000100043040182008520080042208020001020020004002104c104008030005040c08820c800002cc12208800200110040300010200000000402044001000000000420800012000000140000000020451000800c000032009809004410400200c200c10e20408050404000080000024000001812c011458011004400004800480060090100900140905110020518000c022000801603100204104000a00000000090002800a000420000003000112000000800800441008014b1248800003006080500a0512002980001004300100850284090040001804092880000020000044004000010610808020052008002000a80800220400000021034100000220004004000c028002005800c0082148090040000100004008010411000480400446100400000000012c000000010008312002200002400900c0041004500008500b00840804120065100000480000000000241441020406120280410010000088040004882000004d48007980080080030004038092010000000404844040300080068018100810085102040100088600045100001048080024010204020001c5082610002800004004000508000c00200110c40c000000040111610488000412040000620000848002305100888000c4001058004008c300000000002200a0004004044230c108270000020801404002000068088892440100080290008300000000480402008304480008100010020040632000004005000b4120000000005000000200412103c6004e8000108850000270002002008024010a090281048000a0080080000240800050014200120000800011ab0b84000000000010010860400040491012400821500020080208088000210000082080002001200204004210200308000000431008002a2000010040c000040100011000428030000001000202008400400400050009082000002000101000000820080040040002109410100802411e4400000800808000921080020000004201e008108400222400030002400008006440010000001010020040220900a000000020000a010380000240000200300008000040410001000000001012000181004800110002400128401014880010000300580043108212800000800001100005000400900402001111220080220080000508a0401804000441040042a000000104c2200802500008130c8006002400001840010241000020000004000004000010020040210020486001022000060002040080804000c110004002c3183102000020014404018000882080000282000800020490200040402001800000000c0235008102400000ca020000104094020011000043026180004080308000200800041004015008c4804000080048014008140001012811208288600004448020800000006104088010010160102860212024019004800040024440801104040000800510201120016001100300102000604400542c048868030800501480002080210a40000000003006400010200800c028260918100022008100008004048221640020000042000114000546223a000000c40400800204022404102080600c010280028800020010784844050200100404010100002888000000400808001008040081040020480880a0324428100380010040020001908000110008202ec31a024004800820411800000148000000090c2001000400000100001020000002410200090040000000000000ce00000105080c0100880008000204001208a000604480610a0000002002004008000008600100401020544500088200c000128010640002008101001100b0080000026080080000b00c11100020040200000012c00060020000014124008000020c4001002011a80800c01240188086230010ac20a800000040900020600201410008863002000010006d28413421048ca440000008c1002900221420020101481804900000080d04e0c000000001440020000010101224210000100008002010112d3003040a02100000400100440000e64002089100c800420a88844002400001000000301200011028080223001084200a0620023880000a00604404404240c00000c000404581100080040110018811272012801000000010020200800000010284052204a4001480480200000018008060001102080004000040a000000402218000090022005800080000108006000020501200880000810000158002000241000000000440004801003042122000444400020020000c850020008404046100000100010040000290061800040000810800210280908801080408000008801000023000002082000080120401000010042084290000000004641003000804648300801020820010888000820400211a0080224010204000004000780a0048010010406201002084000100020401100030104801000000000200320133001a40280084000404400014231400000008000980412208000010114045100010200020800011826c08040002040118000231012081040008680080088000020004001024004002020801010080025081200208116000004002003000080800a40980800002001000000205233026209000001548810102248220000400020000000000002204100c88000000034082000000014000c504120200020001c002010009240c00000800100c60400008820110540080210000c00010001000020001220104080004111000800540023200100401004a00902080a0600310001000200102000014421100001240004000201008220061100224012000050000802000c0280930080000028100003004003041080000080060840041060020000200004880a12050080424020000040201200008448060000808a2441048010001000007404000020481020021040400140020008c02004180800002000110082a500800000034028000040100009200808220cc00000040005200804044080360288040221c5000101400304098228491242102289798600802f0083084020300001411800440400080404008200000800004000110008012211220a4242004222018831404102000412888000000020090a0080601441002040402000004040008030408900004000401102202100810200051001002000c041002200409024400004c080c02030e4b0000002c842812a0423020f013000000401220100040000000000000020c5980041000200010004002000c00048800003200a08010400060102104008020002080c000800003400820000040101100000040028100000008800008840010201101000c0000c30601000600010120100440244000000041000089000208202c01310830020002000004404b04e009004000600000441842000120004210200044040080042023442089800020454029841041008400112000a0042000004108004032001c880200000110004540400000000810440018088402010022028b1a0020100002004002480040005a0801820041082080682400002c2000000004020e024118410800e00010010004018440420200489000920102840c060040081c010200001018000803001a00080922000232014020401310400006104040100400c020100a018010008200011800040a92000900c00022002001085000c01200880640000100004204406020314004400800070090c800000901020010008400200804040016018006000101208a094800888412002082000100010808e000000000402040800012002000f00000000990c00002210088001020088000400c03120c8800040010440400a040000a010000422004003008804100400204a02000198a808084080020082c109110340110084489002000140420400205000400842000000001004102010010a84812004010198217008018109040001102002001040000141a00409043020000001064810000802e861020100000002240a0200084744010000040208000c010020c10081008a400800481044081342041182c1002043010208000000100c3001c00002c61002004040104090018c04099000023000210201000c004428500004610000020000120192404000042080c230100080980c0000208011240002000000000000809a00002000000a24000404014a44841004000000100000000860440480040001140000000904208820c4010284010000800000000002200000202000400054010009000c02482300020a2066000200410204201601200408200004b006008401800008010051102081200080202000a00081010080110088000008380009000902004088000000c00050082420060020408000d0040040000008000c003a88082000000040004411010100100200204012c0822080004e1080024000402100000011421480c800a084028008000002201400402081064241040442000080204400201800400802400110e00904603021000002840200008000000008010208000200004020000082000100000000002082d0400404800028000108020084000049c10005000108c040024010001c08010000000200001010004ca040401202200000000140090000040002000000000000022008000001004043004240006100004002280800208202440140008000064924480000801310451100800202002040080020120640010800000a1000000050001002008000002000800000900015a80014001000004208c26022c00810122a20120208040060020000004102a19100c000024420800d02400c00000082418050000001001100002000084010451000000080080102001c00040012020c840081000200800080204400330009000401000004004210004a000444f00000888040101080104010100000000108002020000000190020100c890010002200a990800600100000044010421000800802027a100085040082120110a0001b1aa4a124000624002024d40440080005101028032000002180200008386080540001008000004110088040000001800000040004282100048420860604000000002344100880000224080000000000005084100011140c4004800000000000080200201000800640a000088044d0000080240010b00000c05000041002080010201002000020482216400080008200018830080044002600018004900881a0008280000002044004009100240300680000910010000225002008098000040000054020000380010000100020040411201c0028800040000000408904912221010c200100001100404006000102c00004012009003801011180104404040000000000224000201055400c002000000c20000823000c1004010400100104400280000030000011112800100025050a888060020140801040001048400c422002000000800a002c4c0190004a168080014802430100000941424020020e00000021000802084000080100208004001010041040020200100040820040800540412204190010320020c0000000484000810180084142000008410408200921184140321002148800004820448048004490000441004120040102024998c01008c00842a010000900001040180042400020300019888022161a49b0800800500124100000001000082010281020000280080182080200008200042200400240100180000020800428000000212014813841001008000080280000008002000181000100220300080808010020010000a200040002040044000010841000c010000041000960000204400004005048180840404200004580802c10420960162000001000178100000000000014208004c400800a0010028204080a0080300040300084000000020c004801020020804844000082001000d040810148840604080042000000840008a080095034800011000421091040000000000000040008094c10000080a20110840100202081102220080000000c30000060002208300c120100000228180001040045400040424400000400001800160002202430030c000080811401040001802088104000000400840000000080000084008000000000400100010420002601010c810a1a40010000a000101103001202800001c10202082380908100030002010c83000000000621200010103100440000200110208006000001040000090046002008000420120880908880804200200c22800200040010800000022004c002014008888407012200d70a012000010104010200300002000000010010020c21000040160004202000040440413000000004006200820c00800040811000200241810049000c40200108804880000340808801060401010600440102068004580220001098008040c590104810020610821000012082610100200020240040081060000202000c003010008244441420081980110040042020016020025a080134121004000288f0840000108088048002186000c00000201113080000200000004005011002008184456200001081022110880448004206200410040c00040004244484000d0012804001d01100010a002011c00500220000188041020020011680000506000000022800000800060006022020004200480000400000038908015000400020400145062002000280b000000400389000800920012000000084612008820000020000000400000000100000004001800862142000000000070100080082482000090004c000818024cc8800402005210000000600000c5008018400104a80220101000000044104080010140012000002000022020002008040012102009004000010a00040000204010089140012020050c200016802811400c004040060802101000a0020840002088000007410f030220d780409003009802410000086520480101090000020831140018102000000400020081000090104a1002000000808200000004000004802000042042002008020000000400080000200011090000800002009080090000001910400804500840004000201088121a00490804080004002220020000150200100000952000320000000083005000845080200100021422040000482204000010081400001000102410080210100080080895001080004011061010100404a2c00020800006a81008d0804322280101042006040020109cc020002004844000000a008000001001b21480100400100004002404ca0220a00000002280004000040411190801204302020821401e20008000000100000120008064021004006000400000108060600040001800030015000811400080040892200001308888230022012100248002e4100080201004b10400e04804000901080900040200020008610120041115020210008d00044c00002023001040000288a01011001009000014000000020011001402044008000000088000488200011080000004010130008402401000000000080200423040010001020000206000011800980e11002000000021000200200000444000000480000120018081800000012140103000120a80100420000040000000028000504c0a80080010002442000080840000400200000081229001110000044010010820022c1020108030200001192400010008409288800800003082000006000000c043014810410028444c8108900420000420080000080b0140a380010800a400801c002012024800080200200110420010002102088000b00200100000a00021020000080802404402802c20000901c4020824040000c00044001100a80028001820980017110008880404200c5102048000048400081020020100400200014144051004240210004204d0a1000004400000a400001120040011002106004200040409c0a048808c80008000010401020000280009a0100102c008200c0a82002c01010054000024880000040000220090680040000008114086000000a000022008210820801400000082184402800104000d0002001180cc90000000c040000c1020090090100008000004828300503000084200001010022000004044218000240081000880040110990110204026800804020002000100c0230000810440804001000000100801000000000402404004080a0244300000000000001005204080112410200810020c8080000212280008540080008040004400020604802200040008000020000000100480804208000010c4c0028400020420804401080080180020000000010802000000008006000004800802824221080080002000410048044002100a0000040022000180080000050100c4002001038010010003200009100008400104004600000014449000009010002b0000804800000384400901000600044030142452004012040804c00000600100892001220030448050003009012804c1048190408200024001000002441400088440000510210024040121000004c0044861040800201010408047086001041100010e60000200000066020000089008400000040000020040000010230828200800000080080a000048000101100888044100881840004000000004600002400900041120280008800204000808a003049100800002100101200a034c2400040000020001e080188016410030408000001100000408440648343001020058802808084008080181060402000010004008121010010024100004088000c2064000086006020410020410100102c2010200800c00880044000200002000800000032402044840002009040042400180100000040010000440c00002010100105501080860040026000088088040c2028081020002120090800402000401242180088032000028c4000008b8008024500000004004a052082808000000c0000000100060018009442004000000098c22100418000100009007004004501000622c00880000080004000020400005000110301010100a40100a820a0422a0050000801020008100020000200030802000000200000090000800122002001040000409002084010000800400100100144020288000444881000020004000600124100002054000084241860600200d10002200120080040005a0881120008010000060c8302000500200204c111009102840c60022000022a040000000000004000900840100801000204f00000320040980000000018082600081001010a8000009000000400840240080204600321000002060026c00200006001100280100140120400000400024411004a024410903108326500628002e058008410a80808000020100000020006028004000405001c8240028043201020822006200001100000009080520209028880200c3000028d220090a8401101100003001200a00440420820040080010801112008800008040000010008500918000000c0102000c00608002051040040012041004000841841104000000220000000040000000000042000008008200040010020800200121005004004601248000441107200004c0a400041005800000200240011048a4006000008023400005c000001400200820000200040000558000008020004c023802201803002202000920c010020400002c8008880000050004212480100002010418010440001040010208000002a200c004044000030004042041100900010640310000000200001000002400e0242200041012040502000800c1044044200000800400000c2080100439001040c100000070056304521008020060408a000880402804008400400188010880000003402000044c0100048081200000004100000010c000010c0300202000000024000000900044040008100200870a0001008000000000832002000002088108024002000111001004108800000010200000008801100009400010400040401000e48044080004440060400100e0480621000040022202810020404801600600808008008010010008004402814c0002338080404008404080804800040490f00844200980011800000132a0828442081a40050228120044901004800000000000100600052004c1000020201400042004100110b10004000000009803b02000908100400c8101200004300b10000080800040020200052400090400000001880140820b0028400800001280011100081040002021040904c00009004442820c0900683404029983009000800020400200840808051000020530088002c000010006000220042002482580018300000410460004001018080001000200201a0041081000021101c40008592280102028000221002002002800100008024c820080100800c02040020000182104a21000002841000480020480220012020040820b84088000a00410000080400200020120004040848211002002020400140c80400080009801044001001001081410800080450040030200000204000400840400000000200400400000a100882644100124108004420404120640002221100885110000050088044080000901008d010008100400000090020c900c40100040080010110124000801020201048002000000020801220b140803100000044000048502a0d6c00010825000010407040a00200800489c0400101484104240100000800000000000004210830190010c0420880810cd00240480840006400042200004000a0304000804000809a08002022003900010480e0140400000a0401090000000025000084000002c004008108000020003140800200442010000a00090082008804000118004010044002840080040414088000812006100200c00000000000098025040010001202500400300400020101002800a40400286963100803200f027000062800000480848000000802003052008000210400000000003440000400010a2d0000004040008800041040000410400004000040512180080084100000104028000881110040020080820008060000089806904020240800c000810a004240400011000445820401204000018038042000000090000151201000041021000434000020581000c0000080080000000010020140048c0800200000007008100004002e100108008832405101800000000000c10008024c0000f80001801030010000084002100200080200008c80c4044010808810064000400100210100428a000100200200080840000042040000004100100004008100000000480244402008080064800000000a0851006100800002400100000000048000400088000020801202800821080000c01000211008040080303800154000c40480800c00021120480000028032001000011080000225401040000000085000004000004000200241080010240008050809400812041000000902000104000d10059100001014029200000245401022d800004800444000002240801030101800002202824080040010100c40080000220044004100020c4000402161108024a40000409000005000082080800240022101000220000408202801c4290230000220000088809000b210004104000302000000100e2196002000b00000000000c800080081000000300418020200000884800021000900609014080401040100000000a00008000000a800009420002000401b004880a0010000810820208000040104000240004400080008010a00200008009002004080608a006204020b010002001010421010401005904030880010002011843c00083a20200280040060410000040000008000000000000080410000040060000030123001000c050a1002004000000010000028244802000020004a0000002208034010002801400050108000000000204000004028600430014020010088c00080441232000089000120000020800411000000280400000000200a200000102049000000808a20412000000141404400210810000008022001000000000000e0014000522405100009608280800c0002301018c000004010220000004002208000a002010201209002000000820284000c01890240800000200006000242210000401000001000808004040208a810a0820280100000000013900000400201040080000108200d320000220080000400a60940000001004091100400040024110002408d20022020000820c00000000400020080092090040502004104a80400008040544048200010088010823003040080444001201d700c0000280424008080000008e000002000010828002405800008018001110040002011006040008800310101002c0008c080481008008010800a0010210200000011010061000000200c292049000000412a409240c0164102000022040000080900005c800140086088008220004a801600010043600044220420310410a11088403801500001000302064110004210004098888222000040c03000a0020019020c0622910000c0800c0408001a15420110120044800400000e005002020100c0012000010000020c04008000822010708430021c0005000000400c008000201010800002288200400964209982000804c00200000100880200001208041201000000100e006020008820400000080584a60923010080220000008800004000089122000412410a0408420508511080c002c0020810028000007081000c80000040000a90a8002401009404200601110001000100014000000101208801400080084b0028420020005008101001280a180004108200800402100000100004110022049200800c013006004001e036500084040010000302900000180102102204120000400c2000004300408120000804c20001000200100800440100208000302808004a04002401400d421122092289010004cc00020a800491401018d00004000060101404008120000205002100000000a402407802044280000028890201440123018800040308820802882083000a9248000003400984002600403030400000020008100128001271080808400150104000080030000800002400020134010c04262028c0100800020008a0044026448006a0040000314144052000022001c0424a104a080830092000110480400888220083100112212200100000c028000018410005102018020410100481140001000a00004000214012c14a00120808008008030094441200002008004000710068180082022d01050018020480001a014420210500000080000200000c80400400001840a0000008810a4028100010c1400000084008900000410a00000640000300134488010001810010103880300000048800040090084830001000008800680100000000204840480024a401120050604040180002c088040102016086400420400020400100090000008400001008809000004000010000822011100401080002002010800800000001000102200000400205080000201b42300400188c000c22400c3208065000020009001500000028200500300100200080400003006c0028421130010006002040001021410009080002005320040008800e810022000004000010008000010400009a000002200011d0282100c01004c20802c008001801000808000000401a900d012009400000c000e010000028800000401000140202040084280008408824040040004082000800200000c0608084000a0040000480041008030005006800000280210401310081208000000012000500000100140012202108850000020000808000064000c0020010810000088f0000208120421000a4608010000813140180040a0160400808810084000000408591804008005080e0400920018408040100208802004408081400008024222a100450000620028060000005012004000200a01404040041110082204000022008000082c00006004010220000028008000003008800000200e0025004002001008000000000003000040400204120c64008004824000225801009480810002401080058020c044104048028010140024000000809508188000001032112000004884488b0241314409104440020123240021001201204100e800000100ea0240021000011000110018008e102a10000a980a009200508014442442111256806001110600020200020081022004000003009c1040286000008014081e010000008000402000c00100809200841064000000042064030100041801c02210140c0204004191805090000000c0080006044011000c31800800920c802c0000014008c40800011000002112200008210561000000080000008201109400006c04214840240000010008240110820080002000000204400031000180000204082021048e20101802084060900000412004220000020000000000000100020f010401804400010000000088100400108006010202010101400880240021000842003001200004c08000400810a0020000481c002220200009922081880000010a0050001000000a001004c08c0460e02018494020c02400000442141425900c4800220000080006603024800400c102481c004000ae414120400004000000002120e000002002042a00080900000400c1012000204009000008088001002341008042006000000844400a0030c200a00010020001a0005010800800cb4010800100012016004000c210200000008c018800083802002440006000606000120800308280020002004800002000002100400160110010011000000a104020000005080d00010100000520881040024201004020c0080a8040818008805004902000100800420410400040300000105000824c110022440010801080000000240501200000000010040000048a83000610c0102001c0000000040416480000010404010000004200510004000002030144800020100108200000400000d0c84030000000430002002100280180000002000018002400110200402021020800100680088080000000520004010040220008820010200030020804080003205000204a00810e40480041101100808040020000100a0010028020604002100080a0940050020080000000000418600c22001901000020020100000040004020809000000080080a00122820800002100012410000061c06000c000400002801000400001001010011080204002118200000c060000100000000902880020028220410008400020000005100200900080801048000021040000000418a040000241016c880202081000985000410200000000000040009000004220090080000001141000008002280005004080c840038041420020004210608a10200103cc10350001a0002022010000019c0020020ca104000001612800c0024002000449002e014818304c240030001800812023002801012400200200004040052000040888002401180210a002801a00180660100002044208000409000822201080200100600810034086040008000808400a00c008202400000020100004021200000008102121083801a024204802094000c191410004614410010100000010080000008520480000804404801200481400101442000082000018008180000000001040140100008900048601001000803800000000e003688580008a0000000500800109800420101200103400000c844000080020813040221000000038204091200800849002000100000004080410044c00842182b820240001284024009220020804000402000014021000843000804000002008800c0003040400084820001100081100441100101004400a024000a00024201200040208001100081000508062c008a0404800000000020101042099020200020008020008002400004000440003400040001010049000000341301301082642024500086022010090800048413082004882002040000c80040000200002a050140018004804000011100012043310000004000012401046000000008a107002004a012009100180300400100080120010004080100d190000422014202910000d03a14100070070080038408060002000040000402120082000300005800400a60000001401806000008201020e10020080044022080100001a200010300008000800000104a000300045200c0022200000208004800a002101020001210008d0104c00000a1040000102008410444020000102008b00000000a00040000040800024c14005180204000008920000000031000004400000800040000016800a040002401421008182041000001000c442000018000000100080004086000200900000600004050200008200000000041202000404080000109040090084120004200000200008820040842000014021000110000000400020480a402012000002204c0000430080180108c21280a00020030010000000064108001800800403201420a00000200800001168018404208a004000088008a80800080a8848852008800420806840000000090008010190c301004600000040100001201000100401a808000c48805081000400d2080013a6800220028001128085000000001000248000000070040082208000044402018080000016083100010005e8004a01000080a00a00002000040894c8100a028c02401800000000000184100100930048031400010301204680000200004580000088280028006810028081000401200102240082020000940a0280800400040040100388008000818408c00000301008188000021080440020000a0120000401800480404204004001004823202400344940060000480231000010000000000000d0000008004008018008a000000215a10040012800820410000000220288002020010004200011448801c8000004008000002044000080800000012028004820004000004002811000800490400030002002000301000008c2010080100302028020200002000982080000c180000080110c00100020a0008200001004088840a0100800081400048100005002400120801022000000001000802200010000000000000020012404100011000480012008100418000800800000020001084580000030008088002104000004041201000000000000202400080e100600480380001441102500008403204018120010a1024980204000001006400d00000100088800001220000040000000000a4810040048000800204400811810040000a800080400000001000022400800090a80009008800080880210401040100210c10001000040002000000400404001200100052090080080000120001000808c3000098300400400002004600010000000aa080024012400000900a0026800424480000001004111008184220000c1010800100204818600000040144240000004018000000402200000000084502320808410448102000084000202089004080000021000002004010180007200001000004440098000020014470004009000408001508102001b200108000102700000030000000922404000000400008224500220021000002245000018004000001001080000002108298000020100c0080c80000002008000000002800000800012110500048008a00100012040100030002100062000701000202800050100001000040a008886004014008022401240084000c0000009018000201000a0400014000100288846000c288002000102009880003010008000090400000001000000928001002c0080012001004000400800888000005000090010040626071800010042401108000008000424020001000001104006c0000b20048040120220041000000040000152400000800010808020a580080003180009105002800401a004800822cc02808020501100810104002080010051014080080
private def highMask : ℕ := 0xfffffffffffffffdfffffffffefffff7ffffffffff7fffffffffffffff7ffffdffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffdfffffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffffffffbfffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffffbffffffffffffffffff7ffffefffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdeffdfffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffdffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffff6fffffffffffffffffffffffffffefbfff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffbfffffefffffffffffffffffffffffffffffffbffffffffffffffffffffdfffeffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffeffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbfff7fffffffffffeffffffffefffffffffffffbffffffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffeffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffefffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffdffffffffffffefffffffffffffffffffffffffffffdffffffdff7ffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffffffffffdffffffffffdfffe7fff7fffffffffffffdff7fffffff7fffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffffffffff7fffffffffffeffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffeffffffffffffffffffefffffffffffffffffefbfffbffffffffffffffffdfffffffffffffffffffffffff3ffffffffffffffffffffffffefbbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7fffffffffffffbff7ffffffffff7ffffffff7ffffffffefffffffffefffffffffffffedffffffffffffffffffffffffffffff7ffffffffffffffffffffffffddfffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffefffffffffefffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbfbfffffffff7ffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffdfffffffffdffffeffffffffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffdffdfffffffffffffffffffffffffffffffffffefffffffffffefffeffffffffdffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffefffffffffffffdffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7ffffefffffffffffff7fffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdffffffbfffffffffffffffffffffffffffffffdfffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdfffffffffffefffffffffffffffffffdfeffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7ffffe7cfffffffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffdffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffdffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffff7ffbbffffffbffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff77ffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffbffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffbffffffffffffffffffffffffdfffeffffffffffffdfffffffffffffffffff7ffffffffffffefffffffffffffffffeffffdffffffffffffdbffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbfeffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffbfffffff7fffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7efffeffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffffffffdffffffdfffffffffffffffffffeffbffffffffffffffffffffeffffffff7ffffffffffffffffffffffffddffbffffffffffffffffffffffffffffffffffffffffeffffffffffdfffffffffffffffffdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffff7ffbdffdfffffffffffffffffffffffffffffbf7fffffff7feffffffffffffefffffdfffffffffffffffffffffffffffffffff7fffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbfffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fefffbffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffdffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffffff7fffffffff7fffffffffffffffffffffffdffdfffffffffffff7fffffffffffdf7fffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffeffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffefffffffffffffffffffffffffffffdffffffffffffdfffffbffffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffdfffffffffffffffffbfffffffffffffffffffffffffffffffffefffffffffdffffff7fffffffffffffffffffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff5ffffffffffffffffffff7effffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffffffbffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffbffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffdfbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffeffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffdffffffffffff7ff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffeffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffff9ffff7fffffffdffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdfffffbffffffffffffffffffffffffdffbfffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffefffffffeffffffffffffffffffffffffffffffffffbfffbffffffffffffffffffffffffffffffffffffffffffffefffeffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffefffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeeffefffffbffffffffffffffffbff7ffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffe7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffdffffffffbfffffffffffffffffffffffffffffffffbfffffffffffbffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffffffffffffffffffffdffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffdffffffffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffffffffdffffffffffffffffffffffffffdeffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffffdfffffffffdffff7fffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffdffffffffffffffffffffffffefeffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffffff7fffffffefff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffeffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffeffffffffffffffffffffffffffffffffffbffffffffffffbfffbfffffeffffff7fffffffffffffffffffffffffffffffffffcfffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffeffffffffffffffffffdffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffff7fffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffbfffffffffffffffffffffffffffcffffffffffffeff7ffffffffffffffffffffffffdfffffffffffffffffffff7ffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffffffffbffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffeff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffeffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffdfffffffffffffffbfffeffffffdffffffffffff7fffffffffffffff7ff7ffffffffffffffff7ffdfffffffffffffffdffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffefffffffffbffffffffffffffffffffffffffffffeff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffdffffffffffffffffff7fffffffffffffffebfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffdffffff5fffefffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdffffffefffeffffffffffffffffffffffffffffffffffffffbffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffff7fffffffffffefffffffffffffffff7fffbfffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffff7fffffffffffffffffbffffeffffffffffffffbfffffffffffffffffffffffffffffffffbfffefffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffff6fdfffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfbffeffeffffffffffffffffffffbfff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffeffffffefffffffffeffdffffffbfffffffffffffffffe7fffffffffffdfffefffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfff3ffffffffffffffffffffffffdffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffdfffffffffffffffffffffffffffffffffdffffffff7ffffffffdffffffffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffff3fffffffffffffffffffbffffffffffffffffffffffbfefffffffffffffe7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffeeffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffdffffffffffffbefffffffffffffffffffffbfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffffdfffffffffdfffffffffffffffffff7fffffffffffffffffffffffdfffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffeefffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffbffffffffffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffbffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffefffffffffffdefffffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdf7ffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffeffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdffffffffffffffffffffeffffffffffffffffffffff7fffffffff7ffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffbfeffffffffffffffffffbffffffffffeffffffdffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdbffffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffeffffffffffffff7ffffffffffffffffffeffdfffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffff7fffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdff7ffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffffffffffffffffffff7fdffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffbffffeffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffefffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedffeffdfffdffffffdfbdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffefffbfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffffffffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffffffffffdffffffffffffffffffffffffffffffffffffffffffffdffffffbf7fffbffffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdffffffff7fffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffdfffffffff7fffffffffffffffffffffffffffeffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffdffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffbbfffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffffffffdfffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7ffdfffffffffffffffdfffffffffffffffffffffffffffefffffbff3fffffffffffffffffffffffffffffffdfffffdfffffffffffffefffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfeffffffff7ffffffffff7ffffffffffffffffffbfffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbfffffffffffffffffffffffffffbfffffffeffffffffffeffff7ffffffffffbffff7fffffffffffffffffffffffffffffffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffefffff7ffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffdffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffdffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffefffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfbf7fffefffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffeffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffbfffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffefffffffffffbffffffffffffffffffffffffdffffffffffffffffffffffff7fffffffffffffffefffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdff7fffffffffbffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffeffffffffffffbffffffffffdffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbfffffffffdfffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffffefffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffdffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffffffffdfffffffffffffffffffffffffeffffffffffffffffffffbffffffffffffffffffffffffffffffffbffffcfffffffffffff7ffffffffffffdffffffffffffffffffffffdfffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdfffffffffffffffffffffffffffffffdfffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffdffffffffffffffffffffffff7fffffffffff5fffffffff7fffffffffffffff7ffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffff7fffffffffffffffff7ffffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffefffffffffffffffffffffffffefffffffffffffdff7ffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffeffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffefffffffffffffffffffffefffffffffffffefffffbff7efffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffefffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffff7fffffffffffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffefffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7feffffffffffffffbffffffffffffffffffffffffffffffdfffffffbfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffeffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefeffffffffffffff7fffffffffffffffffffffffffffffffffffffefffdfffffffff7ffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffff7ffffffffffffffffff7fffffffffffffffffffff7fffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7ffffffffffffffffdffffffffffffffffffffffffefffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffeffffffffffffffffffffffffffff7fffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7ffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff7fffffffffffffffffffdffffffffffffffffffffffffbfffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffffbfffffffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffffffdfffffefffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7fffffffffffffffffffffffffffffefffffffffeffffffffffffeffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdffffffffffffffffdfffffffffffffffdfffffffbfffffdfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffeffffffffffffbffdfffffffffffffffffff7fffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffbfffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffdffffffdfffffffffffffffffffffffff7ffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdffffeffffefffffdffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7fffbffffffff7ffffefffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7ffffffffffdfffffffffffffffffffbfffffffffdfffdfffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffdf7ffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffdffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fdffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdfffffffffffffffffff7febfffffffffffffffdfbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffbfffff7ffffffffffffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffffffffbffbfffffffffffffffffffffffbffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffffbffffefffffff7fff7fffffffffffffffff7ffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffffffffffffffffffffff7ffffffffffff5fffdffffffffffdffffffeffffffdfffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fffffffefffffffffefffffffffffffffffffffbffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffbffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffdff7fffdfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffeffffffdffbfffff7ffffffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffd7fffffffbffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffefffffffffffffdffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffffffffe7dffffffbfffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffff7fffffffffffffffffffffbfffffdffffffffffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffffbfffffffffffffffffffffffffbffffffffff7ffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffcff7ffffffffffffffffffffffffffdfffffffffffffffffafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffffbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffff7ffffffffffffff7ffbffffffffdfffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7dfffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffff7fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdefffff7fffffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdefffffffffffffffffffffbbffffffffeffffffffffffffffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffbffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffbbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdff7fffbff7dfffffffffffffffffffffffffffffffffffffefffff7ffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffbbffbfffffffffff7fffffffffffffffffffffdffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffff7ffffefffffff7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff7ffffff7fffff7fdfffefffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffdfffffffffdffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffeffffffffffffffffffffffffffffffffffffffffffffffffefff7ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffedffffffffffffffdfffffffffffffffffffffffffffffffffdffbfeffffffffffbfefffffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffefffffffffffffffffffffffffefffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffefd7ffffffffffffffffffffffffffffffffffffffffffffff6fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffeffefdffffffffffffffffffffffffefffffdffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdf77fffffffffffffffffffffffffffffffe7fffffffbfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffffffffffdffffffffffffffffffffffffffffffffffffdd7ffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffbffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffbffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffdffffffffbfffffffefffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbdfffffff7fffffffffffffffffffffffffffffffffffffbfffbffffdfffffffffdffffffffffeffffffffffffffffdfffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffeff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbf5fffbfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffdfffeffffffffffffffffffffffffffffffffffeffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7ffffffffefffffffffffffffffffffffffdffeffffffffffff7fffffdfffffffffffffffffffffffffffffffffffffffdfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfffffff67fffffffffffffbffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffbffffffffffffffffff7fffffffffffefffffffffeffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffeffff7fffffffffffffffffffffffffffffffffffdffffffffbfffffffffffffffffeffffffffffffefffff7fffffffffffffffffffffffffffffffffffffff7fbffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffdffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffefffffffffffffffffffffffffffffffffbefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffffefff7ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffdffffffeffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbfefffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdfffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffff9fffffffffeffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbff7fff7fefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbffffff77ffffffdffffffffffeffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffeffffffffffffdffffffffffffffffffffffffebfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffbfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdfffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffbfefffffffffffffffffffffffbffffffffffffffffdffeffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbfeffffffffffffffffffffffdffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdff7fffffffffffffffffeffffefffdfffffffff7ffffffffffffffff3ffffffffffffffffffefffffdffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffdfffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbfffffffffffdffffffffffffffffffffeffffffffffffff7fffffffffffffffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffbfffffffffffffffffeefffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffff7fffffffffffffffffffbfefffffffffffffffffffffffffbffffffffffffffdfffffffffff7bffffd7fefffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffff7fffffffdfffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffdffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffff7fefffffffffffffffffffffffffffffffffffdffffffffffffffefffffffffffff7ffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffdfffffffffffffffffffbfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffeffffffffffffffffffffffbffffffffffffffffff7fffffffdfffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffefffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffefffffff7bfffffffeffffffffffffffffffffffffbfffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffeeffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffefffffffffdfffffffffffffffffffefffffffffffffffffdfffffffbfbffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffdffffeffffffffffffffffffffffffffffbfffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffbbfffffffffffffffffffffffffffffffdfffffffffffffffffffffdfffffffffefffbfffffffffffffeffffffffffffffbffffffffff7fffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdfffffffffffff7ffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffbfffffffffffffffffffffffff6ffffffffffffffff7ffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffefffffdffbfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffefffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffefffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffdfff7fffffffffffffbffffdffff7fffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffffffbffdfffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffff6fffffffffffffffffffffffffffffffbffffffdffffffffffffff7ffffffffffffffbffffffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffdf7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffefffffffe7fffffffffffff7fffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffddffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffeffff7fffffffffbfffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffeffffffffffffffffffbefffffffffffffffbffffffffffdfffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ffbfffdfdffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffff7ffffffffffffffffffffff7fffdffffff7fffffffffffffffffffffffffffeffdffffffffefffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffff7ffffffffffffefffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffdfffffffffffffffdfffffdffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffffffffffffeffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffeffffffffdffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffbffffffffffefffefffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffffffefffffdffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffdfffeffff7fffffffeffbfffff7ffffffffdfffffffffffdffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffdfffffbfffffffffffffffffffffffffffffbffffffffefffffdffffffffffdfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbffffffffffffffffffffffffffffffdffffffffbfffffffffffffffffffffffffffffffffffffbffffffff7dffbfffbeffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffdfffefffffffffffffff7fffbfffffffffffffffeff7ffffbffdffffffffffefbfeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffffffffffffeffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffdfffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffffffffffffdffe7ffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfbfffbfffffffffffffffffffffffffffffffffffffdffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdfffffffffffffffffffffeffff7fffdfffffffffffffffffffffffffffffffffffeffffffffffefffffdfffeffffffeff9fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdfffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffbffffffffffff7fefffffffffffdfffffffffffffbeffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7fffffffffffffffffffffffffffffffffedff7fffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffbffdfffffffffffdffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffff7fdfffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffffffffefff7ffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffff7ffffffffbffffffffffffffdffffffffffffff7fffffffffffffffff7ffffffffffffffffffffffeffffff6ffffffbfffdfbffffffffefffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffdfffffefffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffff7fffffeffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffdffffefffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffebffffffffffffffffdfffffffffffffffffffffffffffeffffffff7fffffffffffffffffffbfffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffbffffffffffff7ffffdfffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffbffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff9fffffffffffffeffffffffffffefffffffffffffffffffffffeffffdfffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffdfffbfffffffffffffffffdfbfffff7fffffffffffffffffffffff7dfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffeffffffffffefbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffbffffcffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffbffffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffbfeffffffffffffffffffffffeffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffbffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffdffffffffbffffffffffffffffffffff7fffffffff7fffffffffffffffffdf7ffffffffdfffffffffffffffffffffffffbffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffaefffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffdeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffffefffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffff7fffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffffffffffffffffff3fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffff7fff7ffffffffdfffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffeffffffffffeffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffeffffffeffdfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffefefffffffdfffffffffffffffffffff7ffffffffefffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfffdfffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffdffffffdffffffffdfffffffffffffffffffbffffffffffffffff7fffffff7ffffffffffffffffffffffffbfffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbdfffffbfffffffffffeffffbffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77fdfffffffff7fffffffffffffffffffbffffffffffffffffffffffffffffbfffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffbfffffbfffffbffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffe7fffffffffff7fffffdfffffedffefffffffffffffffffffffffffdfffffffffffffeffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffbffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffefffffffffffffffffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffeffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffffffffffffffffffffbfffffffffdffbffffffeff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffff5ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffdffffffdfffffbffefffffffffffffffffffffffff7fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffdffffffbfffffffff9ffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffbfffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbfffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdfbbffffbffffffffffbfefffffffffffffffbfffffffeffff7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffefffffffeffffffffffffffffeffffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffddffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffbf7dffbffffffffffbfffffffffffffffbfffffffffffefffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffdfffffffffbffffffffffffbffffff7df7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffefffffffffff7fffffffffffffffffdfffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffff7fffffffffffffffffcffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffdfffffffffffffffbfffdffffffffffffffffffbfffffffffffffbffffffffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffffffffffffffffffffffeffffffffffffffefffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffff7ffffffffffbffffffffffffffffffffdfffeffffffffffffffffffbffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffffffffdfffffbffffffffffffffefffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffffffffffffbfffffffffffffffffff7fffeffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffff7ffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffbfffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffffffdf7ffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfffdfffffffffbfffffffffffffffffffffffffffffffffffffdffff7fefffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffff7feffffffffffffffffffff7fffffefffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffbffffffffffffffffffffffffffffffffffeffffffdfffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbfffffffff7ffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffbffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffeffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffff6fffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffbfffffffeffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7ffffffffffffffffffdffffffffffffdffffffffffff7fffffffffffefffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff77fffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffffffdfffffffff7fffffffffffffffffffffffffffffffffffffff7fffffffffffffffeffffffffffffffffffffffffdfffdfffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffff7ffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffbfdfffffffffffffefffffffffffffffffffffbffffffffffffffffffeffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffbbfffffffffffffdfffeffffffffffffffffffdfffdfffffffffffffffffffff7fdffffffffffffbffffffffffffffffffffffbffffffffffbfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffeffffffffffbfffffffdfffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7dfffffffffffffffffffbffffbffdfffffefffffffffff7fffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffeffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffff7fffffffffffffffffffffffffbfffffffffffffffbffffffffeffffffffffffffffffffffffff7ffffffffffffffbfffffffbffff7ffffffffff7fffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffeffbfffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffdfffe7fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbfffffffffffffdffbeffffffffffffffffffffffffffffffffffffffffeffffffffbffffbffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffdffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7fffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffeffdffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffff3ffffdfffffffffffbffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffdfffffffffffffeffff6ffffbffffffefffffffffffffff7ffffffffffffffffffdffffffffffffdf7fffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffffffff7fffdffffffffffffffffffffffffffffffff7fffbffbfffff7ffffffffffffffffffdfffffbbffffbdffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffff7fffffffffffffffffdffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffefffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffdffffffffffffffffffffffff7fffffeffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffdffdffffffffffffffeffffffffbffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffff7fffbfffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffbffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffdffffffffffbffffffffffffffffffeffffffffffffffffffffefffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffbffffffffffffffffffffffbffffdffffffffffffffefffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffffdbfdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7ffffeffeffffffffffffffffdffffffffffffff7fffb7fffffffffffffff7ffffff7ffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffbff7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffeffdfffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7fffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffeffbffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffdfffffffffffffffff7fffffffffffefffffffffffffefffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffeffefffffffffffff7ffffffffffffffffffffffeffffffffdfffffffffffffffffffffefffefffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fff5ffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffbffffffffffffffffffffffbff7fffffffff7ffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffff7ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffff7fffffffdfffffffffffffbffffff7fffffdf7ff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffff7fffbfffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffeffff7fffffffffffff7fffffffffdfffdfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbf7dffffe7fffffffffffff7fffffffffffefdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffefffdfffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffffffefffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffefffffffefffffffffffdffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffeffffffffbffffeffffffffffffffffffbffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffeffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffdffffffffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffcffffffffffffffffffffffffffdfffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffff6fffffffffffffffffffffffffffffffffffffffffffbffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffbffffffffffffffffeffffffffbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffefffffdfffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff7ffffffffffffffbfffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff7ffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffbfffffbfffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffffffffdfffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffefffffffffefffffffffbffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbffffffbffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdffefffffffffffffffffdffffffffffffffff7ffffffffffffffffefffffffffffffffffeffefffffffffffbfffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffffff7ffffffffff7ffffffffffffffffffffffffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffddfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffbffffffffffffffffffffffbfff7dffeffff7fffffffffffffffe7fffffffffffeffffffffffffffffffffffffffffffffffffffbfdfffff7fffffffffffffff7ffffdfffffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffffffffffbfffffffffffbfffffffffffffffffffddeffffffffff7ffffffffffffeffffffffffffffffffffffffffffffffeefffffffffffffffffffffffffff7fffffffffffeffffffffffffffffdffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffff7ffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffeffff7ffffffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffffffffffffffffffffffffffffdffdffffffffffffffff7fffffffffffffffffffffffff7fffffffffffdffffffffffdffffffffffffffbbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfbbfffffffffdffffffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbfffeffffffffffffffffffffefffefffffffffffdeffffffffffffffffffffffffffffffffffffff7ffffffff7fffffffffffffffffffffbfffffffffffffffffffffffff7fffbfffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffbfffffff7fbfffffffffffffffffffffffffffff7ffffffffffff7dfffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffffffefffffffffffffdf7ffffffffffffffdfffffffffffffffffffffffffdfffffffffffdffffffffffffffffffff7fdffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffdffffffffefffbffffffffffffffffffffffefffffffffdfffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7fffffffffffffffffffffffffffffffffffffffffffffdffffffffffefffffffffffffffffffffffffffffffffffffffdfffefbfffffffff7fffffbffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffff7fffffffefffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffeffffffffffffffffffffffffffffffffffeffdfffffffffffffffffffffffffdfffffbffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfff7fffeffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffdffffffff7fffffffffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffffffffffffeffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffff7ff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdfffffffffdffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffff7fffdffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffefffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7fefffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffefffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffffefffffffffffffffffdffffffffffffffffffbffff7ffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff3fffffffff7ffffffffbffeffffffffffffffffffbffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffff7ffffffffffffff7fffbffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffefffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7fffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffffffffffffffdfff7fffffffffffffffffffdfffffffffffffefffffff5fffffffffffffffffffffffffefffffffffff7ffffffffffffffffffdfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffdfffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdffffffffffdffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffdffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdffefffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffeffffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffff7ffffffffffffffffdffbffffffffffffffffffffffffefffffffffffffdffdffffffffffffffffffffffffffffffffbffffeffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffbfffeffbf7ffffffffffffffffffff7ffffffffffffffffffffffffefffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbffffffffffffffffffffffffffffdfffefffffffffffffffffff7fffffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffbffffffffff7fffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffeffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffff7fdfffffbffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7fffffffffffffeffffffffffffffbffffffffffffffffffffff7fffffffffffffbffffff7ffffffffeffffffffffffffffffffffffffffbfffffbfffffffffbbffffffffffffffffffffffffffffffffffdffdffffffffffffffffffdffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffdfffffffffffff7fdfffffffbfffffffffffffffffffffdffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbffdfffffffffffffffffff7ffffffffffffffffffffffffffffbffffffffff7ffffffffffffffffffffffffff7ffffffffefffefffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffff7fffffbffefffffffffeffffffffffffffffffdfffffffffffffffffdfffffdfffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffbffffffffffffffefffffffff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdafffffffffffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffffffffffffffffffeffffffdffffffffbfffeffefffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffff9ffffffbffffffffffffffffffffdffeffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffeffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffdffffffff7fdffffffffffffdfffffffffffbffffffffffffffffffffffffffffffffffffffdfff5fffffffffffeffffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffefffffffffffffffffffefffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffdffffffffffffffffeffffffffffeffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffeffffffff7fffffffffffffff7fffffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffdfffffffffffffffffffeffffffffffffffffffffffffffbfffff7ffffeffffffffffffffffffffffffffffffffbfffffffffffffffffefffffffffff7ffffffffffffffffffffffffffffefffffffffff7ffffffbffffffdffffbbdfffffffffffffffffffbfffffffffffdfffffffffffffffefffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffff7ffffffffffbffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbffdffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdfffffffffffff7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffbfffff7fffbfffffffffffdffffffffeffffffffffffffffbfffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7fffffffffffff7fffffffffffffffffffffffffffffffffffffffffffdfffffffff7fffffffffffffffffffbffffffffefbbffffffffffffdffbfffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffee7fffdfffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffffffffffffffffffffffffffbfffbffffffffeffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffbffffffffffffffffffffffffffffbffffffffffffffffffffff7ffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffdfffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffdfff7ffffffffdfffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffffffffbff7ff7ffffdfffffffffffffffffffffffffffffffffbbffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7fffffffffffffffffffdfffffdffffffffffeffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffff7ffffffffffffffffffffffdffffffffff7ffeffffff7ffffffffffffffbfffefffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffdffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7fffff7fffffefffffffbffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdffffffffffffffffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffefffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffdffffff7fffffffffff7ffffffffffff7fffffffffffffffffffffffffeffffffffffffffffbffdffffffffffffff7fffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffff3fffffffffffffffffefffffdfffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffbffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdfffffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdfffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffeffefffff7ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffffffdffffffffffffffefbffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffef7ffffffffffffffffffffffffffffffffffbfffffffffffffffdffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffdffeffffffffffffffffffffffffffffffffdffff77ffffffffffffffffffffffffeffbfffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffff7ffffffffffff7fffffffffffff7fffffeffffffffffffffbfffdfffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffebffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffff7fffffffffeffffffffffffffffffffffffffffffffdffbffffffffffffffffdff7ffffffffffbffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffeffbfffdffffffffffffffffffffdffbffbffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff9ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffeffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffbfffffffffff7fffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdffffffdfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffff5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffff7ffffffffffffffffffffffffffffbffffffffdffffdffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffd7ffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebffffffffffffffffffffffffefffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdffbffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7dffffffff7fffbfffffffdffffffffffffffffff7ffffffffffdffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7effffffffffffdffffffffffffffffffffdfffffffffffffffffffffffdffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffeffffffffffffffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffdffffffffffdfffffffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff77ffffffffffffffeffffffffffffeffffffffffffdffffefffffffbfffffffffffffffffffffff7fffffffffff7ffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffeffffefffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbfffffffffbff7ffffffff7fffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffeffffffffdfffffffffffffffffffffffffffffffffff7ffffffffffffffbffffdffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdeffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdfffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffff7ffffffffffffffffffdfffffdffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffcfdffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffefffffffffffffffffffffffeff7fffbffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdfffffffffffffbfffdffffffffffffffffbfffffffffffffffffffdfffffffffffffdffffffffffffff7ffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffffffbfbffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffdffffffffffffffefffffffffeffffffffefffefffeffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffdffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffffbfeffffffffbffffffff7bfffffffffffffffffdffefffffffffffffffffffbffffffffffffffeffffffffbfffffffffffffffbff7fffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffbffffffffffffffffdfffefffffffdfffffffffffffffffffffffffffebfffeffffffffffffffffffbffffff7fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dffffffdffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffbffffffffffffffbffbfffffffffdfbfeffff7

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1285029888+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1285029888+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 4188 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1285029888+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1285029888+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1285029888 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
