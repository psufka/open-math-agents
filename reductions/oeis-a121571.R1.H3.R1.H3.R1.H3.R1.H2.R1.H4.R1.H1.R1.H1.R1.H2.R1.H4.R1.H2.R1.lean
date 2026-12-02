import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
open Finset OMA.S_oeis_a121571 FourthQuotientCount FourthWindow FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def lowMask : ℕ := 0x20460040000810010220001865e8202028118201420c1002000000010040810000000004100000800109000120041061206208200048500c0000100404000000800408082008400000840218020103000802204008010c2210200900040000110004880420001100100008180000002a094e1520022000906280000000c21080048010000048a2400001802000062299080040032908224400800001414d004000000802800008000002080000120001a001000859100080004200100a08a0000106090006a00a000000120020008b014800006020000850100400108005008802200080004924410400000400080220000208380222080000a02000a0010014000800040802445100208002400000000101011000000200000038002041800800028000000040006001000808000002200903440030089090000020208018501000202210302402010000010c00400000008000000c00040a90006000020100000000028000600044084000380000422040091010100002813140000402080808000080202080400850010a3800448100440008400462032480010200408008901844081100810409100302000801200002410000000230208830018020401004400b02111608842000c0122010400011000c04180040020b400080002000a2501000000800440a00842822280104300600100a00000804010200100580200402a000002400000200800040002084041000000381001880c0420800000c008802002800d00010001000500601001001881080000422204000000401a082c000106430100020080800200804120220001000018122009068800460200141190602114102050000068001c0840200200000400200221304000010a100100500e80000800000802220000100020441422080820000002001000402022900015041500010002801000400200a000c200000181480800401910000000088260000424000022100000ca40002018000000418200800444800120800a003140200008408000803080021880202002408214600200200000010000024001c008000480848c040120001108000400000004000001000020023000302000000082000220000400008100080080000011c128000015000000204b1c008055c00ca20000000100500004620110000040000020000004008200802088100060000100000001c1020020001022080000400410200402141804800000280300060014401a201000000000808002200005c010000010001c204012000c0000340000000040001c040028044043005200008884c0000000000000120082800101000340280109488000840820005000008100040a000009201001aa00200020200003000012800400a6006000102000010000a8a7011004c0040004004020104029001080020290200000208000200120281004800000400440000420081002040200020802800804043001800000000c0010005002203104100402000020000820400024084800420040280000140240108010000040001009084000008b41408120401300290004200810810800801000080024020240100008001000103009004000820080020080040010080100001102091800c0000a04100010300800000008006001a10800000a10264000080000024004001000400102e86000041000802c0041080500101000400240024c0d002400018080800800c0000200414000000460004c0802804028c401d00080024092200015000040200000000080400080540002000202003404000020a9424818000400009024209800c40800082028000708000009200020000001082000082010200000830441002220082000824001004c4014028101088000020203000040004100080005081000002695205000020144444a18400200000002200406010080461010108300088000201802480000880100000007a0200080000890005018c0c0020210c1003846400710480404140024102040022003001000020001000000842008002010000400020010004086208000109845000001008544080804080324c0005080004080040000200c404000003400000004200010068011000900001000004304221000040062000020880204508010c110010410011a00400a033005208101000411000800859200880184a8a1108180048030201410c0000200084190000840000028002c024004440002404008913000004000202080a08a00020411008900d0020320000065020008004020000408040020402000010000042240014000a0400124008248000010000c0c04004000802042000000000000020001c6208008020000c084808086842018002005000008002b00000741100400000802910000301000000c000845800000982001180080a5240102042200400800840000011140880050408e0400222100800100200110008101001a0020930009000004000000000000060040040010330111400100028002000862801808204480201220032004012048081004900a20102242000000000009000104320801000050000029080000040061034030000000010a000480480900408c010020308808800002409a820400002009082598000100800011024002000000080545000a1604140001240008b024012000041020a10400400000400000100000000088262001020c13240800080000284100008062670000441807004300400020000000080280001820108008822241001500080000200404404c410000000060020280040048000012a0010004482080810020800a080008000182605102800025009020801c0208400080200dc02221000820b80a4010408210800e010581840c04400a04080c00410000080028040000500200010c300014008c000400128001420080800900146108004800402004001080080000000000800320000000000404800001000011800080100004c1001021003084204000009002102000000c000020840080000010049082000000810000011600084040030000800209000000000010a00000900406001180414531340000004002080d020000008800802a012008048000000422462820524800002066020000008142c480022008002400000000000111001830008000412104140100c900520000000430c88098400020200018000041010104020004010008c0400401008010000100210061200100000040000008400000015000000000218811200461300800044218000110001021600001000080000230089006010043000104200000408000a800600000040002408a4000400000403041080c00004408a000004081011098000004004000000800080e413008400c08001000004008000110008088000005142080004001464c0040211100180a00000260b2400018013110000042080700000008008030010020024000003003204a540008411630030000400042002010510008420065000012004400000020040020120810050242000055400141000000903114009000000008000004090001000300580a000000030008f000040402a150000000300000000000281800002000000b710011000020420000210100e2001081000122228058800000001001300085000010069600020002008084000003200020a002000000208982240108000000008002c019000010040800088000104000000a102400101c014004026202801000000202030010000020020000400008218100020100240070000004002189004000401800108080441104006208002008c01015028223000020928a20044000000800000000010001000001040006080180110814822004802a4c1002002140008d0200000100102414000220400000200a010000200020004000118000000000000c2400002024c01040400c080084200400160c486000100000050010009000800806100201400020080060008080100000080248016610012240802180780008000000031001040300018280000810a0c8400800c840401001904c003010000dc8980261000152220200020001000000002000380908241100300080024000000000883aa22000c0480156000400440000801000080584000004000304210031014141040008020880400140a0000008008010000444a80008202000840000520802002000024500004400000808004900240100000403000020603a08004200488000801c2002102012024400100000000000244000250001008800008004080300380a1108020018000040e01c000001200a002000000800812108090000400180000040206042000484004800230800400090120b10080022080010004206001008000540001120000400060000000014000c00200800000000100000010020020000000101460102800010040004880010000002101000001001251800825100010048001200110008040806000810000406a28011a000c402200200008000540040810009008a181002088000000006000005040800d102048212000420800040000210110008100408240401c90020988802009000044880020905000010000000e4100480002000100008002000080140000002400001218840000080000400205100800000440222280004021104011004c1020080008040064010002008000d02008984084200010010000084018000014001480000800080040252b8040008000c141000182000008182b004422200000bc10004820000820120000016032400802a8040044400020090000080245004880c00000240208082190000100188022610400008012280a0208091009912003006890002001004800044002040044028130010000003002040100800500430028c50400402000000200012600c2000018c3019000c0508280124440000040102b000e00400000080300a042500020800000100210a0044001440904000200204280000000020812c10002608a8811084820000000000000001202000002001206100004844008000984007000000004894600000409820000010088000e002001004400801c090424104004020010108000004000118000022040100848000000028008c208822c00100cc004000800400400000100020800b20021008000009440288000a0450100000000202232410a0000580100808400230000045440000401088b0084042122202296280620961144c0b280008020401648004003104000040200f8040002025046000000400100011104421000480200004001012041a200000000081040104200250001000884010080000106020200a0000149088000000020001360000000080000800008000000040005000080004020100401041801041000100d800000000c0000001300201860010400140013001800032200406000920401020040024300004400158024000000001803000010000010040120041000000409008404a1008588008000800011000200000400380120000120100c00208000100000812212000045210040102210000244020405006080817a8002800060800001000004004108000180031220000000000100811800802001800040004e1801088200200004400a00c8826431089011004800628d0804002030000000a40808010006400040020049090462020200014000000110020880000000410045201022209131888846000b000000201a080018d400020008004800080010220020120000119802000800402008160014a48c0201021644000004404400025400000801000188044010000003001860440100302a0000801100041900408000128124000a0c000814830480000000c204c02400840002001000340c80121200c4001000c700080000a002104008a444100200000200812002500440000048000020000039040402040000400120800c620001214c00000200000014014844011001000004000606c080400a00008000550098081101050000800000809000000000000140080020880041233404000484a0081000041000008400c0a0010002090000400000202a00000c0008122284001000400040014c81421060100800024210000003000880400000400000a200100800000020400080804204800000000028020148c0028082a0008080a00053300064002020000001002520900200a0051401108100a44c12700082008001800000080528000802000104080008900080480201012000021800004411b0200020000048400000c8000c4080c52148440020403100900400040120020002044800600010c812000008cc0060010040000400200001090005006c9101400000670000031040200400009210c000228012c800260000007000004484201018040000030023480840008040000814021009d000100023001004000100040020000244001001006000100220021890401181403480000000a0000c0000020461008200508000806a082008100024e022c000340408005d026000000000005803000012004004408a80020012a092040088020000100002c030000008006c1042080020008000004004811000000002010000118001482000400008005200000040820a200600040000840200120911000008022812000000088101608a7000000018100000402000021008c820440000450000100840000cc00230001200043000813281000090100201400040018898000000800c800200c20009a0200080000900880202040003011000448010408180000001100004000004020200040840800000204080004400000002064022000184440c00040000040004280100000038010084001000005400d180002408000000400440900000080104004700210840082a000816800042008100010600108000440000a0400000400000210025440010006002201000053000102a90000068810040004800207a48200810000808a6002c20000004400020800802082202256020018000002481a00644500000b084880001800201a00000160088a3002400828042088004023004411254000288040084500141100480020040000010420200010020100080008000400554229900480160310001000408202800800d0002013202204c02240400399100210128009004200c230138408000001009204100e22a00000000042100480504040223021400514200600000080441010600508048801081004400110001300884044008000142408202080000c4010601100000024803006002800000a00000000100001000080208240101004001080802000214410600010004801005000204000100200180a80000020210400084400019001280042010800b4000d100224000200040c0800c000c00006001100c03102090082108821440004040002a80c2401220800804008111410208181840000000010404010024019288000000090058a4020860001040008404600000006040000400082241000000032c0000200000842061060811c888002015000007000003600824001401002100408201b0041000144263061114000000160001a042062307010008000019220804008004001d08004024021826442c0440404080804244002010000200040000800c000400000120820800000088012000801000081c200000a000000020814308404008810450320420400000103000461429028000042200304000000880208080050520000140000200480004040040880201000000081118044885000200580140950000004020000000008000000000003810850c02440004222068000918010c4000112502000042140024d80009044808104084011450084069480004003080008200800021000404c2020040a841007028080408200441033010420814304000000800011010408106203210280000c00222000200000001958008001000000104800041104102802004000001050d030008002142000104408000c1006002481000000820a01824a82018442110040000120438800e494044880802002020cc0000098040040008011242001010000808c0604010000c08021810802000130300000208600002100081000041450084200000305d040444142a4a3004400442210200040000084080022280004000000c000a22440488102040001184000050100800200811000039000102001040520c2020004200500e00c01005820ac000104000488000001810000000500002020004020003110008002810060000484412040004900208c18001800010088000000480300100000008000023009000008c00242220840402120004c080440220010004305030098003200000341101210080028018134008120012805909000003204000208000008020808070101104000000401221070220000041404200013200200c240020010004808040100000001088010000000044020082000100a040005300a01802500000002260000410400c01020001040003400000301280041010981040800186000002042004200008000000140008000080100000000811600700000600840081000180028400410424c00003000a0058000000000000022808102810060000008888241110000000ac800004008088000005820480000400002108004409408884000001003000041030204200000800043000108000400000411000002400400021000408000808880001004080010000a00890001a008000042001800cc40801000004002000100010c2000010c800080148420001000100400000080008640010189016800080001800010100900000004025090241212010060605000080246050488400204050080090040000200800408800040900049002010104009108421200000140180200010008000020200805200000100a9040240000404004800600901c200005085802200800006200100000120800210060004000000000210000002062000d00222088802401502c8300000208818040001400400b10010c0001005280008006018050400020058002080200110010011000002200100200090009822604800842000008000001001801000081020800000010200242100001000022200a8000020002000008000800080000e001080000024081004500000488240010400410040c0020089080042040001200004401001000200441300180008000000011004410040400204c402006828100200000000002004000140208408882c801011040800001200004000400040802080800800080044026421e20a000e00020050207c271200120014400200000008080460200001001800200c44a008060201a2400000008000600004400020208102000204804022880408010008520201800502100c002d221000400008600000000102228001000000004008400000000400000008820200021080040220010084000c004200041400002203082080044280600000c22031300080010010008800000810001300100002000108001000002000050080800400092000a00020000000048800200009100c00204100100226000001080000040000008000820444460040148104080010000000c20000800080002000218200124001001400c00000008000c0042100c0820000401000081000004220004000400043088000208000000038901080001082000200202000c10000020000000080000000001e000008010009802010002200010280400820200000042010007200000400404020800004000010082010411008001002012208184440000804100001a420042080000488008019000400200000180200040000d000610010000000002801008005a00114003080008480007404004000004000001000c440222001100004400088500ca0040004288100000020080200804200000101001400012000180001060008123000a0a089100800000012800010c0000000900102000002110008002400000000002a0a3000800408410208a1800840008109200002600000a04000002000890404001020012200010004220000c0004001004001804822000114c46000200210008100008001012000085000400ac022005100000800201a004004410c8200000001400110081020000102000000180428001600062008000008108420000c00100000600902080005040060428800000c010100002110a0080c218a1060800104001020622001120810244680090098000021000038004810000800008000000100100104000500204a000000004002000a43100800000000100800000a20020000000036510409010c404005000000090004010004002000002001800004410010800000020062130080000000000400200800440101268128208200009400010058000809001000881400272498000020d068001040110821100410008400402202000480001010000000008382082108000110101a00c002412a1000080002008000000040cc10001008400000409324081028180a00888134000400a00424a1000112044008010822021c204802480800c0480200800070102004812000100904a204408008400000002005000600900009021080000040030090200b304800112080930804000002004112502012000008040c0200000c024300100010400040040000008000621100000000620006008040000430a1a000002480442602100800008010840250101210002800400100801000000480100000080470d0000090b044004080200420410000011808002018204108c800000009803001a000c1902088200109800480020000400120600200280800050002008001008004c01a208002024000008846000101200500400020800045400089010284020408920600802000004000004908002403600816240400000000420210108040a0020008801000401100080081200000400400020042a0080048802020084004402400914010400441020100202018020008000c0384000400000206001400800001482000910600042151802081008112003148080400100500000040040b00000002000201a810000802881002006a00809000e20842c00040488240f00008800845000000102201804008009000800844004800000000000100060400120b00000141409001208800400102208200400100020404001004102084250400000a8040240042408300884001000045008000022120c0000400100000400220060082444008000000009801000000083002000128020006001804000000002001200f200040400320804208048004108010000040000002c00000000180400d082000f902102200282010c00640840008002000512001c00000406e88000002080000220008000210001c400004403004108000601c1000414260010020401802000008800200050000030c414a8000409000004000008800840080100000248000242010843000044004000800c21800cb88680021158128000020200100010000084a000080400a4740012098010811000081848002000000000000002120100000200690c08a208518814840200081601000040400048720000100021082088080400300882000001000042000122000c110080200828000080800a8010040824082014280a04408020100004090080020090000200060051060022020100040d000600200080e0018008080000402c4042100000000010408200030000000c20000000020028443020002002040800c0020100400100100000040c000000002090829000020300e204080000182480000000000041102025019c08a080015008004408a8100000008602000005008004402000002000100030000628900200102201800401002980904400100020024020240403004000000002004200041060500000000000010848000081081040088200120800000040082000266010202020000002101080050000048020088901e00000380020481000122010001244000008800010008a0100000002024010044820c002008401840100000402000410208000000026010010204806010644840780001000000000810020000800000080108c000c00080040500400000000000000004040800000000000d14504004120008590400818200802002002080000200040100000008000800026110048502600002000080000500008000000022982080100800010a100a06000300500400020020000084000008000400000605205040000640020100a88020005040004400200008c108804402000408060200602108a0880051000100292000100080060040040004500000008101080c0624003041068001d010000400000014010b04000a0801006002a220922c0a004000142001800800022000000004020010401802000408000100200100170005000006014010404a00400280101022040106200000010005001880000000200180300040800200440000224000502c000010000c01a810000000000800006a801040147001000004c00401000004442882124209c00020440e000020000204140c042800500400404010860111000180097000008119a00250000800444141300002298210400801089006082208000030010a00544004040200016001000401000244000200200080000000020a900c0000141021204002040000080808000800010058800401001c04800000300400420030106082004400000c1008001102010010008405c28000004000000320000050200030002049002080700000400000002000400042000028008002038843000940004610090040000000100404102001020500090002101880104210110030200802200000008080002021008c0203492000810200000200000040000000034004020402300087100003201880400000800005004085010100800400421000000022000220000008101080100009942000050018800c0004000108000040000040000000108002000000031060004c400800240022400000205008a000000010810210151200012881000401000601500082024048124070020010004800410000000800210a4028200104000202180008001141914440022018000882003002440084004040200000001010010200000206600000c100008800800000000020042412002034000000041202010a28008040400080022881008401004000004400a200041001000200824d0002410110009040201014080608008210810000008000412201800000400000000000130224000c4200008004108a00a0100808244010020c00000000a00010004020011a0004100400a040810000840030188268000204c0000848008020085100004110000000000009040008800010c400000c00040430000000062000008020030450011800c8020010008000003880102000080500000209800800008113001028082000c4402220002002208012400008000d000202a006014880090209020200440050000000000000100000204c00063811181004008194004024421003216900800000800020040802220481180080408002804409801080000841520410001000214002a0851200010000c01054009000808009e0221288008220200a00040411008000280a000210040980809010012080044100102100000004000400c04a0010001018800100001280e048824008000c000122402610922810002080000008d800182000114000020000008000000100000c02220800510002240010010a1800013804100010000020010000400003280400000228130010048080000103084400400003340060400220028300608060408050401008400100c9020010008088004413420010000380001202040006800040040a00022000102040000400000000002040004211500003200c100000000a40a00000080200080000042000100201000002000c00ca04a40281001910248810005008008100000208800810048044e000281000124400c010008400280020040580450020004802009002418809000e0000c008000020101020001444080208800600c802002200910060421040084006120000020040420040009840100058000010000062004008284c05200020004000804004450004800010010040002106000100019c0810008000608240008800c2008020000219000000000000008058110510000411000014804112004509242a1080400009000000400010000082040210400000260022400000000031420000080200c1010200d02008300000820200000000062c20000001001c1000600010c40000001000000101008208000c80010022104022202814018100a0108280200250004c0081800800040200010090804002408000080c102000404000800102104116200000109010014120001064002000000000c0044008800108000801100080048040204200040420000803981400a0020138002041001011004840200000d0049010010000214004020000008008000048000080020000001200b248b08014000e00c01a01020002000304110011000c5000046100580031082010000400401008100281000c0010040000000c8081128240000080800080004042400c0030008000c01924000010100b028c128400100028400ce004c2020000800104002080044ca0000014000200040100100080e60e0004100082040829003400802401000380008208004c08059000005800000c00b000200301026020220c813000021081824040500400840000060801000d00004100302100400410480000008000010100800000880d041005402400e04106280024301080003000008008e10000a0240c34080004000081250e40000248080240000000408001010002c09000018000200020802241146180002819800400000c005000004100e0240040212900000040000224400800008400082100000288002004003420c000010225923100007001500000000001008000060020000c000040011800000000004000000040000c08000010008000001000004000000000c00154045200102112010000c82500880002080080200060500000020109000008200000010200440008044300000000581020c02000001801200004000000010040080044112144000000800041440000060400104808820202020000c00c030a180000088020000000005500800800860008000008480400008400a10d048421007040102000000000002001000880009002004408200060001a2020000000030009820009040b034070084001800820100040000281402000000000213c0200200180028040018c0008008200200040425400005010004000408000001802630000010000020810000002012068002100010010000010001048090008204808600000020040000100004001041200008a00042100000030088210000008100003106a00018000010008006800300201180c110004010ac028004180008a08440054480400801022112001009200802100104040100000000000040000004000a20000040100c210000401820100000280800000020002204840000001141900400601008c000118040a6088000204000320c0002020020000000a0000200000010020828001000800010200110504000c0001a0a224200500040000001800008000120000012400c054400000408004410024050004002000010000000000c00004034a000428802a024100000005480804000900c0000000080002404840100e100040010000000000846000106400000c0000000008014200000500020004800000260a203600008a04800001c00600000040214800042040400806900000404080d2088321110000800642010120c100020804100148008010000004001000000846000004049200410400290081004280002000040040200800000910840802000020203013049000086400000200010102010181180006038008800800021181208200000088220820000180088888404110048c1000200000010008820201800800800090105009008000028400004006220300000f144400110000000220284102008000000800440020802040080f8400000020816200010400084000420002000048044f0000080640807100020000022230800008804003810800800420102002082100083008201d548400110800100081041100c8000020808c00000001800400420008202004800000080818400080142101000c0020011008900004082000100040010050000022804031018011080c4004002000200002000c84802080900000900000008200080c2013200000400300001000104264a6000000504008000018405000002000200c0e000a042400028003820480112000060185000000200002849000000000200000200000000025084000000000000411000804a000a301001008012020600d0400201000808040900402001100081c400800102000031020004080300000000080808b8000001000810082803002a120400000009454401000000045000100100002010008002c0000080106018001200020c02002102002080000010041494800010004108200000c000002000314c0000000040828044000008000504402281000680040046001002814230541001d2648210010000080021090080010200c81010120243890008004400110020208cc42020c04444a451010100841820b88000c08400403001422448085c00310610800302020d005400100061000400041210004100040000444080200e000009124008040010020100620113000000004913482000800202351101000002401020043008104000080001000108810180000600000000020803000b000000882800015100801c8000040004001000008c04004008002584400020190001a000128400000020020000000060088000800040000070000400825010410000002000008900080280610020210001001014000006000216e00b0006924000e04c126008019420b0002200402045000000001808888011000020c01040040000102020050200a0051000284410405004000831006904000010000400400020892000012100200c408a00c110000000000810080804040241000004480b04001080060000402000004c000901008004c8000040110c08000012182002000000a8000844000024000908800001400005020e00201088016022020200002684400100008082e002200000022210020100000082000090c012000010018400406c160820040041082000000021020000200800000101200800000804001080000c401000000407a20030008200000001401084208000004061090264012080080080001408830001800001800084480188018000000804000000425302e0002800000070010000c24c0000118010610000081041402000200114010360100202120030001018c00a002104010000c31400908000800000300010000200a860004008805800000208002800210b844420400000000001000120110040230404008000106c9020200040c010140000001000002000100020001020000a0060a03000800142085101000000200310000100100801000200400072201900480001308000010800020002101402882000904000880000000089200019a0001414000000708041400000010021002000000204210200141000010280020010200000021c800c084004888208000200181260a00008042070000005004004008008004c0020c40040302000405000801220020204000000300000401444004080004004080400a00400062000101025122020008801041000080004800308010042008045020402102044201000820000062000d0600000020000800000c000040004080a0060c10000080000000000800000020b0000400a810004004021641008040082000010000020001010000204000200500c204800800c0101020200b00008804048800001102c00012108000400210462900008000414140014880040aa8050808005208000400000930110090000200250108041046008800308800800000800400001810092088031408f006c042000210005000001860000000000000104200c2804113058048202213a00a02440080004000008000009000108020493680900000040025998044800027a90200002010040000840040020008044001006400040002004000a0004202010080040000010401903082000001084484008212800000800101108180214000010c010480069021888004000000230800002020088040209260000830003001010001008402010100001000080401000510144200354000000100448840000202100038a000021080010002002022020008000028000000000022080014228120410000490040081080150044820000820044642100410838a82841150000000203200004001838c05001049000508800200402080062000144019022118008002000020003000000010008048200120002001900c081002000902400009018410020010000011001020810400240203010100000400000011080840001000008000000120000820000014348404440000001c009410001104800004001001000004420000882000000004019800830000080048040000300320004820120209080006201100600000400000000044000a0008088420004000880008800000100802004000004000200400000800008044001003844000300004808000020009101008022082100086800008204300000c3004000008c0062048000090004010a30000040004201001400200210720000800403010400000c010018580000001600000001114002010804060020110800264001008000044040021013009204000008000124e108000842002002000200000260100309040267008002a00009001400b00000c0000308009c01400000440808100200008848010100090046001180220200a000008404c8004040410a1100080000141014c20240020200804105400200814000010051000400002012020c001000200000101200000181800080000000400000a20002404098080112401383c400222802401080040100504010504000010000900201001800021000000108000004100000001a408004000000880140101002004200180a02010a5002008800400a0060014140404000011080040140e10010210010020001040c84000080004000a01a04280028121000008900000081001020080008010008408240820009804601004408800100323513810000000112101204000200041800002000060040200020020010408004002008104000002800800082004110008044004000020244202208000880140a0405000000080108040200024026200000e000520008101200c00401a400000000000020100c101004308000008024480140008004100028004010020041000808802110300081000008404c40042005008000010000290100400000492400408004100217100019200320a80008842000c1a1000822002000004002000031000800011180002008000010a04080824410400800000410228000019840000000008800001000a22042100200a8044000800108080108200120011202000802000806000480200a600c02011000c01400001024000810000000401004800000400000000000020028120446001008220000020e0000480000402000000800022000000008280000890044a02082010001004002200002400002000010200004000802a02890001100004000200004800a48000001205800000000000404020404100005209601000009020009242801240000000040000000e00080104101010800001c80800180000700c10084100000201a040084041002080000110000202141032100044200820421000001000881004000000180040000241100400105085902849800090040000002000228030118000000001001b000c00008080004000400005010004c220100088002040200000008c00001000040000003000c081204400040800c00802002010086106014222001d2088004010800800000000840140000101004011a0000200000300220001881401464200001000002012201280220001208000008122085002010027a08381808600401048000080304000885000000429008000380481001100150000020000000602200800002880040301022004008002410000800014900a0050210008c00000064002050b1104943800108080020410021800020080120008400000100080863000043800000008201000000001040104001100c00b00401100801040820100088200310420842804084080000010200000000000000082200104402006000160000000650012002010002803c400000900081001000020310008480406080048008002030208004400410000080490208010000800020010200120500080600800001004000102010004018100008400442041040040210200040000000040c0200000600030002104088000000800000200000420080060040000124066010040000081002000000091600242c16000201600010060000320202104088420810008810544001901000008400054800c0082000040200c22400020300804280310088014000002011002800000000200100000220001040008402208040001001000000000500200014022a00010000008010000418100410232000080210004802409000a64002048000880610340008010040002001000000000008000000080012002011000030004e00104000200000000400250000004442000700100001803030214880000204002000188509090c800023020026002004a4268000060c010000020451004000002080024411040008800c912010a0200002200840085800008010490110c084210807440084376000484200410609008140002001000780400150042000000006200180004410104220a4000104001004800000400100420400290800080000000880880200000700100414044200820400002012280000000012000015800200000200001040100acc04000200021000000000040000808000210a020060006081300b1484020038001000010000000200002100000108420000004088008022020001340540040000104800045010080100882004019a0040000020104000000080450c4008000000409200c0290010005152020c0004000040040230004009128000115241220040021608884060200081008400000060848002000000000c114005210220008000004000080401001a02080c20000800804200401000000008800005000008000220000000882400004004002000220000044c040000008025001000000008800040208800008200000008000000000a0009080008010000008014446110208d8004010000000104602003000820100020000460008018180000000010800080090e8002000404000420400000890200090000808000000008010020801000000a4d001400000080040010080000000200308c0418000801000000802003000088880000562000008820028000040402400480028c002800001480000481010082020c0000002984002081040000020070a224812000822009001800002625008000008440100540800029c200030220012028022000940080000000800410000003000044204010000002220801020000408505010440000001800000002002200000004090040494050018800100000008041001100a0042800000800002402200000000201001000181006100000001434000080380080200000000150200808000000400080000008080601240080000003140001040880440101808080010320218180020000001001000400200000500062230010420200024600000000000080860083040000018008000042000000008002200200910842068000004000010240102000020400804002020420010000400080200541080110c0184010000080080408420940004000000558100800000008084002000001000501008101200010c50002000008010020900401204100040480090010012200002086104824000114108800608104120006000030009000401002000b80400300481130840644000000001404002000000000080400090010004000000001810000140184000600000002000000000170000004400a000112404412601860000490020000008a685020120010000100200005000008000000858200020c80020405800081401801000041100100a0201000080058010004000008301000a004890002024900080080020002c390010020000808800040800124414210050004018800191a080000000810008002020002010004080020e0000081004002280800480000002480009008000001000a420822004010e4040000000048041041001000004008100010a0000006800015410000703200140864100088000000810001000c844021002001000201800000a000c102404001200000281880090020104204000020802005000000000200b400200040480000c010164040802100001030110268308023c04c0081020224012088044000001008000d03c000804400008009000010240190090020000800820a4088000010860002000000000408000010008c10000880021100408012105210441180400804840100e8000002100000a0020c0804000410000a0280000008402480a010100010063800000180000048000000040000140200089010830c00008824ac90c112010000001d22000000000000200830048040008400005404020210c0020448084008000021040000000000060000200120220000404002082000200804690040200c800000100221000100040200008014400102110044020000210001020001142034a84004a900400004000800000000040080032880444020500008202108400480a000104600800000404d880002800040180000080018040220003800860081001800448110200100080022214000118000003003200140700088108400804020010040800c400180300200408410a0108012004020040400001040104000581010408040000200009000022188200208c1224002008000a0c0400010040800200d2000060404000100203100030100100000039041800040000084100001a000000000002c01002200104c1030482000000020281208a240004000440000c40900011180088400008002400020000060000c018900150300a02242000040040048039000810000480001c2008000406000040040005044090a2240830000000000100800420020000c400c900008004601020000048100804080800000112040800400000001700100004082051902050490414102000042002814410000800110200024140004820000280010001020120481000008100000002800422800301000200300000900124b040510408045007100144010400100c00202000040280004025c000010200004000028002002080000400810010210000401140000111200804000e2004000280030001004020a4220000220029004000000001200a0880000000020008044c0900200104002404011002410002c20828080c22a0924012008104400300005000800340001402010003420800806200080080080001010010100000000000028000000019000082000402008090200000408840000a824008000000002200000410800d1081000600800221800008004200420018200000980148000a0004404052844006000208022401110000800000200490204800010010400006000092100010608100020002081002009284810408211a0484206000001100000800200110580208640030040034004000401322a82001c1000210208008000e01108040b00000000000208a084410000469048802020009249004400200408800211800280000028022008880202400f00104200458080010000220002040004000010208e00880100001200000010000010004400400180100000020700e8240000442508800040c40004a410080022102120000000019607081800081100001a080110000264400260a048050000060020280828000000001063480080000101510001200001001800140000034020120200008cc00000204000082600004800480c02000100000000001200000800400018580096018a00010000600001041000180000001030020049030004100106100200500882411042023002404184201284c1020300230008020008081004081400081400001082000008080044002000201000c0020010014040020001001800182404008004250001830408007800002900000c10200201008900002004011604010128280084008000380000200c40015404922090000400000c002002004020800400080a0002010000000120c003a02200002420408020c00404227110200020000c6003380084100000050000000020224100c00208800124080030040008001104008844800c004008c08000c0008800800024002000a00c080080008000002891013c8200600000810000804010400101010300000008650004000a490000d4800110500c0420040402040004000b0000010000012010002020804040088003004010020000800112004000010a6224800040000000000000802cc1004980010000200001000402000002200042004201a00800000100b0040011000e812000402000a810204c4400020881000000102110010c00a104000000804400000100002004000008008010012880804000a84c14202010041820010804018008092200000001101020080000180c88048044100003000120012a80220400400102c6000448005002d8000100008000160c1000c0c081082002900000104040008400000880820000002208042200000502000c030000500980000580108790520800110401040091208200004906000000481001004081040240000000000001000108000400422064082401800302000008400200000000460100040000010031000e0400002120350081060a001260180000080021010002201040820010600208111500200a000000c00001804002080001100591001801000040040152448000049080080820236004100000001120850800000521092000000200400200880401020040010011b200040038800000000840004200300a00260040040980000004001000009d234100048200804000300004000030a983300080a00400028011040030049100400003200020400080100000000440024810880104801008008000018020001060b00000010a840005020080200211042080300500024860032020060801005020000510020160080120000c824800004192008014000a00c0900100120088830c820701814000000002b0c40000902090002012008010000010101a024021100e0200c00422100640800004084040102000811000000011000000008000012c991000800084025040142410102010400401004180048060802100000060000000008100180000009202a33802080048400019210f912004021208e10200208080182000004408010800001040000280900000014010000100000080800806c0000281082008008000c01801000000150000000a281100100000111228000801200000804000240000800000000120000050004a002010000004000001010028100101000800208046000185040101001000e1200048302088000420100dc000000000050280021028002a080000400a044801200003508224404058850024200c04010000020800812000040000403019420c080000002000c200041020001142100180080040000200850020080000008000800204100071040000008418000003000002000000000000800090040052445a800143012818008810408000010c00480000000400008c0000002c202005220008012400000100420002022508004000002440001180040908088a080000116110018820200808204022000010200100411812001048000820400000803006180104080000111000442224810489081012c20200c20000a000020450080000080082018000230000000002000000000000b00120400000408026021008080000040220080010080180000000024000c0000308008100401880000010080000008000800100022124182000000800011400880880103009582408120000404004804d00000102609490001104600104088200008000409000801001000580200000120221060000205001204720000410000004000004014000210830000085120002484000200e000800004001801040050800289100880001c00c010020c1080000084000008418820041004020208c0000800002080000a000200a290001210050020400101a200061003000104008114c008000002408100400020002a04000000004008001800c801011800401006040800214108261000001001100000001280c003600004e020220a02821840040000080846a0001001100004208401901900020038020047008024080410c000821209010000002a840000003080088c0080448000000000a016000010000024400000010a0601a200c0807404086009000c000001701000002241040000000c0000400e4011800100000248000000012140bc0840220000000002108000004010001a040101c004132208a0005280584080401030001002048140090240284100001020090028300200800810c00020100000800020240118248101018040040021c400021088102c81000001000090008a0004800824080110107048120000098000028000004600014000180010040220140440038080004000200a822040001111402508880110a001204d0302066000512044400419501c00a800610000b000001003800028600300040c004280000000000094040086086a000300100408440400420088a42040080290000808808030000181802001081000202210010008406804900558200100000000100800200028104800002010008000304010c01401c08012001004080006010062002804003014004000000020100000800014101008820c00344c0040000308000800001020801041800090004010060048800500040000000240100420040920280c0004000001a082c008004008004002440180204402408002200003000184080001000202401808400400140160400400101001021420802a00004800900b10018100846402002000802401410a02080000000004160040000000110000000000010420032221c8248480000010c0182404b0001000006000341900012000048000001040401000800180780a40010091040001910000000011310000100202144800040000861900106004010d00008418040a200000a600002050b020008425c00420400240880080860840010001200080000108400c81080010080ca00000142000400010108010100806110200304800000010080002240c00004200000000000100c10680000000000000212000004480060808200001002800c829900060c0300102034010001940080888081420848420000808008040c0040000000810226400008502000000410d002c000300310000800001000082002000003800000000844084620120600000850800085c000800040100010000444020012084002000901020c08609210080080122400004108000003840800140000020028691062010044041080010000110400003004802000061280000808004c0201090008095020818024c000000042004020000120410000400004040140012a800000001200400010082406002000000000b0000002000906281000a200002902200401028083200008000081000000000045081b0000008009800282102820002560101000c280589000020000000040094400000001002200000108840010c381004114004210204862004202140900080120200000480802080000490004000000023248000010002040400000920005000090404001408c00001000400400408204008000240000008000804020010002018001841000080009192008303804000000200000408000021040020431000190100002108010000005021000009800000c10000044881002004600012000000040722400200040000200308000081010002081246100020000080000082906080000400008400004048400094001000001104200000041006080000008100c0980090202000020081040003004082000051000950400080040012040002818000008880282200c0000010050002344000000000008140000040011090aa823001102041200010000010040800082003840003441800000a00668020028206001132802220c01008600040044204180a800a440011024000260220080184c80206018000211000420400010040200a000c80089030008000481220003000008042910020a024400a0000900000130006020023802010100800200820000000052000040040005250808021a0240a408208080000190000801048000080000808400200000c00620a00001001204904111014a80040004110980100404040408000081003104080210708004402020021000408100400120800600000200000001418104004040866000000408380208200008000049100000600010400001080180308100008100000a4080080021000010220020046002803042004a000400204680a024000040000105c800504a000000603080c138041800001808510108000808080054042208008060018008802a0c001821100241026008000240020001907000800408a00400000000ba11820040020080600210120403800802a0a4000000066221611100a200000c01104c000201800840040240d0060023420050008100088005210030014820001080004004012208000040080220100605002118c10048004040000010300208820430002003024804000408002a00001080000000001004000200000000084000148100400700900281080001800009004c020080810008800440021600c00180100880045022000812004004002024488d00800020000090020010000002001402000800c90624200a000400202210000020000000500244a100044025000840c40800ca88081010101901080200808500020000c00000008088410010100080120110000080004210028400808810001100c408300218604010000068800800226000008002000082811ab048000420800219022083000a0004a000000100c0a0014200520091a260001162080224802008000004802400080004000010100408040403009001400c006108002a000000080000400220080a04000080020214454000000020000102a02a5008003004000519804000c0a0800000880440a040600000080200100114400022408000031000018044110000100800010100002140002010400001040002182080040200400020010000040012009204c00400041000c00000030145400044010018805c82002119000890060200002c400240010100002020000619000401148040002102440000a08064004020089404008a020312040004488020480000000100188002000220010008842800b1001048a0083205d200000102021810410000000092098004000800000802400000000f001000000002000000000000040007280001000000000302800550320049108004000001041800802084000901005a302a101302100201002041c20062a440900000300028092800020001000800100418101008404808400000080080024010000404440020200c060016201002049812608120010021004000100004420660000000010000002008000000022c4822021100090000010024082040100a00000000000240a800050a030001620000008040004120140c0c015800000803082110000420408440800002000020424080801000801c0011028c124100008418007000420000010001100c106411d0060000048100010060028425009240000100128400004000000480022011080000000c9026002010009220801000a0004010020410000012002a81900018a001301202a0000208010008c0000060090402044000800408000000000000080000010d14080304008010000040a902214104004101020800152002000b000102204020200800400000001800080000419140800020090104002000030009021d0404c0000800004000000000880004080400068000000041000001030000020082140500100010004813008010000004000004008241004800a0020010c080000028000000004080040c0000804800083042028b001010000000008000801002001000009000000340010000900040108020800001101020002000002400000440400400080112000001000214028a000118647c4022000000800040020c000080005040001b00008900d01920800428001004510008228230c000000208002008080088e021004040000004180800c0ca00022000218046000408301000082100194050481018008101000012000001200200409020901004031018050000005218503902080000002040000b000400108040401040080046828080000600100042880840025200000000025000ca40800060024084901000114800130030200000100012008100400000200800048304400100000020002200000002001201041008800420040007000842000000800001d04005000080008490208890000160048080000001080201088000020010880094041018038800802001082c0020848002500040b000010011200420048101c088004701240ce00002002400061288100100018010042000100080420000000820c0000484005208100041a01040022508220108208809843440004082200c00100002a2002000100c44a0020082000034204001841c00840001001010050300080818440002281000000000400800210001100502100400300001409c02003912300000041020010000241020000200003000400080400064000004000004810040800200100b00800000084400400081040202080000000131800c00081024100000008080011d6008300210428050080041000082a4080a10000820218200006442240028880a81026041004418202000002000000000804100000012091081100180002044050040010020800201100240100020000040024080101808800a100008000464c00501820080080200000202002020001800c001002008084380412c0021020204002104008080009104008000080204000400a00010a06843830090100100004400081030080080000400800800c016019800004082000400942000000000000020000000099004c8120800210088820408000900249801d001000401002000004708a24010044000022000089000001c01000010000000400a0460018c00100280000068002c0100008302200d0000000010c00400a0000000048014010040400200010000002000100030018444004001041004136c04001901002080140028444024000000000002420002000400800100000840401009801008102000824020100004200800068201000401000800040101480404281800260088400000208008020a020000418400242400080c100800000104000034208000010000001000b0a688200a2908080206200001a00a400208010002a0201b100000040010020008002812104801204002080b0300400440300000020840002001200482000008000420200881088108046000000184060080446010088100029800c0a04080100400808420000080004008c83c002000144601680000004040218000000100030220008c00200005400a802000208110c0001001082200100208001041860040000018040010270002000e82680300288801000128008000400002410200002010808080c82140100184410600850401000104420088000110910011002012003000005100400c1000184004000200010404006040008800420000200028008040020207088002608000400592001020000000403010000a0000c04010002c080140000400840000200000040404008d288200c0005302008008218c200080400140002010005000401241000c22c01100010052841000001004400000410100044220080800820000221202a46088912e00840c30060011020d02005004200801000800001004080200040100000000036009000200000280b207000008001000c90000580404041a400000100030028002000046014000010300a144408018041428080060080004100200009000404101000024000008020814020004202008800088000a00e44200040000009002434031c0000442200100208898044814000d002013004081815202200c0108091010620100502000000020002400008000105048000001100209106000208480004051020090048a2a02080a00009240030120010410c220030000811402888029000281210004020042100010000000042c40a0080440000028010404080002040021020202020000a6105500c11400a0108018004044010048205a20000280101a012220008004a6400412040004e800100018800d032608010001000800001100000010200040c400850400000880080001001088100000000010000120ac0403010260051000004804001001000040002060011040020004000040800400200000554510180000034021012480000082a8000000800800510000900400210401000442020000100040048430044400002802000100480410440020000106000002480000001080120900634008210404028010002080002000280802010000120103040020004200a0458440108084112001810010a204011c0080000500028001080010060202100002440100800840490160300302000a004020004000000800000002080028d01b000410400800000000001606010002000900400800800800800208800080800008020006008018a00118c00508400000020100c00020004000801425005000104221c406004000200c4000010000010e0001a10408004000500402000c0008300000088201222800204c00106309200080288070010000200010418008840282000080002100000000011424000008880004000080a00808000040045088a002aa201006001100081800044804000020000000013081080000e070024200020020411120160002880000500004432000001008800802050e022a00000080510240000110161206010010400041102140404000200000d0801800001a22130290080086921004000800001008022400000d800022a122089200101a024281080004040a00a04400c89050048222081000000001820200a0410015804918010421040013000c00108068048040084980200200098c00401300004000800380110868a28021000001000a0200c10000012002010000080610140c0040044010800100004002000000500ea040000401002610e022010104400180401840681000002018000210c91008cc210140080100412020063c20400000010000c00020a1008008000022261008800200040102049042c100984084064002000980058000048004c0000010208020800040084080302004200001040004820801040002680000c404020100200a00e800000040000400202000000440200911022811c00100008028001041311182202004080204d02180c04124000500002000000044000010400884305000204080200222000123088400280108c08000440000901302482b401080008102000020001404920006004060000600840020101420100202028000010c48000840080000408049100010060200012080681000480081c000000001001000504400020b004000440814118009000090041000410100308000401000240000100000000008000406000000e004805080410081c000000248010420800000009466200000048028180000803040008300000104800870000200002480e01200000804060883401080840000240090422810050900540400100020c00600806011002080810098200c490830810444000404000010a040000000000000043000010840804004040000e1004100008008840251090400a810202440c0000940100040201042100a4004040042000022000008440401240000002100090220009820401000000004c800041007000080000000d4100088900000000091800021000200300380211410000000c0020000000054000000000008000401020904480440002108144000020000400002881000200d90220020000c496c240058a008a100284001408000432a0200000020022000080402400200000004000020090000014044000014c020208800449022000081800080003002108144030020000b40486c80220040a98408041149104410088010004001003800000440248020008001420004008108080200080000480260008060180044920000000801000c40810000104002008c4044090060100a0001102000200000e20021000000500000000008028208000902000241000060004420300000802201001000344000000001010070042008104008020c1800800044000250000040007240092207000401c00200c0418410005002000906000040082a0010090004800c1000130012005208088100102000c2226000120410004002b001009040000c00d60148314000240005820000004000101101420412021d040000004801884082308130200020402042001009088c20901200c310204108820d024400000800040180700000280000029310048906240160884f0000104210006100c0048b90c08020008811000400800000400208004054000840800090001100109002200288c8280008080002010200000a0908004000040280059422009010000330020800000024101012000220c00801080080101204a90c090084000008c810228020014400414007801004002a2000103008000108808000402c00001188300200208800000028f20102404000510400408c60001000202080204220000841082c220003800804902080800608000218141400021081082001900a044401210001000054128000200002018040002020102b0101008004011e00804020400009040801040cc00000100a01002d0019028a0044202804100088014808800000000301001000400100004020000090000401100020044802000100008014200006c0804408000e000000440200200000000061090405000001401a001221100420008000491103000c00010100008100a046100090064160004200002980201000204478020450000801000129000012000004081400c00108380e090104200310b1200104012344048010000000020080004000000010400c00008000001d803021900082244108000881202002400000000c0020090050000000014401002801000a000004c808048000800102080100010400a0001c04022131200100000208140100004004308000202402001100090100081228818000000104009000104010100000200280122030090c4001140000020000290000604004491001004001802200000c0180000201800000c008808800800e0000114020019011091608000000100008800061220010000800110018004080004a420502080483000480000200022000820064004009204004680000401810402020000284908010000002a100100000988844412200600042504064001088028008000208461000600880a002819100400240008000000240140028004200500004201000400408290188c880010000000c1021001000090000050260012024410008012400106001c00091000180140000400402200010000000000100a000020812200100000400000a020440140208000001000014060085000050244000080200000010440080012022108200a30200008c300d40400008e0002220210044004004010000800808018190000449004000008c044282002090c0011180bb2000044c528110c04229008010045000200028088000048100490080000000000000000c90204100000021019811000042222102241002000080a0009041202420000000d800010400c1000200014601208000049000840000808000000000a0200008002010044000420000100000004850004000044000021408004100000030000a0200010000800400240002100148002402000660c40800000100300509400100000024002200200020000210920000001040008060200011234000002210000000000008000ca004048080080000802861101404084006004004201040000800000040000120c0a04102010220800000a1110408488000001420880092060080040000200001000046801102101a04010224282040880080001008300461820029087002200040100488360300013041000200000008305109008c010000040022000100000030040009002222201180002808a0000e0002400032008202001006808044400840608040000240001000080020982020a010000020002001023413080208000008000800020006144413c818c0421160004081010320000040400020400000100002c00030c218002284000800040004800930009801800400002002100004010200000011010000000081014000c0000904040082141280041000020084c0010c0002040000480000080049000000002100001000010040a10180402100900000004011100985024800a080004285004010000c0124182202088004480200810004580008104082e2a00440020000601000100090070002018200302200080a401002040000800ac220a108100000c490614404084030070041000286080000000020092000000090e0400000088600200000290040868002000900100a1000140000020090000001802000a0210460016207d100400000008401200004003000000400003021121400000000000000004800000081180080020010650818025003000600200200004440000000288010061302408001020800400004882204118108000888050000148104098309b210004408a1040ec408591600098080200440913c1084260002404b040009010001400c8220008002800254e00860800000100b05020002101000030840000700100012a100110601004800140212004800320420128c3a020c00400002e080808100110022040800000646044001000500800000800c805001200000020ac0100110400040028181000104c0010540000044104088100000000002204802000000010000000008400000004000400120000020402000101060000108800000030400220882000400300830000002002808000002e0000002800000001ac800224000000000244014004004850002001040010002040000001a0000702800000e004240806c08000040040008024010110013420083221900040110060808000000001001080100502010300000000020080280822400808c0000090100222000008000400006084000210220c0016203108038124008200002004106284000c08000c001808c00340800015001000018200818c000410040100000000000a08028440120400000080020028022c00204000000080460206000000002402049800400a00000080010000004009880040000244b100880110499001410140000188100000204012000002080021080080a0050005801000080104108000040225980000040040018001884221801800044020000008004a000000800000124029001080040004000300420112000418100001080a0000000000000210110060800080542400000010200481000800001805204300409000060000008800082210240200200040b30044002184119021210c02002021100088000010000020a028200480000800000010900500080000001081022012208000404098000090a0000000002000000000000044000000000412800a0000020420000000040a81018200000001a04a000000000004880000111180180301182580a46400000098008888600000800d0088c00c10000421051040002000000200800400020002800008004c1800148104c0430000280000080200080d900200710003400441021100000000000000000000040000040088142840000008002081000218080428000000000044031800021004008c0180001006040000000000a0004108080000081400000182810001000c1a2e00c0800000464004280040804e02269000400040000404010060010001081806020200200100001100800008002002002000030c80008800000080000088400c800820028410000062000834404400508844680408020120000002008020000042000100028a400008000010001211a000000032402020000068200a0040000081204000000011050030200000000612008100400202010000400200010200088000003441001a20001020002000440021090e02100402095d8000008140018300810014081100004000018400004011c0040a000ca400040400040220810009008024900000200c400522003c12011000008104012000010a088400010012000006004000000200080a308000040c100008020000080040000204000e0000000008581020000480084041122004206a0200101304090020400010a011020220441804062006c040080002008204201000014024409200000000091004007000800020000040100900040400002080002a08a002a800800802080200401505408800a80700000000150009920440000c040802018082804014411008400000000800100040800002608100004010004400800c01000020008203116082c46444a1040240048438004189880000020021286040484020420600800005003140004240000800000a000281000c0224000648001004a22410100408020000020000407080081002000001400850c004100011801000020000010000044000080020040002281000400000020072001048202001000200801480000e400001c2140080864020c000510020a000010000848104901200a22602320001180000020000028a00002300100ca00020002049104000100400250000220004080001000032004022c001b818142000a140480004023c2a084004800040604200080200100220824020b1000460011000060100400a000000008240000004000004902610a1480c100c800100440a0284026809804000082050006000040312000809040001040005048081004b0040000020282408a0044110304800028000001802008080202100c002203000240118140001010210106220200300212200041b000802481100060100000070e000404000671100014040012210808000001000800000122020810c0020440091000002409800189100000006000400c000000202000900021002004800440120008200840823003c080024404088c00404a0020400088242002083008024000002000104240004669a0100581000158480014411401050010015200804000002239888490400005111042000010002000000201401c0020020080181303400000c009008040421c108820084011460020408020230000000000000102000004031100810c000522000b02100014800008008220821100ca000488350d110140000022040480104041004280020001200800c0019200011800291801000221100e0020440008404080000600c80020301080004004010d100000022100009800005000009904008300001001080204002000004420900800000c10001021128000c030000000060200800002004081206108000d10024a184400002000091940a080001300000400980104000008002092840810600000014000048000008008008012800842080042000108588610020012022641000000200d88b1000002040100080800210800000100800000c808010000002803000000000020008200181220c008000500000000000104082000134010010000823242041268800029000800280000100180042005080041100894265200301b8082880008a006002200000100c006001100020000c0820000202040e11600800080244000920000062900050800101200288100208024240012048048930200688060c800000006c004210009010900100140004012000200000840028400001000c0800100a00000200028010000024010100048400400440a00110061040080608100010100002001460a201022080941000104009240831481801000012001000140020c101288400000000000c88200102004010000880008a00000001040030401a080048060002001000084100c02001000804418480120000000000b620888400180024082000008605001010800440a200001400802000100104440001004000004001800a0000044102481004a00000200800c00049000080081004420000c2000080600214004040000103c00002100200100000480200000000000000100808c022090600800000080008a80000e102000100000402010800800000102000000010c0040002122044020281000000400140a9000007180010806804008400262c08060002100108000012208000c22c0000120004004000891200046000100100821088000800002011050000008000000200800800200024200424009004082004000000004448400400214081104000520002a094500010201000820003201100000001220810000140800002004090608000000080001020001000401224498800981201011384920400020080080000030480800000002080040800020030400008000001000826424003000300402200110009810a0800001800440018240040884000020010c410001018080000000402000b0000082000111044800400301040907100900110409424000081408210000100000080400010070091068020280804c00814829a2000000009004030004c0020208008b02022100800004805000000800300010054404004466010000901020000000c0011012013006424d210091140200c000816a0000000a000e00c0404802008811100012040020400001030604084004002041840400008241304400421000114000004809002000a4482000c808000380a2800009002004010c0000000200000414004604000a000c00c00101840080214020010000001830200004803022000000100838022000020601a0010080008000200000e0012001001200800400902a400068c4013000080c020024401008800004a042810144840002008c0040120000108006000000a01d200100200019060061440110000000488004000000081001a8008040020201002002002800020000000000000088002400100030290000800802009340008070648048802083000000010001820800002000100208004a00000088004408402118100840200000001002101002000802c08000080800840004110010004000040543020000000080602600c000830c006000300128c062601250044000000000000008c28000003040412204d000003002010184000024080540000008024090200000a01401324000240648002940060089008090040380c0a01002013806000084200010603000a2000000431c240000300460448c4012400000080024200002000008000e000010846001802000007620a8200000000682000b00120190000000010105040100000005101a18400420003440900184025000110048208000100420180410001a0408d0000000030180000022204000004001000802208880284200031010201800401000002004510060490080000000004004012008064264080000000080020080820000200001040920a200103009044402201000020002249980090a00400010c4120040010030130440002001000050002298a2408120000122000020400421000005000009100000004084000000120a0020020090d0620400001010c200000680880e80480000188402a22000080800900000000c0000404000008001000905c0800048004005100800404000200100005002310000042220082088208c00c002006002010c00410800086002000000400218010000009844090c451804201000080130102210a620688000080200800030000046100420340900100200080200020800010040002140440500232200405c42248840500804068810048048800920080000e204025040480801402110000081580008000000200044800540404709100000607050022088080206400000000c80043000010140204a0281b0004409c09198000001e0001c000200200000050081002004000222421201001400822264010000010000200000084a80120088000200010c000200814140200008044c0829400004090100000a000100240180810024400002c0000a4c2110248000108020002040190380000000004060800000080401000020008800060000088000002010010020000022000aa004020440800080100680300000000040020089208000000040004820580308008003000000d1800140140180010000100011000841000c8200c1200902100500e0000804000044404800421040000050c0220009000841000000080090004230000000c018000188000034102010409100418000000104001242108008400020000002043005800e101002080200400448010240080214040600c000c0818046400000400040400810260002000002220203200820820044200104080300000000010041800004007060103000000800000004000020042c008000008008802c08100102002080100080402a1002000404018c40010030881044104048c08048000000800040140001000000220006000000c4ac500408006001600281184800940144000094000000080020002004208840884604111010090000142000000800020004000440064000808400044890000000c2892400010004010004080002c820087402000000000700110301021044000000000000011408d00080102000800230521180012810000000008402502033000800844080000040117020010a16c0244c0002408c065003010c0080019000183006909103016100882080085060000110110008400804000004008002011000600500660054010080013105980000c002128300004000849000240e000000008800a44060660a000c100400808c014202e0000004004100200882000000402ac02041100803280200802000010881000802108080810806000410002102040124c1400a8000200940840040000002b80200b00000c2344024000419040004401001008202000020108440448001c0000400141021001008100050a050418004882208001402000c01004289334000a00040240843001000204400101c00400000822002004074102004003c00800400080000a014a0030248082000096008800000000000020c0020101200048222a00084082600100589010644803003802084002000000000000811100180020800004008e8100000308018839201240081284002001908004627201100044022550006088020c0350098008040922800300200802018800003200050000100000001001000840000000100c10041080000004200011020082200002240500a01000240020000880200000a0ce014000418020100d000816041080028400208004000060120084048012400005002184602a100170300208182801180020091008918000080085822708a10000a004010201002400080040800640100200900800404000002090202001200048cd085500401128410201140000040248000208006001080020300089200010080040048000000004044000240000002010040180080210100000a0000000100c4000800000049184400241030024211004010000800881010011180180020190090040000802000040488000209100421208020100008a020000084004020000008000008804200000000280e80a0140020210010809d0508140050000801200000001489208140a1800c808102091004800230400208001004250240010004081080a001300000081000280002000228c896004401000d445000009000a01020240080048202001100104100840a00062a400900000508c802001100141940402210010020013000458200e000100011000002410410282c0004418a800000000030008820880403010100002a210240040441c201091100080060200010808040210000002a000800000a840001100400100104000200041002a200000100048a200100046090040010500c0a00000081000004400040800002806000008000800443001004960104000000240060485000a0411060014800042046012c0007040001a000100800281000a2000000000140202040010031824c0000402000200c8004000000008000001004801040000204080000020000906a09814000308c410006b0200000000920002000004000402c0000488400020210800001300a004004800000400088000000023100a4204c0000084008008001021c88100082024900802440020a90010000000400080200241400004a1000190000002841040208300000008a1410808000002202c00000480060061404120008002011810483103200ac005100400001800805001200d40280490008060810020114110000820140134064842000112418210c2001c000001901088210810d00415050240230580410288006808201003044094124212000050006000020006000010000800020000102010001201019a00400401801c000020092884300180020040000020200091010000040401200011003001044084000030029000840002083080004880018020850084a60020010204c00200028000480088102280010210220010020108010100308400000000008444481008000000010000400c20482000000108400108020009804000100008004800008d040004820040040800002000002400000640221249040182346010001220062000001000080088210201010401100181044000108408400800000080900880605400040081040010000100305823200020000002085908090024110100000844000040088440020200c2080824000204000200400000010848800800410000006011005200180040230050080020022800006002201410010c010001000800802260010190210164002001000010200000088100448000208020018046096104041000008040000040120098006028020060000060000008a0100002000040480504008400400080400630d80401020005006400800043220080006040040880004404000302204900e000088008826103041a058404003101000880c00000090000020014090205004100210100800020210154143004080308000006013000028000000b200104400200020020400080008000200000201100800000440424000110004008200001008801008080400000410164080b000c120001c0004010008211600422001000080221400014004004c1204c880400921000100060000260506081000009900000804800280000040000040210800026001104100404410020400474001020100281000484013000a0040200c0102820c0020022000000044010088c00800441800150001104488000000a0808104506184080039400802400008202602280280000020c00000100000004102040040428800080d1800002400813204020400000000800020001a01000040a2000b200000000041080180000100018a0004023020140c40212c000404803201a000040202a40000290044810214000001d00081840200824430000201200860140000004c2001088140080000000001000400087040080000020000002810000010000188204000100821220000100042148870210019008c04801000007842800300000000004000094088100102000260002040000080008000400040000c0002198100042041420008900201201000800c00d023440800880000410000800000209008000801400200104600028a8090102000e010008000008021210900c40200100020020064c4008000110200000820020110000081000a026014082000000000020200048020000d8840000024008000482400010000080000100010000015c0028400000244100224882824826008a0084006009010000900001a01000000014128000022100000110a604620022900000800002000002008000080020c0000202011088c4044100000115025001200800480280001010020120000501004100200300a000000400008800000020300010048000092012010e26103000008204000204020400200211004088000000200005a8000001011000001881101000000000332680000024000220080000840400800802080182000500a4902000100880004180808801000000100000087011000008140c0000012500010a004003441020080300088140020070015884220029441008180a800808000002402000400a225c2000210805070830802408900680084409180000011011050a000401222080e6080620480000200100911008000800808204001000000008880220020004082218020402810040009010a00400008040108000042120880004004006000000020240404003060004002008000024100000000480700d00000441c24029000000006002000001800400400800083a060100a440005002010010540010000000308c0204411c10400060d1080100000111300000104108220105200a4c24180000405000910001a41040002000424400208000021c0090400069000002082120114010002042821c8e042405240188010448000000a40102302000014002021b000118490a1100090018010000e81a8400102800011041060001008000c80d88020a00410000000060000014906001000004043200080020080200160411101003100000108700060c4388048103001481c07101005000180500204020080020820840181009211801900e00401a000a00a2000042000023c062024080414000200000900000c48060809040940006400024000408008800c000080000460004081219800040038040001008803004000980118020810060000008100009800842000584048000c0000001009040d023002000200100580080000800000040a800001384000488018204090028002000102000cc02000002500d026143000002010081500904000020031010000020088200080040002400800001a402000048008001021088000000c80100084804000090001008044003002001800000004814000480011a420c100000c800888200c42000580044202040d0009807050881d28010420020218000008202101a00001020494000a800071000000a0c0041001500220a002208a8620064020000009000000200901000003120010008004008094018244043120080040440360200008004a00004408000c000000005420401018400c000802a020088101000c000c06a04601004100ea0ce32009820c8002420010401030001030000002500200190010040000080a8cc00000700402000008800048400008004018012c800081400804800801200002000011050000440106020011008080001000020921a88004488044002010881808802000800304034000020040104000020110004c000009004000090004c0080000004111409801c000002020000050401200400821042820140084880002429300000600900000090000230a0802043003009100c4c241264032188004008081048c040014000040802801000010000000008000002040000b4110060ae000204200404200e10a401200c000014c00060820040c02486c4530190864400680020400082040000080200008004000049000001000000100241c040400202280000008044000008008000000000400044002800022080004030019800800802080000108000010020410192004000010004000c33001080001620300028b00041000018014805680081380010000230060020021043320202408001020920800008500000008000881042001300101e0091041000803000001105cc0020100140893300080100000a220100008020400090081004c00000180b0080004400000800a000000004102c032000421a00080025880000aa08000180040000120080102022085c0010020480c2000004004967b04000808600b70490800c4800080708748900010181801224001d06408202000230904040210100040404000880408044000000200a0090000204000301002008010084c2000408000000021001000010000c000c0800040420000000088044001000000a004110201000080021020000c002040a2001001000e022000003c240142000044004200480880002480080100204001002401040100100000200080021360014013211110201004400928020c200c0000000902080220004009000900212c08100a0020040010080000400000508004060001080020000200205402000011000800100400002001460003000000000882400210040042000028010008008800010000101a04201110502200200488234020004008000000b000000000010c2000000080040210008001000042800204420200180060040029110000400300800200980800008000010100400000203004a01012004820460e110101080000420080000000000130090000000800000684800504000000080044c0088000c6048800094000402a0000090000000c4001300942200380120080c2202001200480500010084042040216000000200002619010240046040042018000a100010012001020081120001a0100106a8c40d012110021a00022044000b80004000100018006081808800200001a60c000a8401020c80000040005100008420001481040000180180800000004000402000802810081026300280040882080004000000060041001183080184440104408161008024049100084002080b040042e00002282002041108082020060231080000080200b00000010048110224c000000020c0002400108020000000042000008080000081080002800082480404008400800100e18005001300808024003c08880404060018014400220000800305100a0008020000c1040700100000101184030010004410008400000800281000400200010804080000001000980810000050902000020080000808a05008400010000001000000000200020000084020062400080800000201040000110024000000082459002090200403100004040480008080008004201000008000010000888cc2001000082010000108810800004004040000c0000804000408200500a812208460220001001100080129a0c400400000401026000000b0010048000004000801002000200890001000000d00008104408011001080080000200c044000308100401001080010004000098800002008c1108080040118104201088002e060002a00e0a0412080022c002100000040800c40011120001000401000089441c12081000042306000100010020031420080024002051494600110480b1420018000018a0928080200128104040001000808420000000004680200214148086044014030018010080400080100000000018000000903000902480020419e025016ec0810c0088a440120021098480431400000040200400780100022000080020020004c00100400801000024088244320002020108085000401040400200012000042440090008000000108835020002240800140500b4010029c40880004084190c04121090000042002884044d004200200004200400018408000020828000d28006024010002082421401200c000001218804020000020c0018804c110212842414400000180884248004000008008024880000c2000308b0003440003000180000220020d1100140022006100000000000009002240010010004602442000000800200b800b8100008000810000220110004a000020008400000800040004000084040a840800018020416810000802009000040000008202050048800000001000000081000004000054000098080602830a01000004000242408400a0002105004004200c011004082c010000000100004200005004008200080044880100083104806400000200820801000802005448200100008420401080205110400940084800000000808004304800e20000c1026007218400204611865002a4011001081002802000c8000450060400800828008040210001080090002080018104100108a0020600100014404002520022000000483000000010440b3580004480600420004482042302090011000007002000404440200010080c2085428040e000051100100400210c4490000004004080000000504900000804240110480004060802400020010c0a801000882060000100218000100402004000003400404110220018403188062001018304002880e00500082023000014000105080400a0a244086a2800000401007804024400200200011080001010106070402000048000880001110200091048860010c4000000081000010000200004020202018208a00104080818800002300040010040041030010848088210120c1080004000401400c00001000020182000220010004400042080001302001200760410000000000000200800220000000002000802c000002080388020c401100000000440000000048044004010008000c0000005806200012082004080000082200080c80000000a00204000001408000410048000200024050000040248b000400011a0000180110400000600030082002410020020102000011821082122020010058044000100004186010400010020100020280c0400c209018018a8042002054004500012008800803000309124030041811022000044212007000208c14800824080221030024a8d228424401000210400f003004822a4010240000000401010a00102800020152640188400010e00c6144000280190058010000070000806800005000020201088801000180004800000100000000402000441000500040820320040000112810100200400400104002040000101240000010000000000004004120400002120000003005022000000200c8000000080000000010000880000500008000420001000080000620802000000000400810000002060100084008010010020004000000200000080202001400046002000000442a602411004002001001100a8d0017124980040001000810004008a00012201800218000000000000290000040008004088040000103003021880000008000000060001000000002804011004100222000100c30244030401004000040208000080020000440080068010021200000200001a404c0000108040800820402015409200002200000400011200280008024000004000805410060800085008020090008020080110a890040007010080004050018200a0408000082000482600000c0004009040000000980010000200001000440000802003008080300020000000020482000140100000000010000820000000000184a000000220a0092010010000e100140410028040700481291010160000080328c11860002000124002000001020c800042123801000040000004184028030401000c000020059000821008100044c800041200c480004092000000000040080001c000400002010422009a02002040304400220404400004000080028200920118010c000220000420802400100200400410020020800031100008000010807308120000200021401002120826c11100040102400000000422180100002048300201905600c20220180e800000480004480000122010000008001008001c001000038000102020008c0000000630010800080000090000001004290830800460002000000001020001812800a42140000403102008000480000000080148000010004002c4905240000880d000800001200941090100104000424004000840002001101a00424c00610000820260002000008800200221000080800100200284114260001000207400000282800689000001080c000342102009000224010080a00001c02204d0408010011042000800008000000240401000800000004000000080400000000088002108208090020042004042004883000001200020280000082804401002000001001000820180400000400044020001001040028010a106040051040000a00480020010844181100410000601001341280100442500448000401120041080200000c04308200010c801004000c80000180110c004000400428401012000003000450040004010000068230100010208000040800880010008000280100001280201021020409504285200e60000400042800000080010001008c0040040002034000202001000280c40200000800a08441050080000000000438240042801000000000648800119c400411000000c0004004515500400401080000000020200001808000820608100000022200e000004204101000020000002001028008c20000400842020088004c0202080000804006800020030c00004200110000004108800810000040120042008020388010440d22421000000100608100090000100012000208a201104908422000c000008c4c0000000002080600004000008a100028200010502000040900241010000010800815a0000044008041000031820040048110b82600001032828180840016205004414f2000580a44802102c85801804242400020a844203000880202480041000c00806004082800060832010020000082002000000051000802040000700250a01c002208080000e008220009000c80000040044090204306008801080a06008080410020a80010060002000800002004012052800041ac00010890408400120030040040010001004810007b00400810840044b0000202010243185040002108280a00022800085005000494280400820008800800124a20081000204600000002000a00280100000024000800008004006004000214c000008221c011200a9000112305000010000007000801021400000000000004014000092002c0400000820000820200184000801000000000900000200a00040041040812800000000708540120c006210840a0000200088200008004080200182400004005000400062000128044800801100820010100020180102402c0810008302204000050600800850013000110000180808c0442016124001005000500010280a0000410a208823001013000800480320418800420020004280002000000000002000501000090000000a09020242c20093800003403001100112001200188260000a0d2180289000004200001024040040000010000a10c18000000000090049200240802a12814000102900408850230480921102041480000c8020000000008012000000000801440000a1008000c0180100000000040001000420004800100000004010c0480c0000100400046000030000288c12009000900000040100200808020002024882004000200020080000002002c8040e08220c020104081000904d8040001800800840100000c8080002142000004092800500004890004100010038050010000401400407000d04c080000001081800087010101004080006080014014200042104020240000408000040002111004400101000208800060000008010244203600800c01005000180011140000000448020020008044806480000a00080100002020188100030200001090481200000000920008242028002080003804802410200100c010c10010006044040010000000e4010100900222810040800460007008600000902428042080000010120100400080000083800c02240000280602042000141890008002098004000600080000080000a40000000a08124022000c021111018840100001030c00480441050041011014000c800004100420030000026c0230988804a4c02009100800083a0108a048000202008101240548409030c04000220004084010400000040026020000000000000200080100000480412011542041a065000660a021050002cc6a81210000880202c1110800a0000122008040208028100410800021080040080a0000058000800000201010c04000008002100020009800808002a000481410005100001008082020014210024042012620024000200600040810a0315001021a006000004404001412020100422a4200810004001022001003000004040080000020000c0020040200000600c8820000201a8018048001409840014004800200012040015100000000200001228008012301000108000408400008000403000400244010018020040100000900041124000202428c000011010000882010002348a00028860000800000281800304016800080084400205500100010424021100001100100200412c00c06000100041884000018201200002000800c8000020004270020000800900104028150090c708403041080460100200a0020d03000100011010040000010a000048020000040000005341118c00000002000088004222414041c120004010081000400000000280400200010010802041000000900008110c00000008020020008200434000861000406002020080400002080050240202010050400c2244100004024040000020000000208080000015008a000810239000800002022081800200a000300000008000020030081010520200440c1004000240110140c000308a20202462041001000008002000080220000102904184041000910800000922348083400000c09000a0083080012000020c100000001500021031c0024000002006840000200a0c20200004005080008000e01c4111000126030208048000100540588802408044010001800000010000c0042023106400000112008020c14200088a20888100000005018020300004080230000918000000020100080048202480003008020802040100448080610000c80020010040088040480508000000c40020008000002030100a008804000100003008c00208122000400002080048100428058001a214012050009000008080004082000950870008020010200000e0600020041080080002008208900010408108100088102000050011a460200040024801002005200010260002010044282880088000201800041827000402080082891200808014000000003012402700200019a10000160029208080020082000c0206400120010004110061310000000000080401200070000010104c00108010005410002906290ca0118002000070044108004018200003001040040048012106200000410000828014002080100218124c000890040044204040052a0021e40002880a0400000700804001800006080400a00031226013040102684080240020392910280124000202030260000800c1324080040021003080044000a58408100800028228013400004146400040082001982104900280a304000108010100020800480800000026402210000e004a4440004d8600c008820001020810000500600800000100001020020102008204610000080220080042006000010020010c018020000000001000100000150000000240060088484004100081a00002000000084080020000050020001800400041986800800180810920040854480000000004002000002040100001480600010088000001000008008890e00000050069201120000104508201040000048200800004118301018600210004104081006410108010200081000082000000411002000020c0001400000448000000023001d042004020020001010800c1255100018031c00100000c0460232044001280044c02102000200020800c000400810820040010008100002800404080101080040000000030510074000106000106080000000c1200024209000002e010008003024080a03001100004200088000000858001800d00601d20280104009104010004c108040084044400008080000800082200000006400028040280040001000408840400a005801000402080140440000218000000020000040080004000108809000c001700802085220100800480025000001200814400400510001261202010000240291008005000080221a004002001404008000000001230018020801104880000420009900000040090080440008034020000804212000800088188048202000400841001814122000002912000600080900058030401010441000001008884000200300011014040200000000000001000c008000c130008800414e040002c0000140c08408101002100001000200002200300e4002000000200114204a80c248800c81102180002088204800010828400e80008004010201400900940000100048008400002085010080a00000400804000400050952030082001802062008081c10442000080000040200000020540000c08014500200200080055001103008048802010c00c20052041080000200410220002021844002000000d14344a9100008002800301001424060000004200210200a01a0340220100c1048000000288200000020020080000000200080018100c9b04890004120000000000c06000200200400608030800040000007005004400202821000001060000000011260801c0d004004880000188008230000020050060000000084000884a30000402242003100094001001400804000002201100e00000000040584020010004300e04c002001a00832a000018000240600221904a52400840000008040000009004010000040000c0034030c00480806042240120040080488030040001007000002102000200010908cc802058084850920400004880000221140400643102000001800161400400800480da00840b0000522441a000000060c000040000020000000c0300920c02004800100009100010801401220400000040010036004028008000000000008085508e0002000080020800000021800851044000400012004c8100002440180038410030110041302006a420001000020a10a00e0c900008060000008000000008000044401000000800084000c48900081006005020000402010206081000042000418002000009200003000001004c0802000010a000060000208000000e00401100040c013c810001006240000080100020000010048125000000004501801800b010870803004002044000001818000c0004080200200469918c8000015800600360a0206000006201000a21e0000008004110000000820104000000d8200410018200002800000003040a004001a0088028027000021802000208100140000300c080400040220800440005011000202020001040000000002a0011005886030600200b00100145040220040c00810404400002702220841089e820880000001030a80201800066c3b0400024021100000210000200010c90260060d0804020800880240820500802010042800030402806204200042840400210000400000008000219800000422000900002100212180440c0210008a00c201008600260010201440004000066018400801040d010040804001485200000000240000000884208000400008408a8050190040300000023040800401008288000200000010020403102000408122000a0000002220004600a00c0000040000008000040800201005002812242a0000104081200000008600a0000108000002000420400008400260280000020010a01800006000000501020044400c002800010d0000010401805022001801c004004040008000020400b0000044b206092004009420000200008270080a4010001823004000f0400022520008442000000000c04010004001010040202008004802042012100ca410036010000200143081008040400c000000000200422280100840224080000000d40800000100090110000088040040100001004010000010100840040182840000000020a0a004140210a612010024100200888200ca000490004c04227412000b0024004000030261000040004000100660c00000900024000090400a09400a00a000000000262c842001001604004200100000802860024001004a0080010201000244410102008080010001840c8008060000020802821120820086602210000092000102409008102030001004080000200040070000010403001140002401004c48404728000920108000080804020860041402280480282002080280211004100002102290000400001808800084000004204408200458160800044180302180000008c2403080301c000400001401020021882200000118800000000001a0004008042000030800000100148000000260860000801040001100012000c81000004401000200301038000013280001040020380100200000020050000100420028a110000098028403402200050500808000001244c5800201040d194484010484422c010200e0384080224090218e00000c00040a02c023185408004494ac08000000050000030040100008112819202402000100a00080440020608c100410160908880040060081006842002000000800100000000008022000010044004000021000cc6005b2001004044440200a28001082180040c08a00038011010002802005100800400000810000020086408000006223302c90040080040a9004401040210000800044100000d010608204819049000104510044202008800901082c81104200404008804081000820000088000101000120080460000044000004500440540580c10a0113010900600a0022c0a00000f2000800cc8000080880108004412000892000003200010208010220050041821000000300800420120161040202002000044814302481c009000840000041c00b0022001804c4000013000030000c0106208000000090900008010000001e8c8040011000001202000011090200000000020401a2202100721000e0004000114004300608a0008006408c0000002008100200050c020210104024046212080010000000800000480042b40000004000000420044800300100018080228000080c200400008184470082001014200402400d018040000000150080418000008010441220081100088005018200c400410a000000201c220608000004c2000100010001c80002089000a008020153400000000240c4020006020041c1040400000000800b012220800401100002440088000406080000040cb10481000880001000041002104014000006494000000000c00201201050001a0200240830570005200000041104001400208900041004200044c0815040000c022030889004800400000400042800165208000000040001000020100108008d14a01820002000011000008002402004080800020a40240192018e0403c040a04000000000140001004410000900040006014428101890304800001104000104000040a120010060201112001004080000001020840200040280083044080000000d014026810500882002000280600140030060b800c00200523000080204020408000c0120008010004201093402000040420900280001b00000000000100009012002002065040441002080128838020420001102040a8080a00050823000008844810000401300820010300000804020000000021000004008000a806005000080041c20000000000006001001c24000800140144860208080850004160060081005020702000c04202000000901058204003082016002400020010000000100e81808001800002004004000005001002080082003006008000010000840080008100c8100010008081100410200380300080060000000440201000100284441001000182088102020406050020005200912001010304010008111400800000200200226000220000502400602000800005c442010080100c000051832448026310400000201c1106100004001000009805000801200808080608012009109004800102008080210402821ca4400340404544444001009080503802109204191200038002022004012888010200031200010010040280002810004010c008c100d510389600440000300000801704022004002a2300300252050004420ce0c400020800003800000000008530c880010101000e0460004102600820000200250030208220008040003302189844504090100200c204600800800000502000084240000405010800844250002049200100004088000062011012000000401002c2000000200510002400000401040000001100038c0000800240000208000020023060000043100800900001800080900000a5800000084881100b004082008009000400000aa200000c7101100104000404048000c089000000010404064480280120400000268002001241182008321000a011000400c015100080060000100180130408110210028c4104010000000820050048208c8f2000000094002451100205a200200400040440000882200040802000000008004000832a0000004220014180018400001852080004202048100c000009a002100140e1880094000084000104901204000208208008000058020050804008042090440002022040080030040008008620094208c08840001001080000019a40a1023002410404203906449102001248801200818249800c124881009006402401304404280000011020010232100004026000000401100080110112c00c3801001400002288000011000040c1210080c000000201900802200380102800200002000800a44c40002088609100200413140000000402000402303100801080003000110004110030441200804400300008a10610214020020809808002002100408200800506001344000506411020002040f00000001000400001100010022600024008a40020004c088d4c824001900880200000106000000201800c024100006043000002004c100008004c405040301288021200020040880249100a808240780034060008040020410004000020100124200000001602004008130810800c0105100010088a0000008800240a0020001a0090423241104000306420000400040c20020420040200064208a904200a20003091040115008084004209181004d400280010220090280320029000540814080004101600091a02881041050100000260200009000810402200800000054028000408448000001001055100000000000200084100002a240b0019000864901301060d202c04290840900610200860003a4418410808200d0020906404820a41070008020440118011040002020401044404004800020c0120018a284001204810600100700954449b408000042083044000410001058400041002000901008213008ca008008001a0000040004a1000800000000000104c00420c0c020400041002018404440a2040200080004000010448a00000c020804060205084000200262080002240100ca40144090a110710080204020210020004c0400400100011410009000000262021088820e402980401a2096003010444016e8400000080011000040082400003400010020a0044502008004060008020011ac0082200300008460002000000846100e018044000700002000c00600091100082000050000801500000300800880020120000081022080a49000404014201800c10a023101020082000180020070040021a1a0004c400c0008485000000000088880010008890002003012018000003002008202004400000820028210400585a02442288118000000100c0022004a128102010800440c20000008008080085200028224000004000000000040a0008000004000404c004830001008040080200000000d00170002400003482002110826041224c0408080004018114401260380020400040105020840025c60011040204002101290a042a84610640440020280a800940000508228040060001001888006010300110801511040d4448000200a10020442041002020001400000041002800802108000008800510024020060812004200404422000802000412101500280200006081004001600000a042001203100100180000802100130004022008400601882c238000005200400038200001030a00060270100800014309004000042002000110400009202942040040100000000001400400000840001e840a200000863000100008000010220101c00803680000000480c7024809d00882504400000c0000014001008a000041000000410006023a000c00802180991100015030118000080012008000004210420040084040440604014410182001c2448084000020040020001110084124400040a002000122309800082100120000008042800000000002408408100018821220091180024212000001e000010210a00e018000001400800400701086120a00800210848002102001c10404100001900880000042888110401040001000400080010104088320021100018040900208000400901a000088c1000000104014201012040020006100200000100000050020040021402058800000210005033000240010114a000002a08004400040003005000404000600c28881cb2220300002002100000800074002006980a0010962441001244002280011042220018040046288100080008800c03000000c8040012003088082012108280440404009081040224001014000000240210000044080100290209a00423880009000102280080244008034088000044000101104804610900800002482000401c1080004000800e0421103004108084c010212810201222001862040224180080c0804043a00100982400100080048008822000000084100100040000040100020480400008400401004002210e18200400510090022040213018040010a114000001c20402a0010000028020280001085ca20000821080240000a4000024900010810804224040004020440800a80090004080400c0400e100a009004280242c040004002000000040000010080000004000000210000108040000808c90400100080d2005120248990e4800000010c000a00000001484060e002098000001840088906800202050020c0000420610c08101004101000004000000a00044011000000a000120000000180c801000010200402120100008090404010002880b00010100000000200100800015010002009024402001249000c0002008090020400088020102700208306400000080040d03206081002102200810015000082014040910000400800010c10904002000090161040000000052004080000010402a000208200090050400000008008e00000000000a020001472a200040500010001442500008d0044301020024688c044008016000a0010200000840010000003c01012201e81300c404c090003a4000080263490441000020400020002011108000160a00100c00040002000001040880400108c8008300000001202850003001104140000810001808102120049800025120001140e5609008516a408000006c00401410801101880000f0200488404008240000081611468114000002185100408048826a0804100002004052000c004000812084806000402000310012024020022100000090810004c0006200040440800044066004046000402c802000500040900088040040000000004050440229020860100006090012020880058a4208018808180a4020040824028400010004d020023001205488604000000004080041044000020000500014800020120010428800000218000001800840000880028021000010000002080804008010408810500260411800404224008208c434001800121000020283000020c01011800110001000002000200002801400000140600210018209100000840842100400008402000180500012400124001301080202442c0181000420000231a005200441058002044400408b0044018000000084620000019844400041180000011080000002014400102000110e004404080000000241000800010200200400104000002001480c9004421c2081400400330008047000800000008282082002000040008500080004200220009004a00214903610c000001000298c0010028004204484000014c508060411000c200481028000200000680080028408044012200040202a08604d2140000800018001000301081100c8400801400800102402600000c002000010908000000b200000000240920088008005034c0000c8022301012021000401220048530001880001188000014031404a200010010800800d82001100180030000000081800200001040008422341000040c203804a000a4ac1302840890124018022000c000024410168206000020020c11444140080080204031c11c10040a233c901401a02000204007000100420800804061061d8000008103c098000c2010008200000540002082001064921004008000100010001000004000210006000080041000822a0000002449e140002000010006001000000414010000020488104004080000400004a00080040200204a9404008405d890009040000220a90c000180070c302a00080021040840041800c80110008420000021000002b41000210200200108800144021220808600e20000b023000800802004880000020549002800016400202100130c00000011650000138008004138008405001c2050140000048023002000202000004900202c000010410800021220b90050224010641e4c000801800108040308854020408004013801308900400208001442000001800080028048008000000001100000000018420c0004400321108a00e8100002040400020200808110840012a049300040230400000040004010002800004021600018c280003000500880040004882000408003810000002006100100000a4200080008904810008902040090804000188004004c000008c0000000a004024001010810000000000104002084082013208144400040080022400040020400038020820011020800041220041a000204a00880060000810039604041001800c06081441090a0c30020049000082044201000c104090000031000200060100280004108000010d40100201200100308120800020008802000080181000510480802041001100100020020005000e040004043000000811010100400c8a0008b440814300118360e8206010000000684803004b00000508000018004030210202048802a549408080424001418000000000280000c00000c010208000008020810004000c0420104080002208016008200688202600000081214010088108401400401000002400904040001240100014000000000054c00001820401100082120091200060028082004806008a8019092054003008000a00010401801001000222240014000400018000800000129080600208003020000000002426808000020000100126001200850000802000008000100400500800c11201004020800068202512008022090500000208c0430010068000010200000081222a100220900040000000050018800408000e00000100100210400010800000020800401004040000b110240004001011000020418120100020000228c1120800088100000400040130080281000c00000800210280020100081420064288400404082000300081200000046418000120890000004c08b00100800090002108000120050c0004082601a3000006000880240000808202250010002080106004000820001040801100480100100208044448003005004400220200080c0000a40218000003c400000080009400240200100000018808000102800200020840090010000000101000bc030002000000c82142018100c1482c810441800800080000b400000200009200080020051001000201008008060900010241000480020440008400000000000902200002000420000080082040002004000200008860090340000005300000022040202008980000004400d0900080202000408000802008401186002200000000094020022040024080400409030cc02008000800011608000064040010000809008100588000010880880000a0000000000000810401000000021000224020000001000c01000208480200020018080040016002000200a0200080002000202000044013000001000800400010020148000120000000001002000000e8044106000201802c40002c000064343500000a003007000001390420004820084002002000000100a0040180040640110002801408800109112210222208801c9182240100000010040102000100180280004000823402204200082080000400a1908000002c1000000000001008820408001000001004088002010004020281000900800001402040404010401890094004011008000600880020844084080068011881210002804025000088490020010008020070040004a044180108904419000021000010540003008102538410000820020105400000809000000240000040800000040000844c001001000000100028002180100c0902044080408e024090004c000122000020000c13024200000000240090000002801041004080801000000000000112010000048004408810000000a001004a8048020800021020a0000080d021000000d400400008000a0148004000000680500221012000480646820050004003813018400024802622100c62020400808001000400001801e0448200008008120000850202000104a002008000010200080000040140280000000008430804a0004208314010008000441000202000040e848000000400000000000300082002a00200c80001002101880000900480200440041006405010400400000000000811200010080080000042040801102002a02100600200002020000008800000000401141c016800020801100800084094320030000010900089084000a020000c0441c00010000880204010008100804803001044040000213400000040000049802800410510230080043190012008204212000001464053042000080820000000400031041120000001008080c00040a8400000800490440002000d20500290160011000a2a08000480420090825009006420004201220031280080000001394000018008054840800006002a4020020064004600804000000401100080c20000000220200010009066018101486a0010894005001b0c108c080501204c80200181820080042920214010100208000860409a012411100020204020440c038420000000004000042080020000011c500400010400002040002000010080040410020900080054340880002900402418000940004080000340840010000000001408600000000041140001280000148010044c000000800921002001000000090408000880810020001080000000000000000c40091102582004000002088000801006100080000000100090820040180002108000010000000400082000030c0e4042100000000120010908089004100100000c20440022010028000024000800000021000000024010001c2c03000500000000228800010800002062000010008220601440100a800410042000800248c0a038090244000001101800110008060008840040100440004400003840043001048100080010b0082014802010180220c1082002801008410250009000082144a04800604908900004200002c038001810000a242800080c200400080000800411000080108100000250008044440806880042581800100204a6000010020102800440000403800000200c8062902b00300090100080900440002004000048004000002118106010001092060012000001a01d040000041001404804400004880340801110080090120114000200260c008011001480800984081405040a0000804040028900c2004000408000125000201c609000c040118008400001008002000000000001018200000400000000028014c000000100000100000000200030800060621000002800000040120b0c20084200040904008000880512849000082002002c22003004042402012024610008000000408900300110008600000c110000914001000020080040001018010028000009364402002000040400240012400160000006008004440802001000080008000000c0006098000c00420000220820098300020080441900400800401a0200010119201402020110000000000830071d000d100a488024409084c20020c8400020d00042109000916084944388000900040414012006000020400000c41004000200120508000410010022122041100000004400320a008250810010832088100200001010002ca30400400200c270080d059400201c00024004802010e0000aa60068000000080100014000000400101040224028100010000806040100404102402000c0c1102200b00c00060405442110000800000400000000000800000000004788400040800004009008004c00000408804050000880040808002008800c000020000803000000108900400080802000050044004080208030441810008000002a0200010800000200080000020a701804c000410220010000083044004440000000008041001cd01001005000122280000e00000000000484020180c0000800008900020006008010011d0080014080120120000940410000880120018041681102000140488034005400800000802000480a0ac0500010140162200009420004c08130081000041000011e44400222000000002000020000801040a80084000800000090000000480800408000008200810810100200190a00048140610000940202000300500804010000800800850080180100006010210008240000460024900080064020082000001080002c0001000200004000000101000c00000082040090824928010008000020020006002220080800d400200201020000241200010008000000001c440820001802000400881150105c00691168040160080008001500002202800782001050224008460004801000984080c10000000330480900002100a07210100200100140203040000020c00148000000004415000800200481000800230000020002220003001020000082840280800200c00008048020003001008140210250000020c002101d804502000380810024008300122240000805120400081028300020802250020100102001000000000001000008c0000223003001400047082004000000004001000080104808005000008020000c00000042110902000900001000e00b061000008096004001481000800088304800080014000810800000001202000001308004010018000020001002800004020d30e0000124000400700000000800800000800d0c02000000200204200000040101009080083008000010e080008800842800000000802010a021101a020010300040000000200406c810240954100000000000080923000c860000004060842608000c08208c010008810001b0911000280a000308000281c12881804100000000040a4004080080010400200040002802a00040002c00440800060002000105020090c08120000000a8800400018230092120012000100000400300261002080080005080040020001884420104a8010261002004001018228490250c100488000030c8008046200c8102000000020110690100000243c0490101100108418200195982480220010000804144000020010010110004002041040a0500802806820126480000928000a814210801402011000040240300100008c00100000800000400040a8040020092000000200422010b044004a020814044800400003800e044481408008448120001010141080082080008240120c008201800820c000004080420a00180c80040120404800008000881000000000c4180101008003001000002003200884000b412214a0a509109e000b4091207a0800a00764001000080000000000009401010c010008e01001030000040008000040a010c0061210a820018006002c05004241000000102080300008008040000800000844000201088040010100802000042004001200011002d020001850c00000001180000600010080410200c01208000008da001081038000020011800022020000204004008024411080090203014105002400000004004000164191004001000010000003020400300c0614c2000204002480000092a00010010018400820800020040100000000110408e4100000201480020a42019080004003000000400c000080088c1040080200000828000020d0000a40110898068804801010088804640000000000001100410400001230c214460030001012c100000802a012ca2002000004c00000200650800480040000000102201230011805802040008100400040000010010224100000500008020241a024080220841400000202010200013051000014812002100108100002000260000840000910003000041000009004000008280000011000820000002000004210008001002000802000004001c02018000800008000200080000810000481000401041120101601800045020001088018006000014000000940a0000824000ab208900018a8200181204102400009c480026e008008040142822208000c0034800a090000000900000542448502000010d002000c1080861004000204000000402048884000412200010020002180044008401410a002101a00b0041120000020000080400202441210000000400008800001400048c08a00900600300a00100000120008000030028c008000200001c30800090000000008400200220100000000800010204800100020009ac1800060010402800042001000520040200408400024012684810010060094200000a00000000c144020020090200024100030800102402000080006408000014800800110084040400020010010016140920048080000250008000084004000100c000002000889042208010048842400180081010040006080004042000000200603000022000008040000400000020205200080804010150540c00040023001109080001001000c002401000000000000010080284440030012a008022428000401000015202400010400322198080800600511004013041080080002542a8004000200e09100b0002000c42000002510019800000c012c120480008142000800120022a00610298000220001002000100700200410401220200800400044140c00801000800101054000000200298060200000086904000400020620440220401080080000010010810a00003600004000400420490200040001010009000480050c42201040040010204804004010400800402b00200100000000880c4502200201800880001100000080104011004000001800801000040010c880640810008000000030c01000080100004000001100800808010100000008030000000840000000200a0ac0010000010004284144c0084000120018008c000001020206000000001000840a28020000000001002000004006200108020e000400c0080100200010018505402004050908b1000001400000c80c004018000009710501840400800111000088444000000802a230000020000a84003200000011000004190108801006010000800440002000000080118001a40801101400806100608088020cc020212004408001400004000004020000110004000040021004080003000a81284002000010004400001000004800000c000000808003008000000020400018050014003001004a004182604002e20010043000040000012008050840400002880000200040000600000208000000000001000000004009252700802080000090000003000020040002081209008e0020000000000000020008040990020000100082040010004004002000400c002000005001401008208000050100001200000000a62060409a408200a81804281000780104808c2d04208000000428080118980008800000608000002020800200080100000000040260002040080248800c009412408000000200c820000000104a804180000004000000030010002000100310400000210e00c00100051204800400018010000001000080100000044808010000041000020000008123019001040bc4480000800028100000400028902000802280c80008000002840011005000600000800610900800001001000000460100000002083200000302000040032000048004000000400290400400800000000400800c000640810080200002020000084000000500000241040000081080200000221002800042001080100000050810c0140000300800420004000001028101210008000022401200000000280202000820040a02003004101102200008000004020209044004018880004401400000000a02000200050020044220400000000240800000800004000a0008400c200a1180980040200210041060a1000280110020008050000042004401200002400c0003404404000100400003802a00c0004040000002802000140200000c20041022050002441008108000000a0248000010800000800000940102308580008493001900011000800002000402c80d210b0020460003910000001010a91800a00008008a040205001200c18080020140000004406110401a0200184008000000050000084804100000080280040060b0204000001010010c000001200a01184000020190150020040072001000000100081020400420018100082000830081200020001a218040002000080302a00820c004000000800200120001022040c100300006400008000400400400082080202020011040860808000000000001001c004800c004000200c022008a08020c026040005001104040400118000000400102020000481000814040401200002040140010008408022440002040100000200710600800100081048025000000404000400340100000000300020000000000010000008084004a000026012100a100000000209800481000182000408002004000029000041400000004c0000003000006221401400c100401201a0200008000411105800000088008502000a420008010410000000a0452010000000890040811000800008000404140202000040100c80000012120088024200a0420200c831400000080020108100018600802400ac0004002180700e000000081104401002000100808048802400010820000021104042104410000020000891007013000002000008240c4000100004a804618010001104400400b0001080001088048800200000a000900430005001200042100008600110000000842800010100008186602320110405051002000007102800002004302000100910102000010400040a82400100c058006010208441100800000082040082000818008000201201044206040204200000858120c10c00003008c020000004400000c801000c0005102041004000800001006041120008000c0002200000400040000c10410401020000000004900200000080090041000520200310008000420100008802c0100070820000022010000000002001040200000004030000a00000154001800000000100000100240160000002008000010010c080000000000020101100024600400040802000000084a0000500000000000000420090008000000200000880080320200090000244082009002005200201100c0a281243824010002202000048e500022000180001400001020100280030000800000003001362004010c018055c100000a2844448000d01508018002822001000a08000401210408022112000094404020428000440003001805040008600124550021190001c40280002200a1000000000024c0d00241000188080024000001808009002201204001080040001805040200400000105370140024824c224800904090000008890c2000210240030001a0087000048800400520004020040200090084040020010c020010000021094a04040004004403009442c44044c40220488000002680000106080480110002080801020000000000200500000c4002000810002ca001004100040000412000080000003100801a042186214018128010028010080910029019100400010000080840100000121000420002010000902092000c40024000080089000008000020200112042300020908048240000000028040414144184002000320080801860080014014000088000002043000000202008100010018010010084040000140809900000048400081000000104410804084022401104800000310010040050880040040304000080000840040000002000000000060110440001040088c000104040a0884020400082804600113000840000442200004400c04800020400000004000110000400030090000840012002000800004820008000a60000084080000011011a00a00003101000410000420833084004000404008400138401c010a014010024800004a2030000002002809100044000240008208050064000020080090001408210000600040180800000020022050a00120001080000300010400004408031090000414026000000c01000000110000007028000450404992189000600c0000180284012002010208a000020221c0104400020000c0040000010028200000002080140002012000004400a0002102008020004a020040000000028020000004000004000000048180000000120020900600c0a0200000000ec00c10000000000010000100208100090008000014000048809c200c0801800000000000080040002850012040004000000000200230120002200203000004000000001002040000000000018000001240801184c432002002042000409200c0144222000010820401000200000200088010c8800200488200800040002084020000008400900c1020120802059304000008023020804200000a80200200120050006a0404000008200000000000203012010000400087480400914204420201000020802110a000082210003288140210001420002204080084422028200208201023022040000000204810040406030014100405004e00018100680010000088c002440586010830400011100008003a48510100800009200000040301204020000c012000020040000050240081200400300040080100060000000000601200401500429102200002000a030000420046000002a00000400500102a000442008401c400e000010104220200c00420042008000000000811000042200000204004049004001000101200604010002000c004400010861a000000200000010300000400000000040020041800000022c0004000022148000022000010008040009800200d04211000080000040002000a0c008102000080800202000000440500010410002082100cc00004002000910800030000100080046000200000804020481840000000440180004044004024011402001318000020c102081000c00000090000091020040054011a000020200092000040290000400004010030001084005000208208000001000800400088000110800a2400280100000404000104008022111401001000002001c020000000022000008000000019008200000081000222000401040010011000100024034002010080000800708000000010000c2001002000008000000022000188900040200102408410215011000080028024000410400002004089026412100000000c8022104008000080242100484080000810000004000000000400080000014400020500053048200e060001082000080000201040c182011000801000802010900c00900010000122000000800c004004300051020010020002404400015118260000801010000c80400001000840003000820080080000018004000000081384000c18140004012061020080005100a2f0008000000010080c090000000300000140020000010000400002002000000010000001800210038080002024308000200000081020000000004000030000010200000200000000000204000001320381080000004000008400000010202000100000000040108002880163404800700134680040140004000020000308000000010404000000000000000000008013000806008000005284e400400c200000040800a000080022500000008040401204020440000008000008a04c003080004800801421000100022190010000021000002040241800008000160002040000480020010214400000a8300012020a0228041804000400a808010800020628880010044004000002000320000800040040002180080001110208080201028800100400500020000400040806098009004c008218820c6020000003010800001001402802000610180400a220c000100001600100000080040140040008059008003021020000000004800900100831000860022b02004020620440041400240000080004064011091000004102200100808600000200080020100008000a00002018002480020104040008024830008001100002000a0040440042000208aa8409100410100000020488040000830000041410000080080040428000009812000800010020003010c800008040000802000100000220a808800408042200001070201000080004200040000a0040000008201400000880008000088010008448020012008000002441241c1000006000000180042400100080204000128000088400000002002404000200400608460002001005000009008408820000044890096082304800060020320011800100002c180500004081100180000082000100088809202800802806200900200a00401140500000881700080001100300200021082061002008004040402018800802001001000100200e544000c00200220120010006014080400006200000280500800000090070421055108040080001000000110805080039002000004400000c0200000142006040492121801082103001840e004000000800c800100a00000900000040000008000326c8100000200c0110904080080221088000c5022000100200020000164c22420310021880204910010801000300808120a0000000001000104900400044400080260100000000222010000800041022288000c00020814c0000e00101200000c005160021022000100100184404800010000820002105208840c000908100a20000a091380000028000000088000002000008200423040910048200a2818044084010006001100290002000200042000001044000a000400020e30014100c80010000a000000040300220020040000000100001000001120000402120320010018000001001000004002300000c040000210500000200100100000004000a06008808e2000108000000056802140004000010080c802800201080800095400180205c008300004008220020002885504000001000008181000880041800004000840000000400040240283000804000c2c00a00010d2038031100400c8c41110000280010200000000a820000812081040a800048810040026d001800802040800200027000020000002004100011000000080603448110140200009064044050808202204051040804d004a10200890820000008180004200000015080026000000800c0020010001000006410600080080800200000000324201000040060a422040008401801040040080440018000888004020000004c040000010001000d62001900182400110200882040020008804044000000004110600c00a840341800420100000002044a0004180240000280480140020012000000100080820020840001010088000010000410028040940400201800100008002006030000201002c012004910000042440800000070091040000000112000000000480200000240038000022004004000004000000000a2008000308142002010200005000208100020280408020000800080100400000300080880020080808008200002000800001802002000080200400000002000400000c07080000002004540000500000010200e28000000050023280000040248021040008002010008400840310042200080008000028040400010000801100000000108f6040002040043021000a0900800044002118000000822010980100900104100080416000018000820480600c010e4001202008001024200200000420408200b004000862200800240520204812008004210000418016e220114001409020040b0058002a40280000002604200800804020010100240100016004605820200060080c40080028400080011800082005000a004020a00000488200040e001022008820084020190080000018812044802800010800500000402000021010001230020200200000444c020000004000100190004110222814000003008080104804008142a2201400001004100800200444004141200000010060020000004802000200200400a0000008200c4420044000000104000100049804000200000200640000180059020040800400412010102004000041120a40040000001101004040400000440200401020800082008008008000020200402a40002a8070400108801200008100040640220001024120040100000220400020990800000280380049004200003840000002004300a02008100400000020041001008c000101200408000c30801100080424004022000000005010081000001000000040001202000080100000480220000400003080000084300010080100000081126000000000220e00100400141080840006800000100800a00820480000400420020040000000a0480420040806580040000100010640805860800080188600104000020000084000000980300008000052020800000200084012004000010800201084400010088000810000000000000008b00001d0204000010c00000200200820400200008018000000820810008e000006000000000000080000000400080000010021112010800891004003804000700002030440060000008000004200200800400000200040000000105000000300902000100084110010820000020000000185000600000000082880000109008014800002000002400a0010451042001000020402000008200000000200504000000200101006002801000000182200000020008020028809000080004011860a00000228000000000800001080100c220000002248004889c000004281000800082000100409082200000000400c0000080000080220000003c0000490340020020010001080200000200001040940201020080004080002000900c80a40000000d000600000010008c00840000488021208008001086002440d8000020800010000c040020400000100000000804104041960100048001102108004a000004208000800000100008009000000110021590088820000900008000160020101130100040000020200000020104000008004020100022000088042010440080a008004008a024210000400044003180000040620000815000000040406a00240003220401000011104030006000020c440010029108804001602020300620040064200888080006080130280000901004000200002044000001ce80130004000040000082c0020410000801020006200100100802000424000004440230180008000085012100c82100000a208028800000429000002020102288010420001c042000860304801c0001824000060000928880004100080800a000005c0046108020831223000044032256080000480a000088000100450001000048800001004c0a41280000100020200a001008200020083000248802208220908040010054000004000000008000d0060000010004020000118000708202000901000204000400401240802010c412008024014008000a01000100000204184d304000120228000110088804008008410300058000880200b2000000880804040204800000200019200004008010000004400000c01000000020201044130000800000a44408812080a800880040000628480000110002104001241809022401040801000140200810011000000000040400803100084c000000080000040040240a0044420009a01c00c003000040004000100900800080000080042140900000200000002000804000040020204000044806010400900000200340001050816000110201804400010000580042800020024080008001940880000141140100200310000000020204000008000c028000060000001000100000480204084220048040004006000000a001800300000200000800000200088020000001000004000100800000000444000000222800002080008000010040190002041320108001408000004000040404010000800c00000040002204804210b00042800200000882140100a401042088200048400018020805004108810000a004026400000b0010008a00408a040123220040011004045000b884121001080a004000000100000024400010094010004885008800020002200200040002550c1800004081260004010200144a9000400b10011220004062080000212000000002000010002041000b0000024088400400001208a00004043000080000800004101000100008300182040460024000009000034000401804002241000820040180002024200810221002004108041281002400431090040004120008200800400400000102004286101508611312018004000090009000040424000000040045002000a00208209050000046140a18024818a153000018040820100050094042b00100604080050000180082404000010000804521001100200008000802400840020102800108225000a0040020400600041002404090000802612014000000100001814000002000212500c80060300040024002000008008810011000000000020600214000042021000002200000491110008a400c0104028010010280802000042000a008004208000000a00008200150240000014008008008c00080200054000204480020100000a0190400000201120068004003000009000642000000040090208100480810015092040a8040480020000020001801000004000218202010240100084384268a400208208400101006801080000600124010200020000530008003009a80000000008009c01240886004204440100001c4880020000230010000002102084100c000000020000201401050000290008090480020410200800002000100000110100340800400092000200208100002200000020000216000080000000100000000c1000001010004001004108400400900000d8003000004040c06800021000000200081800408000000001c00802000620008040008600002248c490005088000000830400804004002208c08000001880041000000000020015008082222004a80002089120000880008220280002411002810200405041850002024104400104c00000406e2112201028061002002000300222100088038041081000200000010048802040000801000200104181000030244900400d0000051209001000006608c8000a9000002000000000000003a12008804042101c4480180000000030081000008154004c0008001049100100438000000000000410208180004200244021200000004008880000008200002020500110200421002820000804000061840100240000200008000424006040008422400400c0c0300d01480010a4048010001a00800042811020910089000042000024020008008100100000000c100200000008020001360100200250004000000e000400800000084a81008040502000200111000a024000010480078000002100404014200888008a000c00804020028040008000081800090000000a0108028000934640000027682cc02040c40000120001004440004000008000000010000000000052000040508800000002000804045004040146000018880441c090000093482020180000001020c30400200000090180281600020000110000002805002000000022000008040120580000008040402004000124590200180000020020050000800001120000040001040045006380000010404020820010140d854040080a800402000000a0b408080201000408000020008080008221000001002032410c000002840008200400000002000000000100005800000001100800000000280000400440093080000060800248002880000000002800200000002402824080081000605401022810001020000c1000802400820001100018a00c020008000000408140044001200840080601221050080032105188000826400020004080242200000002410000080000d004000001004005280810200060410030018204440400010008a2002408004400421000000500400003d40008040440080000028005001004104104c0000c0410046000500000082448000008000043121008000280020508860000022002004000034400008009a5044a28942400238001012008002100180b00c0080000000104080002050800100040842000000001801000000c00023021180802400040000880040800118200001200070902200920020006200820200640400002188000200c1080080012104a0001601101112640853010a804007200011000800042400000080000200c0000000800000854c400400128800b0004002a0012000000000018a49000510084009800000001400800214000400024000024c12280880100011000840024010a0000020212008a0008000087081280025230400a50148074a0700000580980b200080800000000000100600000084000201826011208080a004916005c0500013000000440110000a400820200904000824000004c1000000080004210000c000401090800c0004004821228030000804160002104100220100000180088024800080088101400040580020000200000014010400003048204002820624400884224041000008010000300800000210000100004104040000091100820000000248000100c20418001c00300840084402430c00022000308882000a2011900020000104000804020050240800005002000410020002201000020400000000640818400180020300001008001000660204140004286000008248801204801080080a000c0080040200000001040040022208454000001012000004060004405448c000002010008480410011008040400030000cc010000110208023201040000184008000020002c0054520118048a22040401000900002000182c104000800100280010010000145200400080001000003020100500000250004005068051004184104420128a00660020028000188122009002425c00840026084c68400000018000904000041000400400121a018020802002124124010200a20408700400800008080408000080845800320000000814000000100822890000800082000320288008004002182000002000281108a00840010040788000400008202002a1000200004042404c008100628000909004000202080404000000b0040c004008111000060000001040186500200080012080044110004000000802100010000025a489004102120810400040208126280020804080021a0081060041010000084448c008004000010220000053000000000018222002a8310804480108004044c4000001000040d080c000c000020114208001052c010c00800000020200000000404000410000000016001024808860250840d90100018150213000020008800601000000160040a0440014000004c011008000001000200182820220254118500030000040004080040200000400a1c02088000064400801800200008100000000a80022800103100014100001714422020001015005000000004c81010400000000008080008000208004200020062503d081148000400020080102669826000020042100800000080206801904000090000008024040205008001020248200a008004000500000220080000100040a0001800104180000200800000020453007240060800200000060042080002c8002000000040280100120110440010005010a44040040904000900048020140000800022400002001040100080c0810030041800d020c0008100600850000020280210010000040000420c08c900440006800280408a020320418a1020803c000040083203200008200804980e00c800001c01290000400220000408121420000400806450080200864800200081032800020011480402001110040980200160402080c0000000a004040e201000000102400c0000090000400400020a00001004020282200a000000100080200008000a410021803160220140102200020223040880100088000408018000820013004011001440604001001030008000006a02003000000200222581000404810200860404042008088080840204200031004a0110608c04400021108500080244300460000600000800c0200004091000000400000020630c200030884000010072251080202210010020840932403080882c001004c801224805000100000003400100084042000030048100000002020020080200002240010000021018000081010201800000000000410010320910c000000010000498100820004100480032000040000000080000010240015309005000022040c000240000111100400000000020112020000582100000100149480880441a0208408002200b009000040800000000181000408100088024000080004500882001d92a000100209900080100100084880004c200a1202040102000400040a4020a0000082004118000490000800409084401048010000402204000720110009810002808003809000300c00000108000081040811088000002004200800601020a491870890241002004000008510000105000020064020080000200208408420000801008000680000834004072000086208000118001024800803040001110620420002402200140000484000c0011040040041102010000c00002800180880104100020018000810401001000000000400c240600020c008420001c00800000000600000108c200130000008020002140008200400000c80251000000100082040010004000800806800904080008018010002000002102a020260004209145002001308200010280100040411020010200803008802280000000802400010000406420000000810c010002400008002008180000a88202020000200113040000000408210800001000100000088004000038010006800008008285400100010400000000000008004011220080a00082010000000002202001841d400081001000204002201a20d0a024000000048010010020110121202401000042200000118008021080110000a040022080800002014409860010000a4100000800400000088040600288010008010002000044108800001214002201000082041000040009208c010010811002200403104148000000a4000000404400400020400920081004280022108408920004401202800404000001800090040002004000020000240800c800000001000000000040020000040010000004c040001084001004618604480088440000c8001010a00050c800003c0840184000a0c222041184010002000080090510400100108440024010800008430120080220804000180000002260000084802c001102500a04808008800400800000104080041400b050000010802041001c0000000c501408000210020000140023001002500000411840008007000130000040808010121006003200011e00022460000c8c04008120090880a40000200290000004001044808005200104300408000030060a08000184000600402000940000221100000008009826410000000108000000789008010460c8200400400081080400002904200000440200000800009110000180090000010004828020002000602001010a01000080144084014040840042404001012501100080e600204b001281501218a002408104000001000064000144200000000000100800418200000100a6882002400804408441800040080000082808000005020801040088004882080805221c1040004080400000802021080010006302011021001001400840000c900a040000104424202000408200c800248010241000100a04010204408040d04444003081100800200318030004c1000300400102440002000000000000000200402050100e04082241110010800210822000803800002201000c040200230000c080411000000002000205000000910002002800000040210c0016024802000804004400800000052020000000000008b000026440c0009000000000110000060400226003500222400d03401000400043040000401278018800802880801200020000041660021200044000010000808100040002000120000000400100005012000100000b0000020000024288000080c0000002000300008000f000008030010a42101600084000840660000108800010002010011005a1140100008102605010800004088000000044815220800480000082012000000000244c0004208024059000400c022802000000400080000304710002810000081040008080002800013000488120080088422008860001001000000008114c400008810200020020210010000804002000204202801809001582008100180004a0800200000400000828820400002020002860244000000000141000000010081000004800000500000000890820880000081040000004010048001801000002040400204810008021470810001c0001110080080022020000020420910000800020600220190018080080a00003005000690010040e0000080000800001222170c0020108608c04000820293180800030001000010400c0240108000e000408000800402200020440034002004008c20411009100200000009000000880900018001100c00088c08400000020000001000d2000402008004120000800400020021084004000100000000280020404020140401400013401032000d2000010400020006002800101010620400080800008024010028400000008092000025009120098080040002084000000401000428000e5000000402400001012900452000000000001140011010803104001000000009260011000c40002808120002c209210000805201800000100880011210820004002001100008580018088020040001200880008006009800000400c0000010010000280002404804000000000030004244084000018006419404800002801b048c0000001082010001010240044002200400020600060000080002020000c10800005080800000280204210a246200008210010200200040200000080400000220000000084050088204000000c214410000100c048020202201843002000000140001041000104040a00010801000802000000000002208020008104012321000600460000a080480004400000000440001000000000000000005000800000040801c0000910680006481c0001100088002100201000010480003000000500031020000020041000080c00000010900c08800000808014002404000858000420102080186000300081000412100010000024449f10044102040020414080040110800020040802000800900002040240000000400000230000200400080880080a940820500002000010848020001000044220000088288c800a0020880008002102010000892040404001000402300040810000000001000716682000100806c00800b000248080000000080221002c1020400c08000210088000000000800102580800b0040062204190021c0800020020100000800048000010003101000080000201022488404200008000301492001804c004001100000280000200018800140024000001000400c950808004c12021420404400024090002094003012042400a0100400010065230000000000400000000441080000080000304000200005502402200150208090000010040500622e009890040020800090425c200004a00411221000280c00280000140200000010028044844240023202411020140008392245012411080040801009000a100000308800980408031848e40284000100003c02840001180900040010200814008800800225000242240400102240c80140011b6410202828000200044011040241810c000001210811002041800c0630400010010021008130004600a010080044020220c00441700000032040325000000018006e00000181040100200088040420004002208000001000000802090114020401030000001081100881808108a000210201004000028100288048000012032088000440084000022401204810100c0524318200040202161800848140388003800004c21300000240480280202000124108000048020201201021200100020240008a0c400000905400000024000805201000810000000040001100a00000210000020102000100010000088c0610000089104006c080524421402080001041101010022000600810046020000400000000a0201480000300008000c000400a020a0200000000000000c00200600100900280050084026000000001800804030c810048882600040818550200200480802008080800080042420401c0008004048000851040000302000400281280888442000400a040080002020000000520200418984080010080000441400803001081400002041c00802000001102080100108000440504001a012800000026000000040004100002000200080008080800822008500c01060080101004904000203804021803000b108008006040830510040101200040100416008008440104201102080000090012008002001040106000000000223801320000091ace0002000081018040001048000110000000400800002002020080280010008200000209602020400040200000040040004022801042000280082144210200802090816080100000000e41c0100200008d024000008020040e1080900208014082813008005401020a080200000000c00001800800308440100010020820000902004104008608000040001120090000000000000680011000000000201020000c180508200208000000000201008204020000000004020000100818008240015801040002200840100020001090060a4004400400c00000001188100080002010014400001002000880088600010800060100000100000000000009a408001404400870800005000060000048829008003022000680000c00020020010440002019108800028b010000114080800011804400340010820201060102080150300110320000482000000008000002010021008400000a009860a910401093104020002000018c40460014c802800000000082088060021012448000006101008080000820c3580c0010000030040000100901000000a016008001002406040102300200018168080a20822045898000000000010082020000110000001000000204022a0000005000010802000008002406001400000041430001024002302000010002600801404100044190241021042022000044000000b0080089000000478088022400010880080c02108810048062021010000202401000a10200019100000008008008100c00c000011002409018807180100082006020080084000000404011480508600000000020085000010000010000000c0404010840000080080008000000103200020c40870000000900008000010802800406800000400000302504806020018002002400420100100100000800300400204a0100080008008368000000050010c0100000c10038040000426420200000401410400000482122008000080008010011842800802000180841a010800000000040140000900049100208080004e003020005800121a10000000040b3008204005210a400000440a00022000882200010498006244010098800401003000044100040020040c420401080000180100000110408068042000012102410034000020001a08048000000900c004050400601021801000000000080100000220000001c26820100084004c088200100130011204809044600246400c018802010049000000003048301044020220030400160100284800004001046044200042000000008002020080000020010008004808c0220008800812004800100000020020000004002100010808608200002802000004508441400000003000000004000200800080084010302698201018000081800402200c200000006a01080800250250010090282024008840024100c210601042400000040200000000100800400000211210102908000200000000122001884008000028001040803280100480206210c2000100410420104200000140820000012280000009000a00000a06102100100000144040284002180000500010010010000140090002020000058202c000800000420420000082c050a0001015480050000044400008002400000401042064000000024090010018a20600200100400232024020010080802008280206901203001400043205010400090a044020098000000e20c08084424011404098
private def highMask : ℕ := 0xfffffffffdfffffffffffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffff7ffefbffffffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffe7ffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfbfffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffeffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffeffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbfefffffffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbbfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffefdbefffffffffffffffffffffffffffffffdbfffffffffffffffffffeffffffffffffffffffffffffff77fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7ffffdfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7ffffffffffff7fffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffbfffff7ffffffffffffffffffffbffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbefdfffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbffffffffffeffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffffff7fffffffffffefffffffffffffffbffffffffffffffffffffff7fffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffeffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffeffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffff7ffffffffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbffdf7fffbfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffffffffffffdbffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffff7fff7ffffffffffffffffffffffffffff7ffff7ffffffffffffffffffffffffffffffffffffffffdffffeffffffeffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbff7ffffdfffffffffffffffffffffffefffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffff7fffffffffffffffffedffffffffffffffffffffffdfffffffffffffffffffffffffffffbf7ffffff7fffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffff7fffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffefbffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffff7fffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffeffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7ffffffffffffdfffffffffffffffffffffffffffffffffffdffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffdfffefffffffefffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7fefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffeefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffeffffffff7fffffdffff7fffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffbffffffffffffffffefffffffffffffffffffffffffffffddfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffefffffffffffffffffffffffffffffefffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffffffffeffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffefffffffffffffffeffffffffffffffffffffffffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffbfffbffffffffffffffffffffffffdffffffffffffffffffffffffdfbffffffffffdffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffcffffffffffffdffffff7fffffffffffffefffffdffffffffffffffeffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdffffbfffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbfffffffffffffffffffffffffffffffffbfffffbfffffffffbffffffffffffffffffffffffffffffdfffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7fffffffffffffffffffeffffffffffffffffffffffffdfffffffffbfffffffffffffbffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffbfffffffffffffeffffffffffffffffffffffdffeffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffff7fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffff7ffffffdfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7fffbffffffffffffffffffffffffffffffff7ffffffdffffffffffffffffffbffffffffffffffffffffffff7fffffffdfffefffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfffffffeefffffffffefffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffbffffffffffefffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7fffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffffff7fffffdfffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffdffffffffefffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffeffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffefffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffff7fffffeffffffeffffffffffffffffffdfffffffffffffffbffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffff7ffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffdffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffefffffeffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffffffffffffffffffff7fffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7ffffffffffffffffffffffeffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffefffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffefffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffdffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7fffffffffffffbfffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7fffffffffffeffffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbff7bffffffffffffffffffffffffffffffffffffffffeffffffefffffffffffffffffffdffffffffffffffffffffffffffdeffffffe7fffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffbfffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdff7ffffffbfffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbfffffffffffffff7bfffffffffffffeefffffffffffffffffffffffffffffffbffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefdffffeffffffffff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffffffffffdfffffffffffffffffffffffffeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbfffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffefffffffdffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffffffffffffffffffffffefffffffffffffbffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7bffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffbfffffffffffff7fffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7bffffffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffeffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbffffffffffbffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffefffffffbfffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbfffdffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffefff7ffffffefffffffffffffffffffffffffff7ffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffffffffffffffffffffffffddffffffffffffffffeffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffffffffffff7ffffedfff7fffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffeffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffdfffffffff7fffffffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbf7ffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbff7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffefffffffffeffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffefffdfffffffffffffffffffefffffffffffffffffffffeffffffdffffffffffffffffffffffffffefffffffffffffffffffffffffffff7ffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffdffff7ffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffffffdffffffffffffffffefff7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7fffffffffffbffffffffffffffffffffffffffffffff7ffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffff7fffffffffffffffffffffffff7ffffefffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffbfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffbffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffff5fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffbdffffffffffffffffffffffdffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffdfffff7ffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbfffdfffefffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffffffffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffffdffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffff7ffffffffffff7fffffeffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffeffffffffff7ffffffbfffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffdfffdffffffffffffffffffdbfefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7fffffffffffffffeffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffeffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffefeffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdfffffffffffffffffffefffffffffffffffffffbfffffffffffffffefffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffff7fffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffff7ffffff7fffffffefffffffffffffefffffffffffffffffffff7ffffffffffffffffbfdfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7ffffffbffffffffffffffffffffffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbffffbffffffffddffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbffffff7ffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fdffffffffffffffffffffffffffffffffefffffffffffffffbfffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffefffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffbffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffff7fffffffbffffffffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff3f7ffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffffffffffffffffffffffeffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffdfffffffffffffffffff7fffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7ffffffdffbfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff7dffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffbffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbffffdfffffffffefffffffffffff7fffffffffffffff7feffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdffffffff7ffffbfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbfffffffffffffdffbffffffefffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdf7ffff7dffffffffffffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffeffffffffffffff7ffffffffffffffffbffffffffffffffffffffffffffffffbffffff7fffffffffffffffbfffffffffffffffffeffffffffffbffffffffffffffffefffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffefffffffffffffffffbfffffffffffffffffffffffefffffffffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffff7ffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffffffffbfffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffeffffffffffffffffffffffeff7fffffffffffffffffffffffffffffdffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffefffffbfffeffffffffffffffffeffffffdfffeffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffdffffdffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffff7fffbfffffffffffffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffdffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffeefffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffff7ffffffffffffffdffffffffffffdfffefffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff7fdffffffffffffffffffffffbffffffffffffbffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffffffdfffffffffffffffffefffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffbffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdfffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdffffffdfffff7ffffffffffbffffffffffffffefffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffdfffffffffffffdffffffff7bffffffffffffffffffffffffffffffffffffffffdfffffffffffffdffffffffffffffffffbbfffffffffffffffffffffffffffffffffffffff7ffffffffffbffdffffffffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffff7fffffffffffffffffefbffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffffffffefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffbfffdfffffff7fffffffffffffffffffffffffffffffffffefffffffffeffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffdfffeffffffffdf7fffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7fffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffff7ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffefffffffffffffffffffffeffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdfffffffffffffffffffffdfffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffffffffbfffffffffffffffffffffffffffbf7fffffffffffefffffffffffffffbffffffffff7ffffffffffffdffbffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffff7ffffffffdf7fffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfffffffffffdfffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffbfffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffbfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffefffffffffffffffffffffffffffffffffffbffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffff7ffffffffffffdfbf7ffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffff7ffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffffbffffffffffffffffffffffffffffffffbfffffffffffffffffffffffdffff7ffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffff7ffffffffffffffffdfffff7fffffffffffffffffdfffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefbfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffeffffffffffffffffffffffffffefffefffffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffffffffdf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffdfffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffff7fffffffffffb7ffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffeffffffefffffffffffffffffffbffffff7fffffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffefff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbff7ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffeffffffffffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffbbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffbfffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffdfffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeefffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffeffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbffffffffffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffbfffffffeffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffefffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffffffbfffffffffffffefffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffeffff6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffeffffdfffffffffffffbffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffbfeffffefffffffffffffffffffffffffffffffffeffffffffffffffdffefffffeffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77fffffffffffffffffffffeffffffffffffffffdfffffffffffffffffdffefffffffffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbeffffffffffeffffffffdf7fff7feffffbffdfffffffff7ffffffffffffffffffffffffffffffbffffff7ffffefffffffffffffffffffffffffff7ffffffffffbfffffffffffffffffffffffffffffffffffeffffffffffffbffffffffffffffffffffffeffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffdffffffffffffffffffffffffffffffbfffff7fffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffff7ffffffff7fffffffffffffffffffffffffffffffffbfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffdfbfffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffbffffffffffffffffffffffffffffffeffffffffffdffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffffffffffffffffbffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffdffffff7fffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbff7fffffffffffffffffdfffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffbffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffdffff7ffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffbffffffffffefffffffffeffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffdffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7fffffffffffffbfffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffff7ffffffff7ffffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffbffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffefffffffffffffffffffeffffffffffffbffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7fdfffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfffffffffffffffffefffffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffeffffffffffeffffdfffffffffffffffffffffffffffffffffffffffdffffffffffffffffefffffffffffffffefffffffffffffffeffffffffffffdffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7ffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeffffffffffffffffffffffffbffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffbfffffdbffffffffffffffffff7fffffffffffffffbfefffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffefffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffbffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffefffffffffffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffdffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7feffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffdfffefffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffbffffffffffffffffffffff7fffdffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7ffffffffffffffffffffff7ffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffbfffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffff7fffffffffefffffffffffffffffffffffefffffffffffffffffffffffffffffffff7fffffffbffffffffffff7fffffffffffffffffffffffffffffffffffeffffffff9fffffffffffffffffffffffffffffffffffffbffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffefffffffffffffffffffffffff7fffffffff7ffffffffffffffdffdfffffffefffffffffffbfffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ffffffdffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffffffffffffffffffefffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffefffffffffffffffffffffffffffffffffffdfffffffffffefffffffffffffefffffffffffffeffeffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffdfffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdfffbffff7fffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffffffdffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffbbfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff5ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffeffffffbffffffffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffdffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffff7ffffffffffffffffffffffffffffdfffffffffefffdfffffffffffffffffffeffffffffffffffffffffffffffffff7fffffffffffffefffffffffffffffffffffffffffffffffffffffffdfff7ffbfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffefffffffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffffffffffeffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffbfffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffeffffffeffffffefffffffffffffffffffffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffffffffffffffffffffffffffffffffffffdffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffff7ffffffffffff7fffffffefffffffffffffffffeffffffffffffffffffffffefffff7ffffeffffffffffffefffffbfffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffdffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffffffffffffffffffffffbffffdffffffffffeffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbfffffffffffdffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffff7ffffff7fffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffeffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffbffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffefffffffff7ffffffdfffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffff7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffdffffffffffffffffffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdfff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffdffffffffdbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffbffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffffffffffffffffffffffffefffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbefffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffff7fffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7fffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffeffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffdfffffbfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffff7ff7ffffff7fffffffffffffffffffffffff7bfffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffefffffffffff7fffffffbfffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffffefffffffbfffffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffeffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffff7ffffffffffffffffff7ffffffffffffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffbff7fffffffffdffffffffffffffffffffffffffffffffeffffffffdfffdffbff7ffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffdfffffffffbffffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffefff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffffffbffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffbfffffffdffbffffffffffffbfffffffffffff7fffffffffffffffffffffffffffffffffffffdefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdffffffffffffffffffffffdffffffffffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffffffffdfffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7feffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffdffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffdfffeffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffefffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffbffffffffffffffeffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffbffdff7fffffffffdfffbfffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffff7ffeffffffffffffffffffffffffffffffffffffffffffbffffffffffff7ffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffdffffffffffffff7ffffffffffffffbff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffdffffffffffffffffffffeffffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffef7ffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffbfffdffffffffffffdff7fffffffffffffffbffffffffdfffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffffffffbffffbfffffffffffffffffffeffffffffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffeffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffffffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffbffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffff7ffffffffffffffffffffff7ffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffff7ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7ffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff7fffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffbffffffffffffffffffffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefffffffffffffffffffb7fffffffffffffffffffff7ffffffffffff7ffffffffffffffffffffff7fffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffefbffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffeffffffffffffffffffffffffffffffff7feffbfffffffffffffffffffdfffdffffffffff7fffffffffffffffffffff7fffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbfffbfffefffffffffffffffffffffdffffffffffffffffffffffdfffffffffffeffffffffffffffffdffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffefffffffffeffffffffffffffffffffffffffffffffdfffffefffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbfffffbffdffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffefffffbbffffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffffdffffffff7fffffffffffffffffffffeffffbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffbffffff7fffffffffefffffdffffffffffffffffffffffffdffffffffffffffffffffffffffffffffdfffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffdffeffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffff7fffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffdfffffffffffffefffffffffffffff7fffffffffffffffffffffffeffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffdfffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffdfffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdffffffffbfffdffffffbfffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffdfffbeffffffffffffff7ffffffefffffffffffffff7fffffffdfffefffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbbffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbffffffffffffffffbffffffffeffffffffffffffffffffffffbfffffffffffffffffffffffdfffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffff7ffffff7fffffffffffffffffffffffbffffffdffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffdffffffffffffffefffffffffffffffffffdffffffffffeff7ffffffffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffeffffffffffffffffffdfffffffffffffffffffffffffffffeffffefffffffffff7ffffffffffffffffffffffffefffffffeffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffbffffffffffffffffffffffffffffffffffffbffffffffffffffefffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffdfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffdfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffbffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfeeffffffffffffdf7fffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffefffffffffffffffffffffffffffffffffffffefffffffffffffffff7fffffffffffff7ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffbffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffdfff7ffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffffffffffffffffffffffffffffffeffffffffffdfffffffffffffffffffeffffffffffbfffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffdf77fffffffffffffffffffffffff7fffffffffff7ffffffffffffffffdfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffefffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffbffffffffffffbffffdffffffffbfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffeffffffeffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdfffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffdffffffffffefffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffffffffffbfffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffefffffffffffffffffffffffffbffffffffffdffffffffffffdffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffbffeffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffdfffffbbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffdffffffffffeffffffffffffffffffffeffffffffffffdffffffffffffffffffffffffffffffffffffffffffbfffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffbffffffffffffffffffffffffffffffffffffdffffffffffffbfffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffefffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffffffeffffffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffafffffffffffffffdfffffffffffffffbffffdfffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffbfffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffeffffffffffffffffffffffffdfffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff7fffffffffffffffffffffffffffffffffffffffffffffffefffff3fffffffffffffffffffffff7ffffffffffdf7fffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffffbffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffff7fffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefffffffdffffffff7ffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffbffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffefffffffffdfffffbffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffefffffffffffffff7ffffffffffffffdffffefffffffffffbffefffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffffffffbbfffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffdbfffffffffdffffefffffffffffffffffffffffffffffefffffffffffffffbfffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffdfffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffff7fefffffffffffdfffffffffffffffffffffffbffffffffffffffffffffffbfffddffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffbfffffffffffffffffffffeffefffffffffffffffffffffffffffffdfffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7ffffffffffffffffffffffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7ffffffffffffeffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbfffffffffffffff7fffbfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffbfffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffdffffffffffffffffeefffffffffffefffffffffffffffffffffffffffffffffffffffff7ffffffefffffffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffbffffffffffff7bfffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffefffffffffffffffeffffffffffffffffffffffffffffffbfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7fffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffbfffffdfffffffffffffbffffffffffffffeffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffffffffbffdfffffffffffffffffdffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffefffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffbefffffffffffffffffffffffffffffffffffffbfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffdfffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffef7fffffffdffffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffdfffffffffbfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffefffffffffffffffdfffffffffffffffffffbfffffffffffffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffeffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffffffffffffffffffffffffffffffffffffffffdffffffdffffffffffffffefffffffffffffffffffffff7fffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffdffffffffffffdffffffffffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7ffffffffffdfffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffdbf7fffffffefffffffffdfffffffffffffffffffffffffff77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbfffffeffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffedfffffffeffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffff7fffffffffff7fdff7fffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffff7fffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffefffffdff7fffffffffffff7fffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbfffffffffbfffdffffefffffffffffffffefff7ffffbffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffdffffff7fffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff77fffffffff7ffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffff7feffff7ffffffffffffffffffffffffffbffffdffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffbbffffff6ffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffdffffffefffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffbffffffffffffffffffffff7fffffffffffffffdfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffeffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffdffff7fffffffffffffffffbffffffddff7ffffffffffffffeffffbfffffffffdffffffffffffffffffffffffffffffffffffffffffffffffeffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefdfffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffeffffffffffffffffffffffffffff7fffffffff7ffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffbffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffdffffffffffdfffffffffffffffffffffffff7fffffffffffffffffffffffffffffeffffffbfffefffffffffffdfffffffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffbf7fffffffffffffffffffffffffffffeffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff7fffff7fffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdffffffff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffdffffffffefffff7ffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefffffffffffffffff7fffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffdffffffffffdfffffffffffffffffffffffffffffffffffffefffffeffbffffffffeffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffff7fffffffffffffffffffffffffff

def H1 : Prop := ∀ i<524288, lowMask.testBit i=true ↔ FourthRep.Reach 5 (1287127040+i)
def H2 : Prop := ∀ i<524288, highMask.testBit i=true ↔ FourthRep.Reach 70 (1287127040+i)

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
private def certifiedPop : FourthWinFast.pop 524288 (lowMask ||| highMask) = 3128 :=
  by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro low high
  have sound (i : ℕ) (bound : i<524288) :
      (lowMask ||| highMask).testBit i=true ↔ Rep (240*(1287127040+i)+86) := by
    rw [Nat.testBit_lor,Bool.or_eq_true,low i bound,high i bound]
    exact public_rep (1287127040+i) (by omega)
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2
  exact (missing_card_of_slice (fun q => Rep (240*q+86)) _ 1287127040 524288 sound (by decide)).trans certifiedPop

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
