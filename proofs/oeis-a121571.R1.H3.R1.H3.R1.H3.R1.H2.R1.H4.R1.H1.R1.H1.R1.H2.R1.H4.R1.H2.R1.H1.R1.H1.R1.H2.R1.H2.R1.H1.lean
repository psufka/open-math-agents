import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
namespace OMACheckpointPartition
open FourthQuotientCount R86RankSplit

private def rankWindow (rows : List ℕ) (start stop : ℕ) : List ℕ :=
  (List.range (5+1)).map (fun k => if start ≤ k ∧ k < stop then lookup rows k else 0)

private theorem rankWindow_at (rows : List ℕ) (a b k : ℕ) (within : k ≤ 5) :
    lookup (rankWindow rows a b) k = if a ≤ k ∧ k < b then lookup rows k else 0 := by
  simp [rankWindow,lookup,List.getElem?_range (show k < 5+1 by omega)]

private theorem refAppend (cap : ℕ) (seed left right : List ℕ) :
    ref cap seed (left ++ right) = ref cap (ref cap seed right) left := by
  induction left with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem rankWindow_split (rows : List ℕ) (a b c k : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (within : k ≤ 5) :
    lookup (mergeRows (rankWindow rows a b) (rankWindow rows b c)) k =
      lookup (rankWindow rows a c) k := by
  rw [merged _ _ _ within,rankWindow_at _ _ _ _ within,
      rankWindow_at _ _ _ _ within,rankWindow_at _ _ _ _ within]
  by_cases lo : a ≤ k
  · by_cases middle : b ≤ k
    · have notLower : ¬ (k < b) := by omega
      simp [lo,middle,notLower]
    · have before : k < b := by omega
      have below : k < c := by omega
      simp [lo,middle,before,below]
  · have notMiddle : ¬ (b ≤ k) := by omega
    simp [lo,notMiddle]

private theorem checkpointSplit (cap a b c k q : ℕ) (previous suffix : List ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (within : k ≤ 5) (bounded : q ≤ cap) :
    (lookup (ref cap (rankWindow previous a c) suffix) k).testBit q =
      ((lookup (ref cap (rankWindow previous a b) suffix) k).testBit q ||
       (lookup (ref cap (rankWindow previous b c) suffix) k).testBit q) := by
  have eq := ref_congr cap (mergeRows (rankWindow previous a b) (rankWindow previous b c))
      (rankWindow previous a c) suffix
      (fun j hj => rankWindow_split previous a b c j ab bc hj) k within
  rw [←eq,ref_merge _ _ _ _ k within q bounded]

private theorem checkpointAll (cap k q : ℕ) (before suffix seed : List ℕ)
    (within : k ≤ 5) :
    (lookup (ref cap (rankWindow (ref cap seed before) 0 (5+1)) suffix) k).testBit q =
      (lookup (ref cap seed (suffix ++ before)) k).testBit q := by
  rw [refAppend]
  have eq := ref_congr cap (rankWindow (ref cap seed before) 0 (5+1))
      (ref cap seed before) suffix (fun j hj => by
        rw [rankWindow_at _ _ _ _ hj]
        simp [show j < 5+1 by omega]) k within
  rw [eq]
end OMACheckpointPartition

namespace HighBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount
open FourthExchange FourthExchange.Numeric

private abbrev rank : ℕ := 5
private abbrev ceiling : ℕ := 1287651327

private def clip (win : Window) (lo hi : ℕ) : Window :=
  let start := max lo win.offset
  ⟨start,FourthWindow.trim (win.bits >>> (start-win.offset)) (hi-start)⟩

private theorem clip_bit (win : Window) {lo hi q : ℕ} (inside : lo≤q) (under : q<hi) :
    (expanded (clip win lo hi)).testBit q = (expanded win).testBit q := by
  by_cases here : win.offset≤q
  · have reach : max lo win.offset≤q := max_le inside here
    have small : q-max lo win.offset < hi-max lo win.offset := by omega
    simp only [clip,expanded,Nat.testBit_shiftLeft,decide_eq_true reach,decide_eq_true here,
      Bool.true_and,FourthWindow.trim_bit _ _ _ small,Nat.testBit_shiftRight]
    rw [show (max lo win.offset-win.offset)+(q-max lo win.offset)=q-win.offset by omega]
  · have outside : ¬ max lo win.offset≤q := by omega
    simp [clip,expanded,Nat.testBit_shiftLeft,here,outside]

structure Step where
  weight : ℕ
  lo : List ℕ
  hi : List ℕ

private def next (s : Saved) (t : Step) : ℕ → Window
  | 0 => clip (row (unpack s) 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (row (unpack s) (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (row (unpack s) i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def runOne (s : Saved) (t : Step) : Saved :=
  forceWindows ((List.range (rank+1)).map (next s t)) [] pack

def run : Saved → List Step → Saved
  | s, [] => s
  | s, t::ts => run (runOne s t) ts

private theorem at_row (s : Saved) (t : Step) (k : ℕ) (hk : k≤rank) :
    row (unpack (runOne s t)) k = next s t k := by
  unfold runOne
  rw [forceWindows_eq]
  simp only [List.reverse_nil,List.nil_append,unpack_pack,row,List.getElem?_map,
    List.getElem?_range (show k<(rank+1) by omega),Option.map_some,Option.getD_some]

private def fitsOne (lo hi : List ℕ) (t : Step) : Bool :=
  (List.range (rank+1)).all fun i => decide (
    (limit t.lo i < limit t.hi i → limit lo i ≤ limit t.lo i ∧ limit t.hi i ≤ limit hi i) ∧
    (i<rank → limit t.lo (i+1) < limit t.hi (i+1) → t.weight < limit t.hi (i+1) →
      limit lo i ≤ limit t.lo (i+1)-t.weight ∧ limit t.hi (i+1)-t.weight ≤ limit hi i))

def fits (lo hi : List ℕ) : List Step → Bool
  | [] => true
  | t::ts => fitsOne lo hi t && fits t.lo t.hi ts

private def weights : List Step → List ℕ
  | [] => []
  | t::ts => weights ts ++ [t.weight]

private def lastLo (lo : List ℕ) : List Step → List ℕ
  | [] => lo
  | t::ts => lastLo t.lo ts

private def lastHi (hi : List ℕ) : List Step → List ℕ
  | [] => hi
  | t::ts => lastHi t.hi ts

private def around (load : ℕ → Window) (t : Step) : ℕ → Window
  | 0 => clip (load 0) (limit t.lo 0) (limit t.hi 0)
  | i+1 =>
    union (clip (load (i+1)) (limit t.lo (i+1)) (limit t.hi (i+1)))
      (clip (shift (load i) t.weight) (limit t.lo (i+1)) (limit t.hi (i+1)))

private def rankAfter (s : Saved) : List Step → ℕ → Window
  | [], k => row (unpack s) k
  | t::ts, k => around (fun i => rankAfter s ts i) t k

private theorem rank_append (s : Saved) (ts : List Step) (t : Step) (k : ℕ) (hk : k≤rank) :
    rankAfter s (ts++[t]) k = rankAfter (runOne s t) ts k := by
  induction ts generalizing k with
  | nil =>
    simp only [List.nil_append, rankAfter, at_row _ _ _ hk] <;> cases k <;> rfl
  | cons head rest ih =>
    cases k with
    | zero => simp only [List.cons_append, rankAfter, around, ih 0 hk]
    | succ k =>
      have prev : k≤rank := by omega
      simp only [List.cons_append, rankAfter, around, ih (k+1) hk, ih k prev]

private theorem rank_match (s : Saved) (ts : List Step) (k : ℕ) (hk : k≤rank) :
    rankAfter s ts.reverse k = row (unpack (run s ts)) k := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.reverse_cons, rank_append s ts.reverse t k hk, run]
    exact ih (runOne s t)

private def rankPair (w : Window) : ℕ × ℕ := (w.offset, w.bits)

private theorem unpack_pair (w : Window) : (⟨(rankPair w).1,(rankPair w).2⟩ : Window) = w := by
  cases w
  rfl



private theorem reference_step (w : ℕ) (rows : List ℕ) (k : ℕ) (h : k ≤ rank) :
    lookup (FourthQuotientCount.advance rank ceiling w rows) k =
      FourthQuotientCount.newCell ceiling w rows k := by
  simp [FourthQuotientCount.advance, lookup, List.getElem?_range (show k < rank+1 by omega)]

def Exact (ref lo hi : List ℕ) (s : Saved) : Prop :=
  ∀ k ≤ rank, ∀ q, q ≤ ceiling → limit lo k ≤ q → q < limit hi k →
    (expanded (row (unpack s) k)).testBit q = (lookup ref k).testBit q

private theorem one (ref lo hi : List ℕ) (s : Saved) (t : Step)
    (legal : fitsOne lo hi t = true) (old : Exact ref lo hi s) :
    Exact (FourthQuotientCount.advance rank ceiling t.weight ref) t.lo t.hi (runOne s t) := by
  intro k hk q bound lower upper
  have need (i : ℕ) (hi : i ≤ rank) :=
    of_decide_eq_true (List.all_eq_true.mp legal i (List.mem_range.mpr (by omega)))
  have current := (need k hk).1 (lt_of_le_of_lt lower upper)
  have same := old k hk q bound (current.1.trans lower) (lt_of_lt_of_le upper current.2)
  rw [at_row _ _ _ hk, reference_step _ _ _ hk]
  cases k with
  | zero =>
    rw [next, FourthQuotientCount.newCell, clip_bit _ lower upper, same]
  | succ k =>
    rw [next, expand_union, Nat.testBit_lor, clip_bit _ lower upper, clip_bit _ lower upper,
      same, expand_shift, Nat.testBit_shiftLeft]
    by_cases reachable : t.weight ≤ q
    · have prev := (need k (by omega)).2 (by omega) (lt_of_le_of_lt lower upper) (by omega)
      have pred : limit lo k ≤ q-t.weight := le_trans prev.1 (Nat.sub_le_sub_right lower _)
      have nextBound : q-t.weight < limit hi k := by omega
      have prevBit := old k (by omega) (q-t.weight) (by omega) pred nextBound
      simp only [FourthQuotientCount.newCell, if_pos (show t.weight ≤ ceiling by omega),
        Nat.testBit_lor, Nat.testBit_shiftLeft, decide_eq_true reachable, Bool.true_and,
        FourthQuotientCount.trim_bit _ _ _ (show q-t.weight ≤ ceiling-t.weight by omega), prevBit]
    · by_cases small : t.weight ≤ ceiling
      · simp [FourthQuotientCount.newCell, small, Nat.testBit_shiftLeft, reachable]
      · simp [FourthQuotientCount.newCell, small, reachable]

def referenceRun (base : List ℕ) : List ℕ → List ℕ
  | [] => base
  | w::ws => FourthQuotientCount.advance rank ceiling w (referenceRun base ws)

theorem reference_agrees (cost : ℕ → ℕ) (base ids : List ℕ) :
    referenceRun base (ids.map cost) = Balanced.runRows cost rank ceiling base ids := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, referenceRun, Balanced.runRows, strictRows_eq, ih]

theorem run_exact (steps : List Step) (base ws lo hi : List ℕ) (s : Saved)
    (legal : fits lo hi steps = true) (old : Exact (referenceRun base ws) lo hi s) :
    Exact (referenceRun base (weights steps ++ ws)) (lastLo lo steps) (lastHi hi steps) (run s steps) := by
  induction steps generalizing ws lo hi s with
  | nil => simpa only [weights, List.nil_append, lastLo, lastHi, run] using old
  | cons t ts ih =>
    have both := Bool.and_eq_true_iff.mp legal
    have updated := one _ lo hi s t both.1 old
    simpa only [weights, List.append_assoc, List.singleton_append, lastLo, lastHi, run]
      using ih (t.weight::ws) t.lo t.hi (runOne s t) both.2 updated

theorem init (lo hi : List ℕ) : Exact [1] lo hi seed := by
  intro k hk q h w bound
  cases k with
  | zero => simp [seed, row, unpack, expanded, lookup]
  | succ k => simp [seed, row, unpack, expanded, empty, lookup]

theorem flip (ref lo hi : List ℕ) (s : Saved) (old : Exact ref lo hi s) :
    Exact (Balanced.reverseRows rank ref)
      (BalancedWindows.reverseLimits rank lo) (BalancedWindows.reverseLimits rank hi)
      (reverseSaved rank s) := by
  intro k hk q bound lower upper
  have ix : k < rank+1 := by omega
  simp only [BalancedWindows.reverseLimits, limit, List.getElem?_map, List.getElem?_range ix,
    Option.map_some, Option.getD_some] at lower upper
  have exactBit := old (rank-k) (by omega) q bound lower upper
  have getRow : row (unpack (reverseSaved rank s)) k = row (unpack s) (rank-k) := by
    simp only [reverseSaved, row, unpack, List.getElem?_map, List.getElem?_range ix,
      Option.map_some, Option.getD_some]
    cases s[rank-k]? <;> rfl
  simpa only [getRow, Balanced.reverseRows, lookup, List.getElem?_map, List.getElem?_range ix,
    Option.map_some, Option.getD_some] using exactBit

private theorem transfer_rows {s t : Saved} {ref lo hi : List ℕ}
    (same : ∀ k≤rank, row (unpack s) k = row (unpack t) k)
    (correct : Exact ref lo hi t) : Exact ref lo hi s := by
  intro k hk q bound lower upper
  rw [same k hk]
  exact correct k hk q bound lower upper

private def lowWeights : List ℕ := [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]
private def modelMask : ℕ := 0x2000102020000000000000400800000000000000000000000000001000008000090000000400010040000000000008000000000000000000040008200000000000001000000100000000000000000000200000000000000000000000001000000000000000000800040000020000100000000000400080040000000000200000000020000020800000000229080000000000010000000000000000000000000002000000000000800100080100000000000000000800000004010004a00000000000000000080008000020000008100000000000050000000000000000040000000000000000000000000000000000000020002000000000080000080000010000000040000000000000100000000000000000200000000000000000000000000000000000000000000000003000000000002000000000000000000000000000000000000000000000000000000004000000000000000000000002000000000400000000000000000000000000000000000000000000000000000000000000000000000000048000400008400000000000010000000000000000000000000000000002000000000000000000000000000810000000001000000300000400040000800000000000000000000000000008000000000000001010000000000400000000200001000004000002000000000102000000800000000000000000000000000000000000000000000001001000400000000004000800000000800000000000100000001000800000000000200000000000000000000004000000000000000000000000000000000000020000000000000000000004000000000400000000000000020020000000000000010000000000000001008000008000000000200000000000000000000000000000000004020200000010000000000000000000000000000020000000000000000080000000000000000000000000010000000000000000000000000000000400000200008000000200000000000000000020000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000010000000000000800000000004000000000000000000000008000000000000000104000040000000000000000000000420000000000000000000000400000000000010000000000000000000000020001000000000000000000000100000000000000000000004001000000000000000000200000000000000000004004000000000002000000000000008000008000001004000000080000000000000000000000000010001000000080000000000000000000000000000000000000000000000000020000000000000000000002000100000000000000000000000000000000000000028000000000000000000000000000000000004000000400000000000001000000200000000800000000000000000000000000000020000000000000000000000000000200000000000002000000000000000000000000000000000000009400000000010000100000008008008000000000000000000000000000000000000010000000000000200000000000001000001000000004000000000000000000000000000400021000000080000000000000000000000000000000000000000000000200000000000100000000000000001000000008000000000400000004000000000000004080000000000001000000000802000000000400000000000000000000000000002000000040000000000000000040000000400000000000000000000000000000000000000000000000000000000000002000100020000000000000000000000020000000000000000000000000000000000000000000480000000000000440010000000000000000002000000000000100000000000000000080000800100000001000000000000000000000000000010400010000002000000000000001000000020000010000000000000000420000000000000000200000000800000000000000000000004400000000000000000400000400000000020004000000004000000002000000200000009000000000041002000000000020000000800040000000000000400011000000a00000000000000001100000000020000010080000001000400200000000000000000000000080000000000000200040000020040081100000000000020000002000000000000004000010000000100000800000000040000002000000000000000200000000020000000000008000000000004000000000000000000000000000000000000000800000000008000800400000000000000000000000001000000000000000000000010000000000000000000000000000000010000000002000000000000000000000000000000000000200000000000000000800000100000000000000000000000000000040000000010020001000000000000000800800000000000000000020000000000000000000000000000000000000000000000000000000000000020080000000001000000000000010000000000000040000000001000000000000000000000000000000108000100000000000000000000000001000014000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000400000000000000000400000000000000000000000000000020200000000000000000000000000000000000000000000004000000020000000002000800020000000000000000000000200000000000000000000000000000800000000000008000010008000000801000000080000000000080000000008000000000000000000000000000080000000000000000000000800000000004000000000001000000000000000000220000000000400800000000010000000000000400000000000000000000000000000000000000000000000000010000080000000000000000000000000000000000000000000000000000000000000001000000001200000000002000000000000000000000000080000000000200000001000000000000000000000000000020000000000000000000100000020000000400004100100080000000000002080000000000000000000000000000000000000000000000400000010000000010000000000000000000000000000000000000000200000000401000800000000000100000020000001000000000010001004000042000004000000000000000040000004000000000000000000000001000400000000000000400000000000000400000000000000000000004000000010000040000000000000000000001400800000000200004000000008080000000000000000000000000000000000000000000020010020004000000002000210000000000002000000000000001050000000000000000000000000000000000010001001004000000000010000000000001000000000000000000000000000000008000000000000000000040400000000000000000000000020000000000000000000000000000000002000000000000100000000800080000000000000000000000002040000000000000000000000000000020000000000000000000000000000020000000000000000000000100000000000000000040000000022028000000000020000000000200000004000000000000000000000000000000000800000000000000000800400040000000000084000000080000000000000200000000008000000000000000000000400040000000000140000000000000000000000000400000000000020040002000000000000000000000000000000000000000000000000000000000000000000080000000400000000000000000000000000000000000400000000000000000000800000000000004000220000000000008000000000000000000000000000000000000000004000000000000001000000100000004000002000001000000000000000000000000000000004000000000000000000000008200000000000000000040000000000000000040000000000000000000001400000000002008000000080000000000000000004000000000000040000400000000000000000000000000800000000040000000000000000000a0000000000000080000000000010004000000000000000000000000000000000000000000000300000000200000000000000000000000800000000000000200000000000000000004000600200008000000000000000000002080000000200001000000000000000000000000000000000000000000000000000000000000000000000000000000000000144000000000000000000000000000010000000000000000000000000000000000000000004000000000000000002000000000000000000008000040000000001000000000200000000000200000004080000000000000000000000000000000000080000002000000000008000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000010000000040000020000000100000000000020080000040000000000000000102008804000200000000000000000000010000400000000000000200000000000000000000000000008000000400000000000000000000000000000000000000000020000000000000000000000000100080000000000000008000000000000000220000000801020000000080000002002000000000000000000000000000000000000000000001000000000000500000008000000000000000000000200000000000000100000000000020000000000100000040040000000000000400000000000000000008000400000000000000000428000000000000080000040080010080000000000000000000000000000000002000000000000000000000000000004000000000000000000000000000800000000000000000000000000000000000080000000001080000000000000000000000080000000000000000000000000000000000001000000003000000000000000000000002000000000000000000000020000000000800000000000000000000000000000000000000000100004201200004000800000000000000000000000000002008000000000000200000000000000000000000000000000400100000000000000000000000002002400000000000000800001000200000000010000800000000000120000000008000000000000000000000000000000000000040000000000100000000000000000000000100020100000040004000000000000200000200000000002000000000000000004802000000000100100000000000000010000000000040000040420000400000000000001000000000000280100000100000400008000100000000002000001000040002000000000000000000000000000000000408000010000000000000000000012200000000000008000000000000000000000080000000000000000000008000000081000000000020800000020200000002400000100004000000000080000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000100000000000000008000000000000000000002404020000060000000000000000000000000000000000000000000000080000000030000000800000040000000000108000000000000010020000000000000080200000000000100000000000000000000000000000000000020040008044000000000000000000000040000000000020000000000400000000400000000820000000080000000000000000400400000000000400000000004000000000000000100010010100000000000000000000000000400800000000000004000000000008000004000000800000000000020000000000002000000000000000000000100000000001008000000010000000000000000000000040000000000080001000000000200000008000048000000000000000080000000000000000800010000020002000000000000400000000000000000000002400000000000000000000000000200000000000000000000000000000000100000000000000018000000000000000000000000000000000000400000000000000000000000000000000000000004000000008000040000000000000000000010001000000010000000300000000000000000000004000000000000000000000100000000000000000000000000000080000000000000400000000000000020000000000000000000000440000000060000000000000000001000020000000002000000000000001000000008000006008000000000000004000100000000100400000000000000000000000000000020000000200000000000000000000004000000000000c00000000000000000000000000000000000000001000004000000000000002000000000008000200000000000000000100000008000000000000000000200040000000080000000000000210000800000000040000000000000c8002000000000000008100010000001000000000000000100000000000000000020000000000000008000000000000030000000000004000000000000000000000000000000000000000002000800044000000000000020000800000000000000000002000000000080100040010000004000000000000000000000000000000000000000000000000000000000000004000000000000000000000000080000000000000000001040000002000200000000000100090000000000000000800200000000000000000000000000000000000008000020022000020200180000024800000400000000000080000000000000000000000800000008000000000000000000000000002000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000020040008000000000000000000000100300000000000010000000020000000000000000000000400200204000002000000000004000000000000000000000040000000010000800000080000400000000000000000000000000000000000400000000000000000000000000000000804000000000100080000000000000000000480000000000000000000000000000000000040000000000100100000000000024000400002000000000000000400040000000000000100208000000000000000000000000000001000000000000000000000000800000000000000000000008000000000080010000000000000000000000000000000000000000000400000000104000020000000202000000000000000000000020000000008000000000020000000000000000000000306000000000000000000400420000000000000000000040000000004000040000000000004000040000080400000200000020004000000000004000001200208000000880000000000000008000000800000002000020800000000004000040040000010000044100802000000220000000000080000000001000000000000000008000000000080020000000008000000000000000040004091000000000000000000000000000000000000000000000002000000000800000000000402000000000000400000000000100004001000000009080004002080000000800000000000000000008040000000000008000000001000000000100000000000001010000100200000000000800000000000000001000000000000000004800001100002802004000000000400000000200000000000000000000002400000000000000000000000000000000000000000000000400008000200000000000000800000000000100200000000080000000000000000000000000000100000000000600000000000000040000000000000100000000410020000000000000000000000000000000000000000000000000002000000100000000000000040000000000000000031000000001000000000000000000004000000000200000000000000000000000000000000000002000000000000000000000000000000000000000010020000000000000000000000040000000000000800000100000000000000200000000010000400000002000000000000200000000000000400000000000200000100000000000000000000000000000000000000000000100001000000000000000000000000000000000000000008000000000000800040000000000000000000000040000000000000000000010000080000000000000000001000000000000000000000000000000000100080000000000000000000000000000000000010000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000800004000000000000010000000000000000000000200000000000000020000000000000000000000000000000000000000000000000000000000000000000800010000000000000000080000100000000000000000000000000000000000040000000000000000008000020000000800080000000080000000000000000000101000000000000040100000004000000000000400000000000000000000000000000000000000000000000800000000000004000020001000800000020080120000000008000000000000000000000800800000000000020000000000000000000000000000000000000000000000000006000010000008000000040040200000008000040000000400000000000000000800000000000000000000000000000000000000000000022001000000000000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000020000000000000010000000000000000000000000000000000000000200000000000000000000000004000000000000000001000000000000000004000000001000000000000000000000002004008000000000000000000000000000000000000000000000000000020020000000000000000000200000000000040000000000000000200000000008000000000000040000200000000000000000000000000001000000000000000000000000004000000000000000000000000000000800000000000202800100000000400040000000000000000800000000000000002000000400040000000000000000020000000400006000000000000000000000000008000000100000000000000000000000000000000000000000000000008000200000000000000000000000000040000000040000000800000400000000000000040000400000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000400000000000200000000000000000000082000200200000010000020000000000000000000400000000000100000000200000000040000000000004000000000000040000000080000000000008000040000000000001000010040000000000000080000000000004000000000000000000000800000000000000000000000000000000000001000004000000008000000400000000000000001000c000000000000000000088100020040004000000000000000000000000000001000000002000000000000000003000002000000800000000800000000000000000000000000000000000000000000000000000000000000000000008000000000000020000000000000020008100000000000100000000000000000000000000400000080000000000000020000000000000000000200000000000008000000000000000000000000001000000000000000000000000000002000000000000001200000008000000108000000000000000000800080000000040000000000c00010000000020000001001000000004000000000000020000000080000080000000000010000000000000000000000000000004000000000000000000000200020110080000000000000000000000000000000000040100000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000010000080000000000000000000000000000000800000004000000000000000000000800000400000000002000000080000000000000000000000000000000000000000000080000000000000000000000c000000000000000000000000020000000000000000000000404000001000000080000000000200000080000000800000000000000000000000000000000000008000000000000000200800000000000000000000080000100000000000011000000000000001000000000000000000000000000000000000000000000000000000042010000000000000000000000000020000000000000000000000000000000000000100000000000000000100000000000000000000000000000304000000020000000000000000000000000000800000000000000000000400000802000000000000200000000006000000000000000000000000000000002008000004000000000000000000000000000000040400000000080000000800000000000000000000000002002000000000000000000000000000000000000000000000010000000002000000004000000008000000000000008000000000090000040000000010000001000000000000000000000000000000000000001080000000000040000800000000012002008000000000400000000000000000000000200000000000008000000000000100040004000000000800000000080080000000000000000000000000080000000080000000000000002000000000000004040800000800040000000020000000000000000000400208004000000000000000000000100000000000004000000002000000000000000000002000400004000000000000000000000000000000000000200000000000000000000000000000000000000000008008000000000000000000000800000000000000500000021000000000000004000000000000000000000008000000004000000000800000000000002000008000000400000000000001010000100000000000000000000008000000400000000000000000000000000000000000000000000000000000000000000000400000000004210000200000000000100000000000100000000000000000000000200002000000000000081800000000000000000000000000000200010000020001000000000000100000000040004000000000000000200000000000000000000000000000000000040000000000080000000000000000000000000000000040000000000000008000008000020000000000000200000000040000000000008000000000000000000040000000000010000000010000000000000000000000000020002000000000c00001000000000000000008000000000000820000020000000000000000040000000000000000000000800000000000000044000010000000040000000000000000000000000010000000000010000010020000000000208010400000000002000000040000000000000000000004100040000000000000000000008000100000800000000000000000000000000000000000000000000004000000002008010000000000002000000000000000000000000080000000800000000000000000000000400200800100000000040000040000000000002400000000080000000400020000100000000080000000000000000000000000000000401000000000000000000000000000000000000100000000200001800000000008020000000800000000000000000000000000200000001000000000000000000000000000000008000000008000000100000000200000400000000000084000000000000000400201040000000000000000000000000000000000000000880000200000802000000200000000001000000000000000000040000040000500000000100000402040020000280008000000000000000010000000a000000000000009204000000001000000000000200000000000200000000000000000000002000000000010000020000000000004000000000000400000000000100040000000000000000000000000000000000000000004020000000000801000000000000000000000000000000000000008000010000000028000042000000000408000000000000000000000000000040000082010000000000400000010000000000000040000000000000000000000000000008220000000000020000000000000000400000000000000000000020000000000000080000000000100020000000000000000000000000000800000000000000000010000000000000200000000000041000000000000000000000000000000000000020000000000000002000000000300000000000000000000040000000000000000000000040004400000000000000100404000000000400000000001000000000000000000000000000000080002000000000000800000100000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000020000000000000010000000008000000000088000000400010000000000000000000000000000000000000000400000000000004000000000088000000000000000000000012080000001000001000000000040000000000000000000000000000000010000000000040000000000000000000000000000180000000000000000000000000000000000000000000000000000004100000000000000000000002000000000000000000000000820000000000000000800000000000000000000800004000100000000410002400000001040200000000208000000000000000000000200000000000000000000020000000800000000000080000000000000000002000000000020000000000000000004000000000000000000000000002000000000000000000000005000000000000000000000040000000000000000080000040000000000200000800000000000100000000000008000000000000000000100000001000000000000000000000000000000200000000000020000080000000000000000000000000100000000000000000000000000000020000000080008000000000000000000000000010000000000000000000000000000000040000280000000008000000000000000000000000000000000000000800000000000000000600202000000000002000000010080000000000010000100800000000000000000000000000000000000000000000010000000000000000000000000000000000000220000001000008000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000020000000000800000010200000000000000004040000000000000000040000000000000000080000000000000000000400000000000000000000004000000000000000000100000000000000000000000000000000002200400000000000020000000000000000000000000000000000000000000000400010000000400000000080000000000000008100080000000200000000000000000000008000000000041002000000000000040080000040000000800002000000000000000020800020000000002009100200010400800000000000000400000000080401000000000100000400000000808000000200000000000000000000000000000000000040000000180001000000000804000000080000000000200000000000000008000000400000011000004800000000400200810000000000000000000000000020000100000000200000000000000000000000000000100000010000000000080000000000000240000000000041000000000000000000000000000000000000000010000000000000004000000000000000000000000008100000000000000000000400000000008000000000040000000000000020000000000000000000000000000000000000000400000010000000000000000800000000000000000000000100000000000000000000000000000200000c00090000000000000000000000000000000080000000000000012000000900000000000c0000102000000000000000000001000002000100000000010000400400000000080000000100000000000000000000000000000008000000200000030000000800004000000100102000200000000000000000002000000000000002000040020000004000200000100000000000000001000020408000014000000010000800000000040000010000008000004000000200000000000000800100000100102000010000080000000000000090000000000000000000000000000000000000000000000010000000000008000002800202000000000000000000000000000080008000400000000020000000000024000000000800000000000100000000000002000000000000000000080000000000000000000004000000000000000000000000000000000040000000000000800000000000000000100000000000000015000000000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000100004000000000000000000000000000000080000000000000000000000008000000000200000008000000000000000000000000000001000000000000000000080000000000000000800001000000060000000000000002000000000c0002000000000000000000000500800000000000000000080000000400200800000000000000000000000000000000000000800000400800000000000000000000000000800000000000000000400000080000000000008000000000000000000200000000000000000800000002000000000040000040000000004080000000000100000000000000000000000100000000000000100000000000000800082000000000000200000000000040000400000080000000000000000000000000000000000020000080000000000048000000000000100000000200080000000082000000040800000000000120010000000020000000000000000000000000000000000000000001000000000001000000000080800000000000000000000000001000000200000000011000004000000000000020000000200000000000000000000000000000800100000000000000000000000001000004000100000000000000008000000000002000005000000000000000002404000000000000000000000000000400000000200000000000000000080000000000000000000000000000000004000000000000000000006000004000000000000000000040000000000000000000000002000000000000000000000000000000000000000040000000000000004000400880000000000004000100000000000000000040000000000004000000000040000000008200000400080001000000000000040000000000000000000000000000000000000000000000000200000002000000000002008000800000000001008200000000020000000100000000000000008410000000000000000002000000000000000000000080000080000040002000000000100000000000000000080000008000000000040000800000000100000000200022000000000800000000000000000048000000000000300002000000000000000000000100080000040000000200200008000000000000000000000000000000004800000000040000000000040000000000000000000000000040000000000000000020000000000000080000000000010000000002800010000000000000000000000000000000000000800000001000000080000000000000000000000000000010020400000000000000000018000000000000000800000200000000000280000000000000000000000000000000000000000000000000000000002000000000000000040000000080008100000000000020000c000000000000004000000000000000000000000000000100200000002000000000000088000000000001000000000020000000000010000000000000000000000000020000080000000008010000000000000040000000000008000000004000000000000000000000000000000000100000000000000000000000000040000008000000000000000100001000000000040208000000000000021080000010000080000000002010008000000010000000004000000000080110000000000002000008000004000000000000010002000000002000008004000000001000000000000004000000000000000000a0000000000000000000000000000000000000001000800000000001400010000000000000000000000000000010000000000000000000000000000000000000000082000011000000000000400000000000000000000000000000000001000002000000000000000000000000000000000000000000000000400800000000000002000008000000000000000000000001000000000000000000000000000004040020000010000000000000000000000000000008800100000000000000000001000000002000001000000440000000000000000080000000000000000000000200000000000000000000000000000000000000004000000000000000300001000000000400000000800080000000000000000000000000000000000000000080000000000000000000000000000000002000000000100200000000022000000000000000002200000000000000000000000000000000000000000800000000400000000000000000000010000000000000000010000000000000000000000000000000000000000000000000000000000000000004000080200000080000000000000800000000000000000000008008000000004000000000200000000000000100000000040000000000000000000000040200020000000000000000000000000100080080000000000000000001000000000002000000000000000000000800000000000000000000300440000000000000000000010000001000000000000481000000000400000000000000000000000002000002000080020000000000100004000000000000010000000000000000000000050000800000000300000010000020000000402800000000000000000000088000000000010100000000000400000000100000000000000042000000000000002000000000000000200800000000000800000000000100080000000000000000000000000000000000000800000000000000000001000000000000000000000000000000000004000000000000000000000000000102020000800000000000000000000010002000001000000000000000000800000000000006000000000000000008000000000000000000000000000000000000000000200000000000000000000206400000400000000000000000000000000000002000000000800000000000000008000080000400000000004000000000000000004400000080000041400000800400a000000800000000000000000000000000000000000000000000000000000000000080000000000000000800100020000000000010000000000000000000000000000000020000000000000020000000000000000040000000000000000000000010808000000000049000008000008002000000000000000000000000000000000000000000020000000000000200000000000000000000000000000000408000001000000000000000800000000001000000000010000000000000000000000000200000002000200000000020000000000084000000000000000000000001000000000100000000000000400002000000180000000000000000000002000000000000000000000000000000200000400000080040000000000000800000000000040000010000080041010000000000000004001000000000001000008800000000000040000040000000100000000000020000000000010000000200000000000000000000000000040000800000000000000000000000080040000000000000000000000000000080000000000000000010000000000000000040040000000000080000000000000000000000000000200000000000000000000008300000800000000000001200000000000000000000010000000000000000000000000000000000000000000000000000000000000400000000020000000000000000400000000000000000000000000000100000002208000000080000000010000001000000000000200000000000000000000000000042000000000002100000000000020000000000010000080000000000000000004000000800000020110000020000000000040000020000008000000008000000000000000000000000000000004000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000008000000010200000000000000000000400000000040010000008040000000000000000000000000000000000000000000000000000080000000400000020000400000000100000000000000200040000000000000000010000000000000000000080000000000010800000010000000080000040000008000000000000000000008000000000000000000000000000140000000000080000000200000000000000000000000000000000000001804000000000000008000000001001000000000000000000000000000000400000008000000202000010000000000000000000000000000002000000000000000020010000000000000000000000000000000000000000000004000000040002200000000100200000000000000000000000000000000000000000000000000000000000000000000002000080000040080000000000001000000000000200000000000000000008000000000000000000000000020000080000000000000000000000004000000000000010000000000002000000000000000000000000000000000000011000000001000000000000010000000004000000000000000208000008000000000000000000000000000000000080000008000000000002000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000020000000000000000000600000000004000000000000000000000000000000800400000000100000000000000020000000000000000000000020000000000000000000000000000080000000000000000000000040000000000000000000000010000080000012000000000000000000000000000000000000000008000000004000000001000000000000000000000000000100000000000000000000000800021000000000000000000000000000000000100000000000000000000080000000000000020000000000000000000200000000000000000000000100000000000000000000000000000004000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000108000000000000000000000000000000000000000000000200000000002280000000000000000800000000000000000000000000800000000100000000000000000000000020000000000000010000000000000000000000000000000000000000c00000000002000800000020000000000000000000000000001000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000040000000000000000000000000000000000004000000000000000002000100000100000000400000000000000000000000008000400080000000000000000000000000000000010000000000000000000200120400000000800000000000100000000000000000000000000000000000000040000000000000000000000000001000000000000000002000000000000000000000040000000000000000000000000010000000000000000000100000000002000000000008000008000000000000000000000000000000000000000000200000000000400000000000000000000000000000000000000000000000000000800200000000000000000000000000000000020001000000000000000000000000000008000000000200000020000004000080040000000000000000000000000000000000000000000000001000001000000000400000000000000020000000040000010000000100000000080000000000000000010000008000000000000000000000800000000000000200000000000000000004000000000008010000000000002000400010000000000000000000000000000080210000080000000600000000002000000400000010000000000000000000000010100000040000040000000000000000000000000100000000000000800000000000000000040402000000000020000000000000100000100002000000000000000000440000000000000000000000000080000000080000200000000002040000002800000000000000020000010000000000000000400000000002000010000000000000000000100008000000000000020000000000004000000080000000000000000000000001000000000200080000000000000020000000100000000000000000001000080000200080000000000000000000000000000c000000200200008000000000000000000000000020000000000000000000000000000000000000000020000000802000000000000000200000004800000000000000000000000000000000000000000000000000000000000000080000000000008000004010000000000000000000000000000000000000000004000000100000000000000000000100800000000000002000000000020000000000000000000000000000000000000000000000000000000008000000000000040018000000000000000001000008080000000000008000000000000000000000000c00000000040000040000000000080000000100000000040000000030820001000000000000100000020000000000000010000000000000000000200000000000000000800000008000000000010000000000000000020000000000000000010000000000000000000020000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000008000000000000100000000000000000100000000000000000000000000018000000000000100000000000000000000001000000000000000000000000002000000000000800000000000000000000000000000000000000000400000000010200000000000000000000000000000000020000008000000000000000000000000000100004000000100000000000000000002000000000100000001200000040000000000000000100400000000000000000000002000000000000000000014000800000004000002000000000000000002000000000000000000000200000000000000000000000000000000000010000000000000000000000000000400000000000000000140000000000000000000000000004000000000000000080800000200000001000000010000000000000002000008000000000000000000000000000001008000000000000800000000000000000020040000000200000000800000000100000000000800000040000000000000000000000000000000000000080000000002000200000000000040000001000000000000000000000000000000000001000042000000000040000000000000000000000000000008100000000000000000010000000002000000200000000000000000000008000000000000000201000000000000020000000000000000000000000000040000000000000000000000001000000040080000400004000000000000000000000000800080000080000000000000000000000000000000000000400000000100000000001000002000000000020000000000000002000000000000000000000000000000000000000000101000000000000000000000800000000000002000000800000400000800800000004000000010100000002000000000000000000000000000040200000000000800000000040000000000000000200000000000000000000000000000000000000200100000040000000000000000000000000000000000000002000000000200000020000040004000080000001000010000000000000080000000000000000000002000000200000400002000000000000000000000000000000000000000000000100000000000000400000000000080000000000800000000000800000800100400000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000040000010100080000002000000000000000000000000000000000020000000000000000001000000000000000000000000000000000000000000000000000000000000000000000020000000000004000000000000000000020000000000000400000000000000000080000000020000000000000004008800000000200000000000000040000000000000000001020000000000000000000000040008000000000000000000000000002000000008800000000001000000000100000000000000000000000400000000000000000000010900000000000002000040000000400000000000000000000000000000000000001000020080000008000000000000000000101000000000000000000200000000800000000000000000010040020000004000000000100000002000000000280000000000004000000000000000000000000010008000000000000000001000100002004000000000028000000000001000808000000000000000000000000000000000000000000000080000000040000100000000000000100000000000040001000000002000000000000000000000000010000000000000000008000000000000000000000008000000000000040000a00000000000000000000000080000001000000000000000000000000000000000000080040000000000000020040000000000000001000000000000000000040000000000000000000000000004000000200020000000000000004000012040000000000000000000020001018000040000000000000400040010008000041000000000000000000000000800000000000000200000000000000800202000000100000000000800020000000000002000000000000000000000400000000000000000000200000000000000080000000000020000000000000000040000000000000000030000000000000000000000000000200000000000000000000000000008080000010000020000000000004002000000010000000000000000000000001000000000000100000001000000000800000000020000000200000800000000000000200000000000000000000000000000100000000000000000000000000000000000000000000000000000001000000000000000000400000000000000000000000040400400000000000000000000000000000000080000000000000080000000080000000000001000000000100000400000000000000020040000002000000300000030000020000000002000010080000000000000000001000000000000000000000000400050000000800000000008000000000020000000000000000000000001008000000000000020008000000004004000000000000000000000040000000000000000000040000002000000000000200400000000000000400000004000000000000000000000000000000000000000008000000000000c8000200000000000000010000000000000000000040000000801000000000000000000000000000000000000000000000000000000000000000000000000001002000000010000000000000000000040000000000000000c00000080010000000001000000000000000000000000000000000000200000000000000000000000000000004000000000000000000000000000000000000000440000000000000000000000000000208000000000000000000000000000000000000000000000000000002000000010008000000000000200002000000000040040000206000000000000800001000000000004100000000000200200000000000000000000080000000000000000000000000000000200000000000000000000000200000000000400000000000000000000000000000000000000400000000000000000000000000000000000010000000000000000000000000400000000000000000000000000002000000000000000000000000000000000000000000000000000000014000000000000000000000000000000100400000000000000000000000000000000000000002000000000000000000000000000002000000000000000000400020000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000200101000000000000020000000020000000000002000000000000000000000000000000000000000000000000000000000000a0000000000000000000800000000400000000000248000000000000000040200000000000000000000000004000000100000000000000800000000000000000000000000000000002a00000000020000000000000000000101018000000000000000000000000000000040000000000000000000000000000000080000000100000000000005000000400000000000000000000000040000000000000000000000000000000000000010000000000000008000210000000000800000000000000000000000000000000000000000000000000400000000000000000000000000001000000000000001000000000010000000000000000000000000000000020000000000000000000000000000000000000000020100000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000020000000000000010000000000000000c00000000000000010000000000000000000002000000000000080020010001000000000800000000000000000000000000000000000001004000000400000100000100000000100000000000000000000000000000000000000000000000000000000000200000000000004000000000000080000000000000100000000000000000022000000000000401000000000000000000000001000000000080000001000000000000000000000000000000000000000000008000000000001000000000000000000000000000000000000000040000000000800000004000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000100000400004004000000000009000001000000004008000000000400000000000000000000000020200000000200000004000000000000000000000000000000000000000100000000000000600000000400080100000000000010000000100000000000000000000000000041000000000002000000000000000000000000000002000002100000000000008000001000000000000004000000000200800000000000000000000000000000000000000000000010000008000000002000000000000000000000000000000000000002000080000000000000000000000001000000000001000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000010400000008000000004000800000000000000000000000000000000000000000000000000000000200010000000020000000100010000000001000000000000000000000000000000000000000000000080000000000000080000000000000000000000000002000000000000008000000000000100000000400002400000000600800000000000000000000000000000008000000000000040000800000000000080000000000004020000000000000000001000020000000000000081000000000010000000000000000000000000000000000800000000000000400000000000000000000000400000080000000000000000000800000000000800000000000000000000000004000000100000000000000000000000000000000000000000000200000000000000000000000000000000020000004002004000000000000100000800010000000020400100800000000080000000000000000400000000000000000000000000000000000000000000000200000000400000100000000000000000002000000000000000000000002000100080000000000000000000400000000000000000001000000800000000000000000000000840000000000800000000a00000000000000000000000000000000000000000000020000000004000000004000200000000000000000000000010000000000000000000000000000000000010081000000000000000000000000000000000000040000020000002000000000000000000000000000000020008020000400400000000000000000000000000000000000000000000c000000000004000000100000000000100010000000000000000800000010080000000000000000000000000000400000000000000000000000000000000000200000000000000000000000000000000000000000000008001000000000000000000000400000000000000000000080000000004100000000000000000000000000000000000000200000000000008040010000000000000000100000000000000000000400000000000020000000000004010000000000000000000000000000008000000000000000000000000000000000000001000000000008000000000000000000000000000000000002000000000000000000000000000000000000000000000400000000000000000000000000002000000000000000000000000020000008000000000000000000002200000000000000000000040000000000000010000000000000020000000000080008000020000000040000000000001002000000000000000000000000000401000000000000000000000000020000000000000000000000400000002000000001000200000000000000000000000400100000000000000000000000000000000000000000000000000000001800080000000000008000000180400000000000000000000100000040000010000000010000000000000000000800000000000000088000000000000200000004002240000000000000020000000000000000024000000000000000000000000000000000000000000000000000100000010000000000000000000000000000080080000000000000000000000000000001000000000000000000040000800000000800000000000000000000002000000000000000000000400000000200000000000000000000000000080000000104000040080000000004000000000000000000020000000020004000020010000000000001000000020200000000400002008000010000000000000040000800000008000000000000000000000000004000000000004000000080000000000000000000000000000020002000000000200000000000000000000000000000000000000000000080000000000000000000000000000000000000000020000000000000004000000000000000000000000000000200408000000000000200000100000010000000000060000000000000000000000000004000000000010000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000040020008000000000000000000000000000000020100000080000000000000001000000000000000000000000000180008000000000000000000040000000000000000000000000000000000000000000000000000000200000000001000000000400000002000000000020000000000000000200800800000000400000000000000000000000000000200040000000000000040020000000400002000000040000000000000000000000000000000000000000000008000000000000000000000000000010000000000000000000000000000000001000000000000000000000020000010000800000000200000000000000040000000000000000000000000000000020000080000000000000000400000000010000000000000000200000000000000000000000000040000000000000004080000010000100000000800000000000000000000000010000000000000000000000000000000400000000001000000000000000000000002000000000400000000000000200000000000000000001000000000000000000000000800000400000001020200000000000040000000000008004000000000000000000000000000090004000000108000000000008000040000000080400000000000040000000000000000080000000000000000000000000800000000000000000000000000000000000000000004080000000000100000000000000000000000000000000100000000000000020000000000000000000000000020002000000000000000000000000010000000000000040000000000008800000000000000000000000000000000000000001000000000100040000008004000000000000000000000000000400002000000000000000000000000000000000000000001040000000041200000002000000410000000000000000000000000000000000000100000000000000000000000000000000000000000000010080000000000000000400000000000000000000000100002000000000000000000000800000000000000000000009000002000000000010000800100000000040000000000000000000000004002000040000002000000490000000000000200000000000040004000000000000000000000000000000000000010009000000000000000010080000000000000000000008000000000000000000000100000000000000000000000100000000000000000000000000000000000000001000000088004000000008002000000000000000100000000100040000000000010020000401000000000000000000000000000080020000000000000000000000000000000000000000000002041000000000000080000000002002002000000000000000000000000000000000000000000000000000000000000000000000000000000000080001000400400000000011000000000001000000000000000000000000000800004010000000200100000000000000090004000080000800000000000000000000000000000000000000000000010000000002000000000000000000000000000000000004008000000000000000008000000000000000000000000000000000000820000200001000000000000000000002000000000000000200000000000040000000800000000020002000000400000400000000000010000000000004008000000000000000000000000000000800000000000000080000800000080080000000000040000000000000000000000000000000000001000000000000000800000000000000010004000000100000000000000000000000000000000000000001000200001000800000001000000000000000100000000000000000000000040000000000000000000600000000000000000000000000100000000000000048400000000000000000000040000200000000000000020000000000000000000000000000000000000022000000000000000000000000000000010000000000000000008000000000000000000080000000000000000000000000000800000200100000040010000000000000000008000000000000000080000000012000000000018000000000000820000000000004000000010000000000200000000040000000002000000400000000000001000000000408000000000000000000000000000000100000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000800000100000000000100000000000000000000000200040000000000000000400000000000000000010020000000008000000000000000200000000000000000008000000000000800000044000000000000010000000000002200000000000200100000000000000000000000020410000000020000000000000000040000000020800000000000000000000000000000000000000000000200000000040000000000000100000000000000400020000080000000000000000001000800000000000008001000000000000000000000000000000000000000000000000800000000802010090000000000000000000000000000000000000000000000000000000040010000000000000002000000008000088000000000000000008000000000000000000000000000000060000400000000000000000000000000000000000000000000040018000000000000008000800000082020000000000000080040020000000000000000000000000000000000000000000000040000001000000002000000800000000000000000024000000000000400000000000000000000000000000800000000000000000000000000000000200000000000800040000000000000800040000000000000000020000000000000000000008000000000000000000000080000000000010000000000000000000020020000000000000000000000000000000000000000000000020001000010000000808000000000010000000000000000000000200000000000000000000000000400000008000000000000000000000900000000000000400000000000080000000000000200000000000000000000000800000000000000000000000000000000000000000000000000000000000000000104000000000001000000002000000000000020000000000000000000000000200020000000000000080004000000000060000000000000000000000000000000000000000100000000000001000004000000000000000000000000800000000000000000000000002080000008000000080000000000000400000000000000000000008000000000000000000000000000004000020000000000002000000000000000040000000000000100000000000000000000000000000000000000000000000000004402000000002000000000200000000200000002004000000040200100000000000000000000400000000000000000000200800000000020012000000000000000000000000040000000000100000000000000000000000000000004000000000000000000000000400020000000000000000000400000000000000000000000080000000000020000004000000000000000000000040200000000000040004000500000100000000000020000000000010600000100000000020002000000000000008000000000001000000200000000040000000000208000000000000000000000000000000000000000002000001000000000000000000000000000000000400200000000000080000000800020000000002000000000000440000040000008000000000000000004000000000000000000000000020000400040000080000001880010002000000000000000010000000000000000000000000000000000000000000000000000000000000000001000040010000000000000000000000000000000000000000000000000000000000444400000000000020000000000000000000000000000000000000000000010000000000000000000000000000000020020001000000000000000000000000004800000000000000004000002000000000000000000020000008000000001000000000000002002000000000008400000000001000000000000000000000000000000000000010000000000000000000000000010000020000000000000000000000020800200000000000000000000000000000000000000100400800800000000000000000000000000000000000800000000100000000000100000020000000000024000000000020000000000000080000000000000200000000000040000000000008000000000000000100080000080010000000000008000000000000000000000000000000008000000000000000100000000000000400000000000000000000400000000000100000000000000000000400000000000000208000000080300000000000000000000400000000000000000000000000000000000000022000000000010000000000000200000000000000000000000000000000000000000000000000000000021000040000000000000220000004000000002000000000000000000000000000000000000000000400000000000000000200008000000080400000000000000000000000002800800000000000000000080000000000000000008001000000000000000000000000010000002000010000000400000000400400100001000000000000000008a0400000000002000002000004400100000000000000002010000200000000000000000000000020000000000000000100000000008100000800000220000000000004010000000080001040000400000008000000000480000000000000000000004000400000000400000000000000080000000020000040000000000000008000000000000000200000000000000010000000000000008000000000100000000000000000800000000000000000000000000004000010000004000000004000000000000020000000000008800000040000800100000000100000000000000000000080000000000000000080000000002010000000000000000000000000000000000010000004000000000008000000000140000000010000004000000000000000400000000000000000000000400000000000000000000000000000000008000002000000000000000000008000000000000000008000000010402000000000000000000000000000000000000000100002000000000000000000000000000000000000000000000000100000001000000000000004000000000000800100000000000000000000000000000000000000000000000000200000000000000000000040000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000008000000000000000000040001000080000000000000001000000000000000000000001000800000000000004000000000000000000000000000000000010008000000200000000000000000000280000000000000002000080000000000000080002000004000000202000000000000000000000000000000000000000000000000000000000080000000000000000000000000000020000000000000000000000004802000000080000400010004000000000000000000000004000400000000000000000001000000000000000000000000400000000000000000000000000000000000000008004000000010000000000000000000000001000000000000000000000000000002000000000020000000000000002000000000200000000001000000000000000000000400000000000000400000400020000802010000000000008000000000000000000400000000000000010000800000001000000000000080000000004000400000000000000000000010000000000400000000002000008000000040000000010000000000000000000800000000000020000000002000001009080000000000021000000000000000000000000000000000002000000280000080000000000004000000000000000000000100000000000800000000000000000008000000000000000000000000100000000000400000000000000000000000000000000000020000000000000000000000000000000000000000002000000000000010000400000000040000000000008000000000000005000000000000000000000000000000000028000001003000000080000000080000000000000000000000000000000000000000000000000000000000000804002000000000000008000000020000000000000000000000000100000010000000000000000000000010000000000000010000000000000000000000000080000000000000000001000800000000000000000140000000000000000010000000000000200000000000000000000000000000000000140000008000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000a000100010000020000000000000000000200000000000000000000001000000000000000000400008100000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000004000000001000000000440000000008000000800000104002000000000002000000000000000000000400000000000000000000000000000002000000000010000000000000010000000000010001000000000000000000000010000200000001000000001002000000000800000010000000000000000000600000000000000100004000000000000000000000200000000000000180000000008020500000000000480000000000000000004000000000000000000000000000000000000008000000000000000000080000040000000000000004000000000000000000804000000080000020090000000400080000000000000080000000000000010000000080800008000000000000810000010000000000000000000040000000004000000010000000000001000004000020000100000000001000000000000000000000000000002000010020000000000000000000000000000000008000000000004000000000010000080000000040000000000008000000000000000000401000080000001010000000000000000000000020000000001100008200000041000100042000080000000002000000000000000000000000000000000000000000000000000200000000000400000000000020000000000000020040000000000000000000000020000000000800000000080000000000000000000000000000010004000000000000000000000000000000000000000004000000030000000000000000000000000000000000000000000000000000000000001080000000000200022000000000000000000000000000000200000010000000000100000000000000000200000000000000000000100000000000000400000000000080000000000000000000000000020000000000000000080000000000800020000000000002000000000420001000000000000000000000000000000002000000000000000000000000000000000000000000000000000000040000008000000000020000000000010040008002000201000000000000000000000001000000000000000000000004000004000020000000000002010000000100000000000000004030800000000000000000000000004000000000000000040000002000000400000000000001000000000004200000200000000000000800020000000000000000000000000000000000010000000000000000000800000000000020410000010000000004000000000040000000000080008000000000000000000000000000000000000000000000000000101024000000000008000000000000000002000000000000200010004000000100002020000000000002000000000100000020000001020000008000000000000000200000000000000000000040400000002000100000200000000000001200000000000000000000000000000000000000000000000000000000000000200000000008000000001000001200000004000000000000000000000000000000000200200000000000000000000000000801800000000000000180000000000000000000004400000000080000600000080000200000000000002000001000000000000000080000003001000000000000400400000000001800000000001000000040000000000000100000000000220000000800240a008000000001000000000000000000000000006001000100100000401000000000000004000200000100800000000000000800000000000002200000000000400400000000000000000080000002000000002000000000000400000010000008000000000000000000810000000000000400000000000000000000000000000000000010000000000200000102000000800000000000022000000000000080000000000000000000000000000000000000000002000000000002040000000000400000000000000000000000002000010080000040000008000080000000000000040000000000000000200000000000200080000000010000000000000000000000000000000000020000008000000000000000000000000000000000000000000000001000000020000000000000000000000808000000100000004080000000000000000000000004000000000000000002000200000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000400000000000010000000000000000000000000002000002000000080000000000000000000000000000000000000000000000000000000000008010000400200000000040000000000000004008000000040000000000000000000008000000000000000000000000000000000000000000000000100000000000000000000000000080000000000080000020000000000000000000000000000100000000000000010000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000008000000000000000000000000000000000000001000801000000000000000000100080000000000008000800040000000000000000000000000000000000000200000000000000108000c000000008000000000008000000000000024000000000000000000000000000000000000000000400000000000000000000000000000000000000400210000000000004000000000000000000000020000000000000000000000000800001000402000000000000400000000000000000000000000000000400000000010001000804000000200000000000800000000000000000000000000000000000000000000800000000000000000000000040000000000000000000010000000000000000000000010000000000000000000002012000000010000020000000000800400000802000000000000000000000000000000000000000000000000000000100000000000000000000200000000000000000200008000000000004800000014001000000000000000000000000040000000180040000002000000000040000010008000000000000000000000000040000000000000001000000080080000000000000040000000000000000000000000800000000000000000000000000020000000000000020000080080000000000000000000000000000000000000000020000000004000000400000000000020000000000000040000000000000000000100000000000000000000000040000000000000000000000800000000000000101400000000000000000000000000400000004000000000000000000000000000000000010000000000000000000000000000000000000000000000000000004400000000200040000004008000000000000200000000000000000000000001000000000000000000000008000000204000400000000a0000000000000000000000000200000000000000000000080000000000000000000000000000040000000000000000010004000000000000000000000000000000000800000400000000000008000200000000020200001000004000000000000000000000000000002000000020000010000002000000000000040000000002100000000000000000000000000004000001000000000000000000000000040000000400040000000000000000000000000000000000004000000080000000000000000000000000000000000000000800000000002000040000000000000100000000001120000000000010400040400000001000000000000200800000000000000000000000000008000200000000020000004000000000000000000000000020000020000000000000000000001000000000000000000030000000000002000000000001000000000000000000800004000000000000000000080000000000000008000000000000000000002000000040020008000000000001000000000008040000000020000008042000000000000000002000000040000001000000000001400000004000000000000010000000000002210000804000041000000000100000000000000000000000008010000100000000000080400000000000080000000000400000020000000000000000000000000100010000040000000200000000000800800000000008000000000000000000000000008000000000000000000000080080000000001000000000000000100000000000000000000000008000000000000000000005000000000000000000000000000000000000000000000000000000000000000800000400001020108000000000000004000000000000000020000000000000020000000000000000000000000000000000000000000000000000040010200000000000040000000000008010800000000000000100000010000010002000000000000000100000020400000808000000000000000000000008000000000000000000000000000000000000000800000000000000000400000000000000000000000004000000000000000000000010000004000400000100081400000000000000000008000200000000000000000000000200000000000000000001100000000000000000000000000000000000120000000000002400000200000080000000000000000000020000010000000100000100000000000000000000000000000000400000000000000000080000000000000000000000000000000000400000000000000000000000000000000020000000000000000000001000000000000001000040000000000040000000000000000000000000000000000000000000000001000000000080000000010000000000000000000000000000000000000000000000000000020000000000200000000000000200000000000000000000000000000000000000000000000000000080004800000000800000000000000080000000000800000000000000000000000000000000002000000000000000000000000000000080000000000000000000000000000200000000000000000000000000000200000000000000002000000000080000000000040000000000800000000000000000000000000000001000000020080000000000000000000000000000000000010000002000000000000000000000000000000000000000020002020000000100000000000000000044000000000008100000010000080000000000000000000000000000000000000000000000000020040004000000000000010000000000010000000008000000002008000000200000000000000800000000000000008000000100000000000000008004000020000000000000000000000000000080000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000002000008100001000000000000000001000000000000020000040000002002000000000000000000400000000003000000000000000000000000000000000000040000000000008010000000004000000000000240000000001000000000000000000000000800000008000000000000000000000000010000000800040000000000000002000000000200001000000000010000000040200000000000800000000000000000080000000000000004000000000000000000000000000000000000000000002000000000000000000000080000000000060000000000000000200000000000000000000000000020000068000110000004000020400008000000200001004080000000000000000000000000000000000000000020000000002000000000000000000000000000000000008000000000000000000800000000000000000000000000100000000000000000001000000000048000002000000000000000000000002000000200004000000080000000000110000000000000000000000000000800000000000000000000000000000000040000020000000000000000400080000000001000080000001200000000000000000000000000000040002000000000100001008000000000000000000002400000000020000100000000000000010000000000000000000040000000010002000000000000002000000000000000000000000000040040000000000000040000000000000000000000000000002000000020082000000000020008000000000000000100040000000000040012000004000014000000000010000000000000000000001000000002000000000000010000000020000000000000000000000000200200001000000000000000000000410000010000000000000000000000000020000000000000000000000000000001000000000010000004000000000000000000000000080000001000000000000000000000002000000000000008000000000001200000000000000000000000000000000000800000000000002000000000400000000000400000008000000000000008000020000000000000000000000000000000000000000000000000000040000000000000000000000000001000000000000000000000004000000002000000000000000000000000400008000000000800000800000020000000000000000000000000000000000000000000400000000008001000000000000200000000000000000400000002000004420000000008000000000080000000000000008004000000000000000100000000080000000000000000000000000000000000000000000008000000000000000000000000000000000002001000000100000000000000000400000020000001000000000000002002000000000002006000000000000000000000000000000000000001000000000000002000000400080000000008010000000000000001000100040000020000000000002000001000200000000003000000000000000000000800000000000000000000000000000000100000000000000000000400000000008000000000000000000002000020000000000000400008000000000000000000000000000000000000000000000800000000000000000200000000000000000000000800000000000000000000000000000000000000000002100000000000000000000020000010000000008000000004000000000000000000000000040001000010000008000000000001000000000000000000008080000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000080000000000000000080000000000000000000000020020000000000000000000000000004001000008000000404000004000000000004014000000000000000000000040200000000000004000000040000000000000000000000000000020000080008000001010000000000000000008000000040000000000000000000000000000000009200000000000000008000080000004000000000000000002000000000000000000000014005000000000000000000001000000000000000080020000000000008000800000000060000008040004400000008004000000000000010000000000000002000000082080000000000000000000000000000000000000000000200400060040000000001000100000c00000020000000000800004080000000000000000202000000000000000040000000000000400000000000000000000000000000000002000000000000000000000000000008000020000000001000000000000008000000000040000000000000200200000000000000000100000000000000000000000000000000400000000000000000000000000001000100000000000000000000000000000002000000000000008000000000000000000000000000020000000600000000008000000000000000000200000400000000000000000000000000000002000000000000200000008000000040000004000000100000400000000000000000000000000080000000860000000200000001000200081080000000900000000200100000000500000080000001000000000008200003000000000080000000000000000000000010000000400000000000100010000000040000100000000000002001000000000000200000000000008000000000000020000000000004100000040000000000002000000004000200000400010020081000002000080020000000000900080000000000010005002100000000000000000000000000000600100200000800000000002000000000000008c0005000000100010000000000040000000000000000000000000080200000080000000000000000000000000000000000000180000000000000200000000008000000000000000400020002000000000400000000000000001000000000000000000000000200000040000000000000000000000000800000000000000000000000000000000000000000808008000000001000000110000000000000000000000000400000000000000000002080000000200000000000000000000010000000080800000000000000000000000000000000000000000001000001000000000000000000000001000004000000000000a00000000010800000000000400000000000000000000000100000000100000000000010400000400000082000000000000000000080002000100000200000000000040000000000000200000000000000100000000000000000a000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000400000000080040000000086000000000000000040000020001020000800000000002000040000008000100000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000100008000000000000000000000000000000000000000000002000000000000000008000000002000000000000000000000000000000000000000008000000000000088000000000000000000000000000000000000000000000000000000000000000000040040000100000000000000000000000000000000000000210000200000000000000000000000000100000000000000000120000000001000002001000000001000000000010000004000000000021000000000000100000021000000000001020001000000000000000000000000000400000000000000200000000000000000000000000010000000000100800000000100000000000800000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000200102000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000004000080000000000000000000000000001000000000000000800000000000000000000000008000100000000000220000000000000000000010200000000000000000000000000000000000000000800000000000080000000000000104000000000000000000108000000000000000000000040000000000200000000000000000000000000000100000000000000000060000002000000000000100000000000000000000000000000000001000000000000000010000020002000000000000000080000440000000000010002004000000000000000000000000000000020000000000000000000801000000000400004000004000000800000200000000000040000000000402000000000000400000000000000020000000000000000804002000000040000000000000000000000000000000000000000000000000000000000004000200000000000000200000002000000000000000000000200000000000000000000000000000000000000000000000000000000000008000080000000000000200000000010000000004000000200200000000000000200000004000000002004800000000000000040000000102001000000800000000800000000000000000000000024000004000000000000400400000000000001000400000000a00002000000000080000000000000004000000000000400800040000000000000000200080000040800000000000000000000000000000000000000000000000000040000400000008000801100000000000200000000000000000000000000000004000000000000000000000000000000000000000002000000000000800000400000000000000000400000000000000000000000000000000000000100000010000001000000000200000000000000000000000000000000000000000000000001000001000000000000000002000000000004000080000000800000400100000200200000000000000000000000010000000000000000000000000000000000000000000010000000000000008000000000000800800100100000000000001000000000000000000000040000000000000000000000000001000000000000000000040000000000000006000000000000000000800000010000000000000200400000000000000000000000000008000000000000000000000010000080000000010000000000200000000040000000000000000008000000000000000000000000000000000010000000000000000080000000020000000000000000000000000000000000000000000000000000000010000001200000000080001000000000000401000000000000000000000000000000002000000000000000000000000000000000800000000000000000000000000000000020000020000000000000000001000000000000010000000000000000000000800000000000000000000000000000000000000001000008000000000000000800000000000000000000040000000040000000000000000000000000000008800000090000000000000000000000000000000800100000000000060000000000000400000000000000000000000800000000000000000000000000000000800000000000000000000000000008000000000004000000000000000000000000000000000000000000000000080000000000000000000000000000000004000000000000000000000000200400000000000000000000000000000000000000000000000a0000000000000000000000040000000000000000000000100000008008010000010000000000010000000000000000000000404000000000001000000000004000000000020000000000000000000000000100100000020000000000000000000000000000000000000000000040000010000000080000000800000000000800000000000000000000000100000080040802000040000000000000000000000100000000000000000000000010000000000000000000050002000000040100000400000000000000000000000000000020000000000000001000000200400000000000000000000003802200000000400000000010000000002000004004000000000000000000000000000000000000000000000000000000000000008000000008000000000000000000000000000008000000000000004000000000800000000000000000000000000000000000400800000000000080000000080000000000000000000000000010000001400000000000001000040000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000004000080000002000400000000000800000020000004000004000000000000000000002000000200000002000000000000200004000000020000000000800000400000000000000000010000000000001000000000000000800000202000000040000000000000000000000000000000000004000000000008000000000000000000000008048004000000004000a200000004000040000000000000102000000240020000001000000000020000000000000000000000000000000000000800000000800000000000012000000000010400000000020000000080000000000000208000000000000000008000000000000000040000000000000000000000100000000001000000000000000000000001104000000000000000000000000200400001000000000004800000000000000000000000000000000000020000000010008000000000120000000000000000000000000040000000000000000000000000000000000a00000000400000000000000000020012000000000000000000000402002000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000020010000000800000000000000000000000080000000000000000001000000000020000000000000000008000001000001200000000000000000000000200000000000000000000000100000000000000000001000000000000000008020000001000400000000000100000001000002000000000000000010000000000000100800000000000000000000000000000802200000080000000400000002000000800000000000000000000014001000040002000004000000000000808200000000000000000000000400000000010002040000020000020000208040000001000000000000004000040000000000000000000000010000000000000000000000000000000000000000000000080000000000000000000000000000000000400020000000000000000040020002000000000000200000004000000000040004000000000000400000000000000000000000100000000000000000100014000200000200000000000000800040000000100000020000000000800000000000000000000000000000000000000000000010000000002002040000000000008000004000000000400030000000000800002000000000000000000000000000000001000000010000000000000000000000000000000000000000000000000000000000000000080000000000002000000000000000000090000004001000000009000000000000000000000000000000010000000200000010000080000000000000000000000000000000000000080000500000000000000400080000000080000000000200000000000000040002000000000000000000000000100000000000000004000000400000000000000800000000000000000000000000000020000000000200008000000000c0000100000010000000000000000000000000080040018000000000010400000200010000000000000010000000000010010400001800000000000000000000000000000000000000000000020000000000000000000001000800044400000000200000000000000000000000000000000000080000000000002000000020000000000000000000000000000020000000000000000000100000000000000000000000000000000000800000000000000000000000800000000000000000000000000000000000000000000000800004000000080200000000020000000000000000000000000000000000000000000000020000000000000000100010000000000080000000000000080000400800000000000000000000000000000000000002040000000000000004000000000400000000040000000000000100000000000000008000000000000000800000000000084000000000200000000801000000000000000040000000000000000100000000040000000000000000000020000000000000000000000080000040000004000000000000000000000000000100008000000000001000000000000800000020000040100000001000000000080000000000000000000008000000000000800000200000800000000000002000000040000400001000000000001000000000c020000000022020000000000200000000000000000004000000000000000000000000000020000000000000000000000008000000000000000000000000080004000000000000000000000100000000000000000000000000000000000200000040001000000800000000108000040000000000000000000000000000008002000000040000040000100000000000010000000000000100000000000000000000000000000000000000000000000000000000000000010010000c0088000000400000000008000000000000004000000000000002000000000000000000000000000040200000000000010000000000001208000000000020000008000000000000000000000080004000000000000000000800000000000008000000000100010000020000000000000000000000000000000000000000000010000000000000000000000100010100000000000000000000000000002000000000000000000000000004020400000000004000000000000000000000000080000000400000000000000000000000000000000000000000000300000000000000404000000000010400000000000010040008000000000100000000004000000000000040000000000100000000000000000801000000004000000100000000000000000000000000000000000000800000000000000000c00000000000000002000000000000100000000200000000000000000400000000000000010000000080000080008004000008200000001000040040000000000000000000000000000000200000000000002000000004000200000000000000000000004000000000000000000000200005000000000000000000000000000000000000100000000000000100080000020002000000000008000000002000000000008000000400004000000000000000000000000000000000000104002080200000002001000000000100000000808044082008000000000008040040000000000100000000001020000000000480008000000000000000400000004400000000000000000000000002000001000000000000000000000200004000000000000000000000800010000000004000000000000000000020000000000000004000000000000000000000000000000000000000000000000000000000000000000000008000000044000000000000000000000000000000000000000000000000400000000200008000000000000080000000000000000000000800000000000000000400000000000010000000000000010000040000000000000000000000000000000000002000002000001000800000000000000600000000000000000000080000000001800028000000004000000010000800003000001104000000000000000004010000000000000000000000200000000081200000000000000000000100000000000000000000001000000000000020000000000000000000020000000800000080000000000000000000040000002010800000000800000000001000000000000000010001000000000000000000000000000000000000040000000000000400000000000000000040000004000020000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000081000000000000000000000000000000000000000000000000000040000000000000004002000000000020000000000000011000100000000000000000000800000001000010000000000000280000000000000000000000000002000000000000000000020000000000002000000000000020000100000000030000000000000000000000020000000000020010000200000000001000000000100000000000000000000000000000000400000000000008000000000000000400000000000000020000000000000000a01004000000008000000000000000000000000000080200000000040000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000002000000000200800000000000000040000020000100000000000000000080000010000000000120000000000020000000010000000000000000000002003000000000000000000000010000000000000041000400000409000000000000008000000000000020000020002000000000000000200000000000000800000000000100000000000000000002000000000000400000000000000000000000000002200000000000000000000000000000000000000000000000402000100000000000000000000020000080000000008000008000000200000000800000800040000000100000000000004000000040000000000000000000000000020003000000000000000000000000080000004204000000000000800000000000008000000000000000000800000000000000080000020000000010010000000400000000000200100180000400040000000002000000000000000020000000000000000020000000000000020000000000000000000000100080000000000010000000000000000000000008000001000104000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000008200000000000000000000000000000000000000002000000000000000000000000000000008000000000000040800000000000000000000000000420000000000000000010000000008002000000100000000000000000080010000000000000000001000000100040000000000000000002000000000800000000000000000000000000000000000000000000100000020000000000000200000000000000000800040000000000000200000000000000000000000000000010000000000000000000000000000000000000000000800000000000000000000000000400000000000000000200000008000800600000000000000200000400000100002000000000000000000000000084002000000080000000000800000000020020000000200110000000000000000000040000002000000100000000000020000000000400000000000000000000000020000000002000040000084000000000000000200004000000a0000002000000020000408002410000000000000000000000000800000000002000000000080000000001000800000000020000000002000000200000000000000000000000000000000000000000040004000000000000000200000000000000000008000000000000000000004000020000000000000000000004000000000000c0000000000000000420400080000020000000000000000000000000000000000200000000000000008000000100000000000200000000100010008000000000000000000008000000200000008000000000000000000000000100000009008040000000000000000400000000000020000000000020000000000000000000000000000000000020400000000000000000800000100000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000004001000000000000000010000020008408000000000000000000000020000000000000100000000000000000000000000000000000000000000000240800000000000000000400000010003000010000000000000000121200000040004000000000000000080080000000010000000000000008000000000040000000000000000000000000000000000000000000024200000000020030000000000002000000200000000100000000000000000020000000000000000000418000000000010040000200000010010000000000000000000000800000000000000000200000000000000000000000010000000000000040000100000000000000000000000800100000000000800000000000000000000000000000080000000000000000010000000000000200000000000000000000000000000000000008020400000400000000000040000000000040000000800000000000000000808000000000900000000000000000000000000000000004004000000001080000001000000004000000080000000000000000000000000000000000002000000400000000000000020000000000000001000000000000000000000040000000048000020000000804000000000080000000000000000000000000000000000000000000000000008002000000000802000000000000040000000200004001000000080000000900000000000000000005000400000000000002080000000020000000080000001000000200000000000040000000010000000000000000000000000080000000000000008004002000000000001000000000100040000000100000001100000000000001000200000000004000000080080800001000000000800080000000002008100040000401000400000000000080000400000000000000000000000000000000000000000000001100000804000020000010500000808800000000800000100000000000000008000000000100000000020000000000000000080000000002000000000000080000000000090000000000000000000000000000000000000004000000000010200020000000200000800200000000010000000000000000000000000000040000000000000000000000000000000800000000000000000000000020000000000200080000400000010000040000000000000000000000000002000000280000000000000000000000000000000000000000000100000000000000000000001000000020008000001010000000000000008000000000000000000000000000006000080000000204000100010420021000000100000200000000800000000000800000000000000000000000000000000002000000008001000000000400000200000001000000000200a0000100000000001000000000000000000000000000000000000100000000000000000000400201000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000004000000000004000000000002400000000000008204000000000000000000000000000008000001000000000100200000000000000000000008000000000000000000000000000020000000000000002001000000000000800000040040001000000000000000000000102004004000000100000000100200000000000000000000000000100000200000000000000000020c002000000000000000000080420000000000000008000000000100000020000000000000004000000000000000000000000000100004004200200240000001000002040000000080008010000000001000000000000000000080000000000000008000800000000200000000000000004000000000088002000000000000000040000000000000000000000000000000000000000000000000000001020000000000800080000080580010000000040000000000080000000000100000000000010000000200000000000000000000000000000000080000000000000000000000040000000020800002004000000000000000000000000008000001800040020000400080000080000000000000000000010402300200010010000000000200000000000000c00000000200100001000000000000000000000000000000000000040000080000000000000000800200000020000000000000040002000000000000400000020020000000000000000000020000000001000000080000004004000000000010400000000000000000080000000000600040000002002400100000028008020000011001000010000000000000000080000200080000000000000000000208000000000008020000400000044000000002001180100000000020000010000000002000040000000002400021000000000040000400200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000400000800040000010000000000000840000000000100000000000000008040000000008001200000000000000000000000000000000000000804000000000000010000000000002000000000000000000000000000000000000400000000001000000002000000001000000000000080000000000000000000000010000000000000000000000800000000000000400000000000000100008000400000000000000000000000002040000080000000000000000020000000040000000000000000000000000000000000100000000000000000003000000000010408000000040000000001000000000000000200000080000010000400000000000001000000000000090000000000100000000000000400000440000080000000000000000000000000000000000400000000000000000000000000000000000040000000000000020000000000000000000000000000120000000000000000000000000000100000000040000000024000001000000000100000000000000000000000004000000000000012000000200001048800000000019000000000000000000080000000000000000000000000000080020000008000000000000000000000006000000000000000000000000000010008000000000000010000000000000000000000000000000810000800000000000008000000000000000000000000000000000000010000000000000000104000080004000000100000000200000000000000040000000800400000000000000000000000800000000000400000000000000000400000001000201000000000000200008001000000000000000000000000040000080000000000000000000000000100000000000000040000000000000000000020000000000000000000001000488000000000000200000000020000000000000000000000000200000100000000020800000000000000000000000000000000001800800000020000000000400000000000000000000000000000004000000000002020000000040000000000000001008000004000000100000000000000000020000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000000000000000020000000000000000218000000008000000000400000000000000000400000000403000000080000000000004000000000000000000000000000000000001000000000010004040000000000800000000000000000000000000000020000000000000000004010000000041800000000000000000000000000008000000000000080010000800000000000000000000000001000400000000000000000000000000020000000080020000000000000800040000400002000c80000004400000000000000000010000008000000000000010000000100008000000000000000000000000000000000000000000008000080000000020000400000004000000000000000000000000000000000000000008000000000000040000000000000000001000000400000000000022000000000000200000000000200000000044000000008000000000000000004000000810000000000000002000400000000000000040000020000000000000000000000000080001100000000000000000009800001000000000000000000000000040000000002000300000000200020010010000000000000000400000000400010110000000000000400000000000000000508000000000080000000400000000000000000400000020000000000080000000000010200000000000040000000000001100000010000200010000040000400000208000800000000000000000008000000000000042000020000000100004000000000000010000000000000000000002000000008020000880000000000002600000000000040000020004000000001010000000000004000000000000000000000000000400008008000000000000000000000400000010000000000000000000004020020004000000000000000000000400000000000000000000000000000000000002010002000000000000000000082008000000000000000000000000000004000000000000000000000000000040000000040000000000100000000000000002200000000000000400000000000000000000002040000000004000000000000000000000000000200000000000000020000000000000000000000004000000000002000000800000002000080000000000000000000800000000000000000000200000080000000000000000000100000000000080100000000000000000001000000000000000000000080800000000000200000100000240000000400020000820040000000000400000000000100000000000000200000000000000002004000008000000000000000010002000000000000000000200000000000400010000000000000400000000000000001000000000000000000000000800480000000000208008001200200800002000000100001020000001000000000000000000000000100000100000001400020000000080000000000000080000000000000000400002004000000000000000000000000000000000000000000000000000000002000000000001208000400000001000000004000000020100000000000000200200020000000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000100020000000000000020000100000038000000000002001000000000002880000000000080010020000000000000000000048000000000090140000000000000000000001000002240800008000000000008008002000000000000000000000000000000000000000010080000000000000000000044000040000000000000000000000000000040000000000008000000000000000020000000040040000210000000008000000000004020020000000210000000000002000100000000000100000000000001000000000000000000000000209000000000008004001000000000800040000000c000000004801000000100000000000000000000080000000000000000804000000020000000000000000000000000000040000000000000100400810000030001004008000040a00000000008000080000000000000040000008000000000000000000000000000000000000002000004000001000400020000000000000000000000000040000000000000000000008000000300000000000000000000000000000000000000001084000000000000100000000100000000000000000100000100000000c0000000000000200200000000040000000000000010000000000000000000000020000000000000000000000000000000000000000000200400000001000000000080000004000000008000000002000000000400000000004000000000000040000000000000002000000000000001000004000000000000000400000000000000000000010000000000000000a00000000040000000020000000000000000000400000000000000000000800000000002040000000002000000000000000000000000000000000000001000000200000000000000000100101000000000000820040000000000001004000000008000000000000000400000000008020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000400000000000020800000000000000014000000000000000000000004000000000000000000000000000004000000000000000000000200000000000000000100000000000000004000000000000004000000000000000020000008000000000000000000000402000000000000000000000000000000c0000000000000000000000000000000000000000200000000000000000010000000000000000000000000000000020001000000000000000000020000000400000004000000000000000000000000000000000000000080000000000000000040000000000000000000000000000000040104040200000810000100000000000020000000000002000000000000004001002000000400000000000000100080000000000000004000000000000002000000000000008000000000000000008000000000000000000000000000002000000000000000402010000002044000000000000800000200000000000000001000000000000000000000000000000000000040002000001000002000000000000000000080000400001000004000001000000000100000100000000000000004000000000808080000000000008000000002000080000000000404400000000000400000000000001002000000000200010000002000000008000000000000000010000200000000000000400000001100008000000000000000000404000000000000000000400100040000000000000000000000000000000020000000000000000440000000000800000200000000200000000000000000000044000000000000400040000000000000000000000000000000000000004000000800000000000000000000000000000040000080000000000010000000000000000000000000000000000000000000000000000000200000000008000000000000000000000100000000000000000000000000080000000000a000000c000000010000000000000040000000000000000000000000200000002000020000410020003000000001000000001500000000000000000001000000000002004000000000000800000000008008000000001000000000000000000000000000000008022000400000000000000040000100000000000001000000000000000000000000204000000000002000000000000000100000000000000010040002082000000000100000000000000000004000000000000800000400000000000000008008000000000800000000002000100001000400310200100200000800000000000100000000010000000000000000002000000100000100000000000260000000000000000100008000280000000000000000001000000000200080000000000010000000008000000000000200000080000000000000000000000000000000000000000000110080100000100010000400002000000080000020000000040000400000000000800200000040020000010200020000040200000000004000000000000000000000000000200002000000002000000004000200000000000000000000000000000000000100000000000002000c10000000080000000000000000000000000000000000008040180020000008000000000000000000000000000000001000004000000000000400000000000000000000000000000000000000800020000000002000000004000404000200000000000002080904000000000010000000008000004001081000000020000000000000002002000040000008000000000001000000000000000000000000000000001000000000000004000000000000800000000100000000000000000008010000202008000000002000000000080024000108000000002000000020000000080000000000000000000000000008000000000001000000000001004000000000000800000000000000000000000100400000008000000004000000000040000001000000100000080000001100000000000000000000000008000000000000000000000042000002000004100000800040020000000000000000000040800000400000000000000000000002008000000000008000000000000200000200000000000000c000000000001000000100000004000000000000000000008000000000044000000000000000000000040080400000000000000000004000000000400000000000000800000000000000000000000000000010000000600000000000200000000000000000000000100000000000080000000000000000000000000000000000000010000000000000000000002000000002180800004000000000800000000000000000000000100000020000000000000000000000000000000000000000004050000000001000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000400040100000080000002000000001000100000000030800020008200002000000000000400000400000000000000000000402000000404001000000400010020080000042000000000200000000800000000200040000000000800000000000100000001000100000000000000000000000020000000000000000000000000000000080005100040000200000000004040000000000000000000000000000000800000000000008000000000000000000000002000000000000000000601800020000000020000000000000001000004001000000000000000000000000200000000000000000004000000000000000000000000000000060000000000800000000008000000200000000000000000000400000040000008020000000000000001000000020000410000000100000000000000000000001000000000000000000000000000004000400040000000440000000000100000000000800000000000200000000000000000000000000002000800002000120000000000000000000000000000000000000000000000004000000000000000000000000000000000000000001000000000000002000000000000018000000000001000000000400000000010000010000000000000000000000000000000401000000000000000000008000000000000000000000000000021002000000000000000000000000000100000000000040120000400000000000000000004000000000000000000000400800080002000200000000000000800010000000100000001000000010440000000000000000080000000000000000008000000000008004000200108008000000800044040000100000002000000000000024000000000000010008000020002100000000010000008000000000000000000000010100000040000000000000000000000000004000000000000000001000000010000010000000000040000200080000800000000000000000000000000400000000000000000001000000000000000000000000000000000000022100080004000100000000000000000000002000000000400000000000000000000000000050000000000000000000000000040000000000002040000000000000000000000000000008000000000000004000040000000000000000000000000000000000000000001000000000000000040000000008080000000000100200000000000000200000000000020200000000000000008000000000000000000000000000800100000000000000000000000000000000000a0000000000000000000000000200000000000000010000000000000800000100000000000100000000000000000000400000040000400020000100000000000000000000000000000000000400002000800020000000000000000800040000000000000000000000000000000000010000000000000040000000100008000208000000000000000000000000000000000000000002080000000000000000400000008000000000000020080000000000000000020000000000000000040101220088010040040000000000000000000004010000000000000000001000000408000000000000020000000000804000088800020000000000080000000000000000000000180000010004080000410000004004000000004000000000400000000080010000000000200008000000040000000200020000000000000000008008004000000000020040000000004000800000004000000000000000000000000000000000000000000040000404000000000400000000000008002000100000000000000000000000004000000000000820000004000000000000000000080000000802000000000002040001000400000000010000000000000000000000400000000000001000000000000200000200000000000000000008400000000000200000000000000000040000100008001000000000000000000000080410000000100000020001000000c00000800000000000002000000000001400000000200010000000100000040000100400008000000080000000000004000100000000040400000000000002200001000000050000000000000100400100000000000000000000400000000800000000000000000000000000000004004000000000000000000000000000000000100000000000400c10040204200000000000000000000000000000800208000000000000800000000020000000000000000000101040000000000100000000000400000000000001000000000000200080020000000000200080000000040010000000000000000500000000000080000000010000004000000000000000000000000000000000000000000000200000000000000000000000030000000000020000000100000000000000000008000010000000000000000000000100000001020000000000200000000000002000000000000020000000004000000000000000000000000000000002000c00000000010000000002002040000000008008000000001100000002110000400802000000000000000400000000000001080000000008000000000000000000000000000000000000210000000000000000000000000000000000000000000000200000000000020000000000000040000000004000000000000000000000000000000002000000000000008800000000000000000000000000800000000000000080000000000000004080000000000000000000000000000000001000000000800004000000000800000000090000000000000000000000001010000000000000000000000000000000000001080000000200080000000004000000000000200000000000000000000200000000100000000000000400000002004080000000000000400000000000000000010000000000000000000000000000000000200000000000000010000000000000000000000020000080000000000000400000200800000000000a000000000000000000040000000000800000001400000000000000000000004000000200000000000000000000000000000000000000000004000008000040000000000000004000000000040000000800000000000001000000000000000000008000200000040000008002000000002000000800000000000000000000000020000002000000400000000000000000000000000000400000040000000000000000000000000000000000000002000000000000001000000000001000000000001000000000000000000000800000000100000000000000000000000000000000000000000000000001000000000000000080400040000001600020000000000000000000010000000000000000000000000000000001000000000200000000000000000000000000000000000000000000000000000000200000000000000100000000000002000000000100000000000010000000000020000000000000000000000000000000400000010000000000000000010000000000820040000002000008000000000000000000000000000000000000000000000000000000000002000000000000100000000000200000000000000000000000000001000000000000000000000000000001000000000000004000200000000001000000000000000010040000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000400000000100000040000010000000000000000200000280000080000010000000000000000000000000000000000000000000000000000000800000008000000000000000000000000002000000000000810000000000000000000000000000000000000200000000000000400000000000000000020800020000000000000000000000000001000000000400000000000000000000000000080000000000280000000000000000400000000000080000000000000000000000100100000000010001400000000000080000000800000400400000100000000000000000000000000000000000500000000000000000008000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000041000000000000000000000000000004000000000000000800000000000008000000000000008000000000000400000040002000000000000000012080000000000000000010000000000000108800000000000000000000000000000000000000000000000000000040000000000000002001000000000000000000000200080000000000000000002000001000000000000000048000000000000000002000000200401000000000020000008000000000400000000100000000000040000000000000000000000000000000000000000000000000000800000000000002200800810000401000000000000020000000000000040000020020042000800000000000100000000000000000000001000800000000000001000000000000004000080000000800000000000004000000000000000000000000200000000000000000040011801000000800020000000000000000000000050000000800400010010400000000000001040000000000240000000000000000000000000800000000000000000000000000000400000000000000000000001800000000000000000020000000000000000000000000000020000000000000080000000000000000000800000000000000000000000008000000000000000000100020040000800020000000000000000000000000040000000000040000000000000100000000000000000000000000000800000000000000000000400000000800000000000000000000000000000000000000000000000000000000000000200000000000000000000000008000000000040000000000000004000002000000004000000000000000000000000000000000000000000000000000000000000000000040000400000000400000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000009002000000001000000000000000000004000000000000000000000000000000000000100000000001200000000000000000000040040002000000000000000000401200000000000004000000082000000000002000110000000000800000000000000000000400000000000500000200000000000000000000800000800000000000200000000000200800000000000900000000000100000000000000000000000000000080000000000000000000000000002000000000800000000100000000810000000004000408000000088000000000000000010000000000000000004040080000000000000000000400000000000000000000000000000000001000040000000000000000000000000000000000000000005000000000000000200000004000000000020004000000000000000000000000000010000108000000000000000000000008000020000000000000000000000000000000000000000000000000000010000020000000000000000000000000000000000000000000000800000000000000000004000000000000000000100000000000010100000000000100000800000000000000000000000000000000000000000000000020000000000000000000000008000020000000000000000004000000000000000000000000002000000004000000000000000000000000040000100000000000000800000001040000080000a000000000200000000000000000801000400000000000000000200000004000000000000000001000180000000008000000000000000000000000000000100000000010000040000000000000500000000000820000100000000004400000000000000000002000000000008000000000000000000000000000000000200000001000001000000000000180000000000010000000000000000800000000100800800000000000002008000000000400800000080004000200000040400000000000000000000002400000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000080000002100000000000000000000020084200040000000000080002001000000000000000000004000000000000400000000000000000100000008000000000000000000000000000000000000800002000000100000000000000000000000000000000000400000040000000000008000000000040000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000010400000000008000408004000000000000200000000000000000001000800000000000000000000000000000000000000000000200000000000000000000401000000000000000000040000010000000100000001000000c0004000000008000000400800000000002000000001000000800004000000000010000000000000000000000000000000000000000000000000000000000000002002004000004000021000000000004000000000000000000000000080000000000000000000000000000008000100008000000000000080000000000000000000000100000400000000000040000000000000000001000000000000000000008000000000000000000100000000000020000000000000000000000000000004000101000000000000020000000000000000000000000000000080000800000000000000000100080010080000000000040010000000000010000000000000000000000004000000000000000080008000000000000220000000000004000000010000000000000040000000000000000000000000000000000000000000000800000000800000000000080000100000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000040200000000000000000000100000000000000000000000000000000000000000001000000000000000000020000000000000000000000000000000000080000000008000000000002000000000000000000400000040000000000000000002000000080000000220008000000000000000000000000000200400000002100a02000100000100000000000000000400000000000000000000000000400000000000000000000000002001000000000000000000000800000008000000001008000000000000000c000100000410000030000000000010012000000000000000008000000002000001002000000200000000000000000000000000000000000000001000000000000004000000000004800000000008020000000000000000000000100000000800000100000001000000008000000000020080008000400000080000000100000000000800000000000002000000000000400002080000000000000200000000000000000000100000000000000000000000000000080000000000000000000000000000000000000002000000100080000000000000000000000004000200000000000000000000800000002000000000004040000000000000100000000002080100000000002000000000000000000000000000000000008000000000020000000000000000000040040000000000000000000001000000000000000000000000000000000002000000000000300200000000000000000000000000800000000200100000020040000180004000500000480000000000080040000000000000000010020000000000040490000000008010000000000000000000000000040000000000000000000000000000000000000000200000000000200000000000000000000000000000200100000000000000000000000000000000000000000000004000000004000000000000080000000000000000000000000000200000000000000000000000400000000000000000c0000000800000000000000000000008000000000000000000000008000000000000000000000220000000004022002000000010000000000002000080000000000000000000000000000000000000000000010000000000080000000000000010100000000000000000000040000000000000000008000000000000000000000000000000000000000000000000001000000000002000100000000000000000000000000000000000000000000800000000000000000010000000020000000000000000000000000001010000000400000000000000000080000000000010000000000000200000000000000000000000001000000000000040002080000000000000000000000000100000200000000000008000004002000000000000000000000040000000000000000000000000400008800088008010000800002000000000000000000000000000000200000000000000c000000000001000200000000000000020000000000000000000010020000000000080000000000000000000001000000400000000000000000080000000000000000000000000000000000000000000000000000000000000200008000000000000000000000000000000002000000100008000000000000000100000000000000000000000010020100000000000002000000000100000800000000010000010008000010000000000000040000000000008008000000400008200000000a8000000000000000000008000000000000000008002080008002080000100000000000000020400000000100002000010000000000000000000000000080000000000000000000000000000004000000000100000000000000000000000000000020010000000000000000000010000000000008000000008000000000000080000000004000000000001000000000000000000400000000000000000000010000000000000008000000020000000000040000000000000000008000000000000800000040000000000200000000400000002000000000010000080000200000000000040000000000000000000000000000000000001010000000008000005000000000000000000000000000000000000000000400004000000000000000000800000000000000002020000000000000400004000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000002000000000800000000000000000000000000000000000000000000001000000008000004000000000000a0800000000000000000000000000000000000040000000000000008000000000000100800000000000000000000002000000000000000000000000000000000008000000440000000000800200000000841040000000000000000000000000000000100000000000020000000004000000000000000000000000000000408000000000000000000000000000000000008000000000000000008000000000000000000000000000000000000000000000000000000000040000000000080000000000000000000000040000000000008080000000000000000000000000000000000004000000001000420004000000000000018000000000002000000000000000000000002000000000100000000000000000000000000000000000000000000800000000000000000000001000000000000401800000000000000000000000000000800000000000000300000000008000000000000000000000000008000000000000004000000000000000000000008000000000001000000000000800000200040000000000000000000000001000000000000000000000100000020000200000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000002000000000002000000040000000000000000000000200000000000000000000000000000001002200000000000090000000000000000000000200000000000000000000000000000008100000000000000000000000000000000000000000000000000000200000000000000000000000000040000000020000000000100000000000800000000000000400000000800000800000000000000000800200000000000000000000000000000000000800000000000000000008000000000002000000000000000000000000000000000210000000000600000000000004000400000000000000000000000000000008000000000000000000000002000000000100000000000028100000000020100000000080000000000000800000000000400000000000000000001000000000000000000002000000000200000000002000000000000000000000000000000000000000000800020000000000000200000000000000000000000000000000100000000000000000000000000000000000000000040000000000000000000000028000000000000000000000000000000002000000000000001004000000000000000000000008004004000880000000000000000200000000010000000000000000000000000000800004000000000000000200000000400000000400008000000010000000004000000000000020000000000001000000000000000000800000000000000000008000000000000004000000000000004000080080000000000000000000000000000004010000800000000000000000000000000000040000000001002002000000000000000081000020000000080000000000000100000001000000000000004000000008000800000001000000000000000000000000004020000000000000000000000000000000000000000001000000000000000000000000002000000000000000000000000000000000000000000020000002028000000000000000000200000000002000000000000000000000000000000008200020000000000000000000000000000000000008008000000000c00000800000000000000000000000000000000000000000000000000000000000000000000020000000100000000000000000001000000001004000000000000400000000004000000002001000000002000000000000000000000000000042000004000000200000000000000040000000000000000000000000000000000000000000000000000000000000000000040000080000000000000004000000000000400000000000000000000000020000010000000000040000000000000000000000000000040000000000010000000000000000000008000000000000000000000008000000000000000002000000400000008000000000000000000000000000000002000000000000200000000000000080000000000000000000800000000000000200000000000000000000090000000000080000000000000000010000000100000000010000000000000000000000001000000800000000000000000100000000100000000000000000000000010200001000004020000000000000000000000000000000000020000020000000080000010000002000000040000008000008000000010004000000000000000000000000000000040000000000000000040100000000000000000000000400000000000000000000000000000000000000000000000000000100000000000000008000000000080000000000000000000000100000000000401000000000000000000000000000000000000010000000000000000000080000000000000000001000000000000008000000000000000000000000000000042000000000000000000080000010000000000000000000000000400000000000000000000001000200000000040000000001000000000010000002000100000000000000000000000008000040010000000004000000001100000000000000000000000000010000000002000000004020408000000002000000000000000000000000000000000000000000a10000000000000040000000000008000000000000000100000000400008000000000400000000000000000000000000002200000040000000000000000000000000000000004000000800000000000000000000000000000000000800001000000100400000000000000000000004000400020000000000000000000400000010000000000000000000000000000000000000000800000800000000000000000000000800000001000000000000000000000000000010000800000000000400000000000000000000100000000000000000000000000000000000000080000000000000000000000000000000000040000000000000000000000000000000000001000000010000000000000000000000000000000000000010000000000000000000008000000000000000000000004000000080000000000000000100000000040000000000000000000000040000000000000000000000010040000040000000000000000800000000080000000000000000000000000000000000000000000000000000000000000020010000000010000000000000020000000000000004000000000000000000001000000000000020000004000000000000400130000800000040000040000000200000000000000100000000000000020000004400000000000000100000000020000000080000000000000000000000100000000000000000000000000000000000000000000000000000000000000000001040400000100000000000000000002000000000000000000000004400000000000000000000080000000000000000000000000000000000200000002000000000000000000000000000000000000000000000000000000000000006004000000000000200000000000000000000000000000001000800000000000000080000000000000000000000000000280000004000400000000000003000000000020200000000000000000200000000000000000000000000000040000020000000000002000000422000001082000000000000000000800000800000400000000000000000000000000000000800001000000401000000000200000000000000800000000000100000000000000000000000000000000000000000008408000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040002000000000000000000008000000080010020400000000000000000000000000000200000000000000000000800000000004000000000000000040000004000000000000000000000000000000042000000000200000000000000000000020000000005000020000000000000000040000000002000004000000000080000000000000000000000000000040010000000000002000040000000008000000000001800000000000000000000000000000000002000000000000000000000020000000020000000000000000000000000001000000000000000000000008000000000000000000000000000000010000000000000000000000080000000000000000000000000000000000040100000000000000000000000000000000000000000002000020000000000000000000800000000000000000000200000000000000000000000000030000000000000000000000000000000000000000000000a000000000000000000000400000000000100100000000100000000000000000000000000010000000000000000000000000000100000000000000200000000000000002000000000000000000000000000000000000000008000004000000000000000000000000000000000000000000000000000000000000000080000000000000000002100080080000000000000000000000400000000000000000000000000000602000000000000000000000040000100000000000000000000001000000000200000000000000000000001000000020000000000010000000000000000000c000000000000000020000200000000000080000000000000800004000000000020010000000001000080008000000000080000000000000000000000000000000000000200000000000000000000021000800000000400000000000008000000000000000001000000000000000000000000020000000000020000000000000000040000000000000000000000004010000200000000000010001000000000000000000000000000000000000400000000000000000000000100000000000000000000000008000000000000000008000050000000000040000002000000000000000000000000000008000000200000000001000000000010000000000408000000000000000000000000000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000002000010000000000000000000000000000000400002000000002000000000000000100000000000001008000000000000000000400100000000000140040000001000000000000000000000000100000020000000000002000000200000000000000000000000004001001000000000200000000000000000080000000000000800000008000000000100000000000010000000000000000000000000420000000200011000000000000204800000000000000000000000000000000200000000100000000000000000008000000000000000000000000000000800000000020000000000000000000000000000000000000000000000000000008000080000008000000000000000000001000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000010004000000000000000000802000000400000000000000000000000000000080000000000000000000080001000000800000000100000000400000100000800000000000000000000000002020000000000000002000000000000000000000000000000000000000010000000400000040000000000008000000000000000040000000000000000000000000080000001100000000000000000000000000000040410100000000000000800000000000000000000000000000000000400000000001004000000000000110104080000000000000c00000001000000000000000220200000010000040000000000000000000002000000000000010400000000000008002000000000020000000000004102000000000000080400000000000000000000000000000000000000000440000000000000000000000080000001080000000000000180000020000000008000000000000000002000000040000000080000040000000000000100000000000020000000400008000000000000000000080000000000000004000000002000000000000000000000000000000012020000000000000000000000000000000040000000000000002000000000000000000020000000200000000000000200010000000000000008008000000000000000000000000000000000000000000000000100000000000000100000000000000000000040000000000000000202000804000000002000000000000000000040000000000000000000000000202000000000004000000000000000000000000000000000000004000020000002000000000000000000002400000000200000004000000000200000000000800000000020000002000000000000000000001000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000008000001800000800000000000080000000100000001200001000004000002000000000000000000440000000000104000000000001800400000000002000800000800400000000800000200000000000000000200000000000000800000000000100000408000000000001000000000000300000000020000000900000040000000000020001000000000000000000000000200000000008000022000000000000000000000a000000000000000000000000000000000000000000000000000000000000000010000000002000000000020000200000000080000000000000040000000000040000080208000000200000000040000000000080800000000002020000000000000100000000000000800000000000220000000000000000000000000000100000000000060000000000000000000000000000000000100000000000000000000000040000000040000000000000000004000c000000200000002000000000000000000080000000400000000000000000100000000000000000000000004000000020000000000022000000000000000000008000000000002400000000000040000000400800000000004000000010000000040000000000000000080200000000000000000000000001008000000000000000000000080040000000000000100000021000020000000040080000000000000000000000000000000000000000801000000000402000000000000400000000040000000100000000004000000000000200000000000000000000000000000000000000000000000000000000000000004400000000100000000000000000000000000000000000000000000000000000000000004002000010000000020000000000000000000000000002000040000000000000000000000000000000000000000000000000000008080000000000000000000000080000000000010000000810000000002000000000000001000000000000000000000000200000000000000000000000000000000000000002020000800000000000000000000000800000000000100000000000001200000000000002001000001000000400020000000000000000000000000000000000000000008008000000000010000000010000040000080000008000800000000000000000400000008000000000000002000000000000000000000000000000000440001000000080000000000000000010000010000000010000000000000000000000000000000000000000000c00000000000000000008000000000008000000000001000000000000000100000000000200000000000000000000020000000000000000000000000000000000000090000000000000000000000000000000008000060000000000080000000000000400000000000000000000000000000000000400000000000000000200004000000000000000000000000000080000000000008000000000000000000000000800000220000000000000000000100022000000000000000000000000000000000800000004010000000000004000000000000000000000000180000000200020000000000000000000000000000000000000000000080000000100000240000000400040000000000040004000000000000000000008400000000000000000000000000000040000000000000000000400004000000000000010000000000002000000000000000000080000000000010000008000000000000000000200000000000000000000000000200000000000040200000000000000000000000808000000000000001000000000000000000000002000000100000000040020000000000000000001000003000400002000000100090008000000020201000000000040000880000000000000800000000000000000000000000000000020000000040000000000000100000010000020000000000000004000000004000201000000000000000000001000008000000000000000000000000000000000000000000000000000000000000804000000000908880000000000800000000000040000000000001000000000000000000000000000000000000000000000080000000000800200000000000000000100000000000100000000000000000000001000400000000000000000010060000000004000000110000200000000000000000000400000000800000000200000000000000000100000000020410400000000000080000000000000080080000000100000000000000000000000000000080000000001800000000000000000000000000000000002020104001000000000000000801000088000000000002000000000000000000002018000000000000000000002000100010000000000404000000000000000000000000040000000000000000000000004002000000000000100000000000000000000000000000000000000000800000000000004000000004000000000000000100000050800000000000800000000000100000000020004000000000000000000000000000000210000000000000000000000000000000000000100000000000000000002004000000000000000080008000000000000008000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000010000000000000000000000000008000000000000000000000000000000000000800400000401000000000040000000020000000008800000800402040000080000000a000000000000020000011000044000000000100008000000000000000000200000000000100008840000000000022000000000004404000000008000000000000000001000000000000000000000000000202000000000000000000000000000000000800004000002000000000000000800000000000000000000000000000000000000000000000000000000000000000000000001000000040008000010020000000000000000000200000000000000000000000000000000000002001000000002000100040000000080000004040000000000000000008000000000000000000000000000000010000000040800000010000000000100200000000000000002000000000000000100000000000000000000000000000000800008001000000000000004000000000000800000000100000000000000008000000000000000000000200000000000000000000000000000000000000000000000000000200000000000000100000000000400000200000100000000000000008000000200000000000008000100000000000000000000400080000040000004000000000000000800000002000000080000000000000000020000000000800081000000000110020000000040000000000000100000000000020000200000000008000020820000000000001000060000800000000000000000200004000000020000000000000000004000000020040004000000000000000000001000000000000000000000000000000000004000000000000000000000000002000000000000000000100000000000000100000000000000000000000000002000000800000000000000000000000100000400000410000000000000000000000000000000000020000000000001800000000000000000000000000008000000000002000000000008000000000000000000000000000000000180000000000000000000000000022000000000000000000000000800000000001000081000000104000000200000000000000000000200000000000000000000000000020000000000000000000000000000000000000000000000000000000000000040000000000000400000000000000000000009000000000000000000001000000000000000000000000000000200010000000000048000800004000010001800000000000000000000000000000002000000000000800000000000000000000010000000100000000000000000000000000000000000000002400404000000000000000001004010000000000800000080000000001000010000000004200000000000800010010000000000000000000080200002000000000100000000000000400800000000080008040002000000000000a00000000000001000000000000001000000800020008008040000080000000000010000000000000000800800000044000002000080000004400000000000040000000000000000000000000000000020000000000000000000008000010000400040000000000000000000010000020000000000000400000000000010000200000000000000000000000000000000000000008040020000000000000000000000020000000000000000000000000000000000000000000040000000000000000000020020000000100000000000000000000000000000002000000080000000000800000000000000000000004000000000000200000000000000000000000000000000000000800000000080000000000001080000020000040002000000000000000200000000000020000001000000400020810000000000000000020000200001000000008000000000000000000000000200000000400001000000022000000000000000000004000000200000000000000080000800000000000000000000000000000001000000040000000000020000400000000000000000100000000000008000400000000000004000000000000000000000000000000000000004000000000004010000000000002000000000000000000000000400000000104000000000000000001002000000100000000000000000000000000000000000000000400000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400001010000010010800000400000000000000000000000000000080000000000000000000000000000000004000000000000000000100000001000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000002000000004000000a00000000000000000000001000000800000000000100000000000000000000000008000800000000000000000000000000000000000080000000000000000000000000000000000010000000040000000000000000001208000000000000000000000000000000000000000000080000000000000000000000000000010000000000040000000000204000000020000000000000000000000000010000000000000000000000000020000000000000000000000000000000000000000000000000000200000000800000000000000000000000000400008000000000000000000000010000000000000000000000001000000000000000000000200000000000000000000400000000000000800000000000002000000000000400000004000000000000000000400004010404000000000000000000000000000000000000040000000000080000010000000000080000000000000010001000000200000000000000200018001040000000002000000100000000004000000000000000000000000000000000000000000000000000000000002000000000000080000000000000000000040000000000000000000000000000004000000010000000000000120000000000000000000000000000000000000000040000000000000000000000000000010000000000000000200000000000080000000000200000000000010000008000000000000000a1000000000000000400000000000000000000020000040000000010000c0000000000000200000000000044000000000000000001000040000000000000000000202001000100000000000000000024000000000000000000000000400000000004400000004000000020000000000000000000000000000000000000000000408400000000004000004000000000001000800000000100008000000000000000000000000100000000000010000088000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000140000000000000400000000000000000000000000000004000000000000000000000000000000000000100000000000001002000000100000000000000000000000000000000808000000000000000000004000010010000000000000800000080000000000020000000000800020000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000008000000000420060000000002000000000000000000000000000000000000000010000000000000004400000000000010000000000000000000000000000004000000000000000000000000000000000000800000020000000000000000000000000080000000000000000080000000000000000100000400002010000080000000000000000000000080000000000000000001000000000800040000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000800020100210020400000000000000200000008000000000000080080000000000040000000000000000000000000000000000000000002000000000000040100000000000000000800000000000000000000000000800000000000000000000000000000000000000000000000080000000000000000200400002000000000006001008000020000000000000000000000080000044000020800000000000001000000004042000000000000000000000000000000000000000000020010000000010000800000000000000000000000000000000000001000000000000040000200000000000000000000000000000800000000000000000000000100000000000000000000000000001000001000000800000008000040000000000000000000000000000800000000000000000000000000000000000000000100001000000000100000080004000020000000000000000040000000000008000000000040000000000008000004000000000000000010001000000000000800200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002000000080000000000080002000000000000200000800000000000000000000000000000000000000024000000000000000000001004000000100200000040000000000000000000000001000000000000000000000000000004000000000020000400000000000000000000c200000000008000000040000000000000000010000000000002000000000000800006000000000000010000000000002000000000000000104000000000000000000000000000000000000000000000008000000080200000000000200000000000040100004000080000000000000000020000000000020000000000000000000000000000000080000000000000000000000000004000000000000000000000000000000000000000000000000000000000000400000000000000200002001000402000000000008010000000000100000000000000000000000000000000000000800000000000000000000082000000000000000000000000080040000200000000000002000000000000000000000001000080000000000000200000000000000000000000400000000000000000000000000000000100080000000000000008000000000000000000000001000000000000000000000000000800000000000000000000000000000000000000000400000000000010040000000000000000000000000000000040000030080010000000000000000400000000008000001000000000040002001000000800000008000000000000000000002000000000000010001000000000008004000000000000800400002000000000000000000000000000100000000000000000040000000000000000000000000000000100000000000000000000000000000000000000000800000001000100000000000000000000000000000000000000000004000000200000000000800000000000000000000000000000000008244000000000000000000000000000008000000000000000000000290420000000020000080000000000010000000000000002000000000000000000000000000004000400400000000040000100200000000000000000000200000010000040000000000000002000000000000000000000000000000000000004000000000800000000000000000000000008000001000000000080000800000000200000000000000000000000200000000000020010000000000008000000000000000000000400000000000000000000000000000000040000000080008004000000000000000000000000008000000000000004000000000000000000000000000000000000004100000000000082200000000000000000080000000000008000000000000000000000000000800000000800000000000000000000020000000000008000000120000000000000002000000000000010000000000000000000000000004002200000000000000000400400000002400008000008800000000000000010000000000000000000000000000000000000000000000000000000000000000001000000000000000000008000000000000000000000000000800000080200000000000000000000000800000000000000100000000000000000200000000000000000000000000000000000000080000000000000200000000000040400000000022000000000000000000000000000000000000040000000000000000000008000000000020000020000000000000008000040000000000000000000001000000000200000000000100000100000000000000000800200000000000000000000000000000000000000000000000000000000080000000000000000000000000800000000000040000000000040000000000000000000000000000020000000000c0000000080000000000000000000800000000000000000000008000000000000000000000000000000000000000000010000000000000020000000000001000000000000000000040000200008000000000000080000000000000002000000000000000100000000000000000000000000001000000040000000000000002000000000000000000000004000000000000000000000000000100000000000020000000000000400000000000000400000000000000000020000000100000000000000000040000000000000000000000000000000100000000000800000000000000000002000000000040000000000005200000000000000000000080200000100000000000000000084000000000000000000000000000000000000000000000000200000000010000000000000000000000000000000000000008000000000000000000000008000000400000000000000000400000000000000000000080000000000000000000100000000100020000000200000000000002000000000000000000000000400000000000020001000002000000000000002000402000000000000000000000000840000000000000000000400000000004800000000100000000000000000000000000000000000080000000000000000000200000000000000020100000006000000000000004000000004400010000000000000000000000000000008000000000020000008140000000000000000000000000000000000000000000000000020000000080000000000000c08000000000000000004000000000020000000000000000001000000000000000000000300000000000000000000000000000000000800000000000002000000000000400000000000200000000000080084000000000000000000000000000000400000000000000000000000000000000201000000000000000000000020000000000000000000010040000000080000000080000000800000000000000004002040000000020000000000000080000000000010000000000000000000000000000000000000000000000001010000800000000000000002000000000004020000000000000000000000000000018800000000000000000000081000000040000000000000000400000200000000004000000000000010000000000000000000000000000000000080000004000000000400000000100000010000000000000000000000000000000000000000000000000000000000000000000001002000000100000000000000000000000001000000000000000000000000000010000000000000000800000011008000000000000000000000001000000000000000000000000000000000002000000002000000000000040000000200000000000010000008000000000000000000000800000200000100000000001000000000000000000000000000040000000010040000000000000000600000080040100000080000000000000000000000000000000000000000000000000001001000081000000000000000000000000000000000000000000200000000000000002000000400000000100010000040000020800000100100000000000c20000000200480080000000000008000000000000000000000000000040008a0000000000000000000000000020000000000000000000000000000020000000000000000001000000000000000000000000000040400000200000004000000000000000000000000000000000000000000080000000000000000000020002000000000000000000000060000000020000008002000000000000000002000100008804000008000000000000000000000000000000000004004000000000800080100000000000000000000000000000000020000800000000000000200000100000800000000000000000000000010000000410008000000000000800000000000001000000002000000002000000000000000000000000000000000000000000000401020000001004004000200004000802000000800000000002011000000000000000040000000000000000100000000000000000000000000000000000000020000010000000080000000000010000400000080000000000000000000000000000000000000080000002012000000000000000000000000000000000000000000000000000008000000000000000000004000010000000010040000000200000000000000001000080100000040000000000000000000000000000000000000000100000000000020000000080000000000000200900000000000000000000000000000000000000180000000000000000000000000000000000000000000000100000000000000001000000000000000000000000020000000000000000000000000000800000100040000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000000108800000000000000000000000000000000001000000000000000000000001020000000000000000000000000000000000000000000002000000000000020000000000000000010000200000000000000000000100000000000400000000000000000000000000000000000000000000000008000000000000000000000200000000000000000800041800000000000010002000000010000000000000000000800000000000000000000000020000010000000000000000000000000000000000000000000000040000000000000000000000000000000000800000000000000240000000000000000000004000000000000000000000080000000000000000000000800040000000010000080000001000000000000200000000000004000014000000000000000200800000000000000000000000001000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000040000000000000000000020000000000100080000000000000000000000001000000000000000000004200000000000000000000000000000000800000000010420000000000000018000000000000040000000000009000000000000400202000000000180000000004080000200000000240000000080000000000200000001800000001000080000100000000400000000000080000000000000800000001000080000000000000000000000000200000080000000000000000000000000000000000000000080000000000000001400000000000000000000000001001100000100000000000000000000100000000000010081000040200000100000400000000000000000000000000000000000000000000000000000000000000000002000000000000400000000000002000000000200000000000020000000000000000000000000000000000000400020000000008000000000000000000008000000000000000000002000000000400100000002000000000000000004000401000000000000000000000000000000000010000000800000200000000000000000000000000000000000000100080000000c000000040040010000000010002000000000000000100000000080400000000000004404028000000000000000000000000010000000000000000000280000000000004000000008000200000000000000000000000000000000004000000400000000000000000100000000000000000000240000000000000000000008002020000000000000000000008040000000000000000800000000010004010

theorem shared_reference (base : List ℕ) (ws : List ℕ) :
    referenceRun base ws = R86RankSplit.ref ceiling base ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [referenceRun, R86RankSplit.ref, ih]

def onlyRow (s : Saved) (k : ℕ) : Saved :=
  (List.range 6).map (fun j => if j=k then rankPair (row (unpack s) k) else (0,0))

private theorem onlyAt (s : Saved) (k j : ℕ) (hj : j≤5) :
    row (unpack (onlyRow s k)) j = if j=k then row (unpack s) k else empty := by
  simp only [onlyRow,row,unpack,List.getElem?_map,List.getElem?_range (show j<6 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=k
  · simp only [if_pos eq]
    cases (unpack s)[k]?.getD empty <;> rfl
  · simp [eq,empty]

private def checkpointSaved (s : Saved) (a b : ℕ) : Saved :=
  (List.range 6).map (fun j => if a ≤ j ∧ j < b then rankPair (row (unpack s) j) else (0,0))

private theorem checkpointSavedAt (s : Saved) (a b j : ℕ) (within : j ≤ 5) :
    row (unpack (checkpointSaved s a b)) j =
      if a ≤ j ∧ j < b then row (unpack s) j else empty := by
  simp only [checkpointSaved,row,unpack,List.getElem?_map,List.getElem?_range (show j<6 by omega),
    Option.map_some,Option.getD_some]
  by_cases inRange : a ≤ j ∧ j < b
  · simp only [if_pos inRange]
    exact unpack_pair _
  · simp [inRange,empty]

private theorem selectCheckpoint (s : Saved) (ref : List ℕ) (a b : ℕ) (lo hi : List ℕ)
    (known : ∀ k, k ≤ 5 → a ≤ k → k < b → ∀ q, q ≤ ceiling →
      limit lo k ≤ q → q < limit hi k →
      (expanded (row (unpack s) k)).testBit q = (lookup ref k).testBit q) :
    Exact (OMACheckpointPartition.rankWindow ref a b) lo hi (checkpointSaved s a b) := by
  intro k hk q cap lower upper
  rw [checkpointSavedAt _ _ _ _ hk,OMACheckpointPartition.rankWindow_at _ _ _ _ hk]
  by_cases inRange : a ≤ k ∧ k < b
  · simp only [if_pos inRange]
    exact known k hk inRange.1 inRange.2 q cap lower upper
  · simp [inRange,empty,expanded]
private def omitLo0 : List ℕ := [0,0,0,0,0,0]
private def omitHi0 : List ℕ := [884554649,884554710,884554720,0,0,0]

private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0],[884554540,884554659,884554720,0,0,0]⟩,⟨61,[0,0,0,0,0,0],[884554253,884554601,884554720,0,0,0]⟩,⟨119,[0,0,0,0,0,0],[884553829,884554372,884554720,0,0,0]⟩,⟨348,[0,0,0,0,0,0],[884553011,884554177,884554720,0,0,0]⟩,⟨543,[0,0,0,0,0,0],[884550607,884553554,884554720,0,0,0]⟩,⟨1166,[0,0,0,0,0,0],[884547925,884551773,884554720,0,0,0]⟩,⟨2947,[0,0,0,0,0,0],[884543063,884550872,884554720,0,0,0]⟩,⟨3848,[0,0,0,0,0,0],[884535137,884546911,884554720,0,0,0]⟩,⟨7809,[0,0,0,0,0,0],[884528701,884542946,884554720,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0]
private def omitHi1 : List ℕ := [884528701,884542946,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState1 : Saved := eval% run seed omitGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge1 : run seed omitGroup1 = omitState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood1 : Exact (referenceRun [1] [7809,3848,2947,1166,543,348,119,61,10]) omitLo1 omitHi1 omitState1 := by
  have fit : fits omitLo0 omitHi0 omitGroup1=true := by decide +kernel
  have checked := run_exact omitGroup1 [1] [] omitLo0 omitHi0 seed fit omitGood0
  rw [omitEdge1] at checked
  exact checked

private def omitGroup2 : List Step := [⟨11774,[0,0,0,0,0,0],[884520143,884540475,884554720,0,0,0]⟩,⟨14245,[0,0,0,0,0,0],[884501511,884534388,884554720,0,0,0]⟩,⟨20332,[0,0,0,0,0,0],[884471354,884521843,884554720,0,0,0]⟩,⟨32877,[0,0,0,0,0,0],[884446540,884504231,884554720,0,0,0]⟩,⟨50489,[0,0,0,0,0,0],[884413066,884497029,884554720,0,0,0]⟩,⟨57691,[0,0,0,0,0,0],[884364875,884470757,884554720,0,0,0]⟩,⟨83963,[0,0,0,0,0,0],[884330512,884448838,884554720,0,0,0]⟩,⟨105882,[0,0,0,0,0,0],[884274102,884436394,884554720,0,0,0]⟩,⟨118326,[0,0,0,0,0,0],[884194685,884392428,884554720,0,0,0]⟩,⟨162292,[0,0,0,0,0,0],[884095551,884356977,884554720,0,0,0]⟩,⟨197743,[0,0,0,0,0,0],[883924422,884293294,884554720,0,0,0]⟩,⟨261426,[0,0,0,0,0,0],[883752263,884185848,884554720,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0]
private def omitHi2 : List ℕ := [883752263,884185848,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState2 : Saved := eval% run omitState1 omitGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge2 : run omitState1 omitGroup2 = omitState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood2 : Exact (referenceRun [1] [261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo2 omitHi2 omitState2 := by
  have fit : fits omitLo1 omitHi1 omitGroup2=true := by decide +kernel
  have checked := run_exact omitGroup2 [1] [7809,3848,2947,1166,543,348,119,61,10] omitLo1 omitHi1 omitState1 fit omitGood1
  rw [omitEdge2] at checked
  exact checked

private def omitGroup3 : List Step := [⟨368872,[0,0,0,0,0,0],[883652173,884121135,884554720,0,0,0]⟩,⟨433585,[0,0,0,0,0,0],[883539593,884085758,884554720,0,0,0]⟩,⟨468962,[0,0,0,0,0,0],[883420396,884008555,884554720,0,0,0]⟩,⟨546165,[0,0,0,0,0,0],[883287197,883966561,884554720,0,0,0]⟩,⟨588159,[0,0,0,0,0,0],[882791420,883875356,884554720,0,0,0]⟩,⟨679364,[0,0,0,0,0,0],[882243701,883470784,884554720,0,0,0]⟩,⟨1083936,[0,0,0,0,0,0],[881859823,883327637,884554720,0,0,0]⟩,⟨1227083,[0,0,0,0,0,0],[881531485,883086906,884554720,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0],[880945614,882999299,884554720,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0],[880334845,882501035,884554720,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0],[879856975,882388530,884554720,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0],[879081866,882023165,884554720,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0]
private def omitHi3 : List ℕ := [879081866,882023165,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState3 : Saved := eval% run omitState2 omitGroup3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge3 : run omitState2 omitGroup3 = omitState3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood3 : Exact (referenceRun [1] [2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo3 omitHi3 omitState3 := by
  have fit : fits omitLo2 omitHi2 omitGroup3=true := by decide +kernel
  have checked := run_exact omitGroup3 [1] [261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo2 omitHi2 omitState2 fit omitGood2
  rw [omitEdge3] at checked
  exact checked

private def omitGroup4 : List Step := [⟨2531555,[0,0,0,0,0,0],[878372603,881613421,884554720,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0],[877581631,881313902,884554720,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0],[876544842,880822449,884554720,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0],[875805100,880277113,884554720,0,0,0]⟩,⟨4277607,[0,0,0,0,0,0],[874537443,880082707,884554720,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0],[873228256,879009456,884554720,0,0,0]⟩,⟨5545264,[0,0,0,0,0,0],[872497943,878773520,884554720,0,0,0]⟩,⟨5781200,[0,0,0,0,0,0],[871744813,878279143,884554720,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0],[869761559,878020390,884554720,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0],[865991833,876295889,884554720,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0],[863187173,874250664,884554720,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0],[862032652,873491229,884554720,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0]
private def omitHi4 : List ℕ := [862032652,873491229,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState4 : Saved := eval% run omitState3 omitGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge4 : run omitState3 omitGroup4 = omitState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood4 : Exact (referenceRun [1] [10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo4 omitHi4 omitState4 := by
  have fit : fits omitLo3 omitHi3 omitGroup4=true := by decide +kernel
  have checked := run_exact omitGroup4 [1] [2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo3 omitHi3 omitState3 fit omitGood3
  rw [omitEdge4] at checked
  exact checked

private def omitGroup5 : List Step := [⟨11063491,[0,0,0,0,0,0],[860815745,873096143,884554720,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0],[858679286,872274322,884554720,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0],[856903840,870959684,884554720,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0],[853960851,870498876,884554720,0,0,0]⟩,⟨14055844,[0,0,0,0,0,0],[849839735,868016695,884554720,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0],[846442966,866377760,884554720,0,0,0]⟩,⟨18176960,[0,0,0,0,0,0],[842802783,864619926,884554720,0,0,0]⟩,⟨19934794,[0,0,0,0,0,0],[840264325,862737577,884554720,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0],[837550887,862081468,884554720,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0],[834045641,860024139,884554720,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0],[831850189,858576222,884554720,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0],[827120142,857828687,884554720,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0]
private def omitHi5 : List ℕ := [827120142,857828687,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState5 : Saved := eval% run omitState4 omitGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge5 : run omitState4 omitGroup5 = omitState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood5 : Exact (referenceRun [1] [25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo5 omitHi5 omitState5 := by
  have fit : fits omitLo4 omitHi4 omitGroup5=true := by decide +kernel
  have checked := run_exact omitGroup5 [1] [10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo4 omitHi4 omitState4 fit omitGood4
  rw [omitEdge5] at checked
  exact checked

private def omitGroup6 : List Step := [⟨26726033,[0,0,0,0,0,0],[816834200,853846175,884554720,0,0,0]⟩,⟨30708545,[0,0,0,0,0,0],[808563779,847542745,884554720,0,0,0]⟩,⟨37011975,[0,0,0,0,0,0],[805584400,845575754,884554720,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0],[802488203,844563366,884554720,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0],[792464504,842479557,884554720,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0],[780798343,834539667,884554720,0,0,0]⟩,⟨50015053,[0,0,0,0,0,0],[770403699,830813396,884554720,0,0,0]⟩,⟨53741324,[0,0,0,0,0,0],[762330508,824145023,884554720,0,0,0]⟩,⟨60409697,[0,0,0,0,0,0],[758042693,822740205,884554720,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0]
private def omitHi6 : List ℕ := [758042693,822740205,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked

private def omitGroup7 : List Step := [⟨61814515,[0,0,0,0,0,0],[750647574,819857208,884554720,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0],[739757058,815345086,884554720,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0],[728313031,808966692,884554720,0,0,0]⟩,⟨75588028,[0,0,0,0,0,0],[717931322,803901059,884554720,0,0,0]⟩,⟨80653661,[0,0,0,0,0,0],[708928055,798584983,884554720,0,0,0]⟩]
private def omitLo7 : List ℕ := [0,0,0,0,0,0]
private def omitHi7 : List ℕ := [708928055,798584983,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState7 : Saved := eval% run omitState6 omitGroup7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge7 : run omitState6 omitGroup7 = omitState7 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood7 : Exact (referenceRun [1] [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo7 omitHi7 omitState7 := by
  have fit : fits omitLo6 omitHi6 omitGroup7=true := by decide +kernel
  have checked := run_exact omitGroup7 [1] [60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo6 omitHi6 omitState6 fit omitGood6
  rw [omitEdge7] at checked
  exact checked

private def omitGroup8 : List Step := [⟨85969737,[0,0,0,0,0,0],[699489271,794897792,884554720,0,0,0]⟩,⟨89656928,[0,0,0,0,0,0],[685643712,789146199,884554720,0,0,0]⟩,⟨95408521,[0,0,0,0,0,0],[673314893,781052233,884554720,0,0,0]⟩,⟨103502487,[0,0,0,0,0,0],[660221826,776817380,884554720,0,0,0]⟩,⟨107737340,[0,0,0,0,0,0],[0,767959166,884554720,0,0,0]⟩,⟨116595554,[0,0,0,0,0,0],[0,0,884554720,0,0,0]⟩]
private def omitLo8 : List ℕ := [0,0,0,0,0,0]
private def omitHi8 : List ℕ := [0,0,884554720,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R0 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C0 : rankPair (rankAfter omitState7 omitGroup8.reverse 0) = omitState8R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R1 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C1 : rankPair (rankAfter omitState7 omitGroup8.reverse 1) = omitState8R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R2 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C2 : rankPair (rankAfter omitState7 omitGroup8.reverse 2) = omitState8R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R3 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C3 : rankPair (rankAfter omitState7 omitGroup8.reverse 3) = omitState8R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R4 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C4 : rankPair (rankAfter omitState7 omitGroup8.reverse 4) = omitState8R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState8R5 : ℕ × ℕ := eval% rankPair (rankAfter omitState7 omitGroup8.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitState8C5 : rankPair (rankAfter omitState7 omitGroup8.reverse 5) = omitState8R5 := by decide +kernel
private def omitState8 : Saved := [omitState8R0,omitState8R1,omitState8R2,omitState8R3,omitState8R4,omitState8R5]
private theorem omitEdge8 (k : ℕ) (h : k ≤ 5) :
  row (unpack omitState8) k = row (unpack (run omitState7 omitGroup8)) k := by
  have point : row (unpack omitState8) k = rankAfter omitState7 omitGroup8.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨omitState8R0.1,omitState8R0.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C0.symm).trans (unpack_pair _)
    · change (⟨omitState8R1.1,omitState8R1.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C1.symm).trans (unpack_pair _)
    · change (⟨omitState8R2.1,omitState8R2.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C2.symm).trans (unpack_pair _)
    · change (⟨omitState8R3.1,omitState8R3.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C3.symm).trans (unpack_pair _)
    · change (⟨omitState8R4.1,omitState8R4.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C4.symm).trans (unpack_pair _)
    · change (⟨omitState8R5.1,omitState8R5.2⟩ : Window) = rankAfter omitState7 omitGroup8.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) omitState8C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match omitState7 omitGroup8 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood8 : Exact (referenceRun [1] [116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo8 omitHi8 omitState8 := by
  have fit : fits omitLo7 omitHi7 omitGroup8=true := by decide +kernel
  have checked := run_exact omitGroup8 [1] [80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo7 omitHi7 omitState7 fit omitGood7
  exact transfer_rows (omitEdge8) checked
private def insertLo0 : List ℕ := [0,0,0,0,17301630,0]
private def insertHi0 : List ℕ := [34657548,181124736,324904524,455797741,584221344,0]

private def selectedState : Saved := onlyRow omitState8 2
private def selectedRef : List ℕ := R86RankSplit.keepRow (referenceRun [1] lowWeights) 2

private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  intro k hk q cap lower upper
  rw [selectedState, onlyAt _ _ _ hk, selectedRef, R86RankSplit.kept _ _ _ hk]
  by_cases eq : k=2
  · subst k
    have lowerFits : limit omitLo8 2 ≤ limit insertLo0 2 := by decide
    have upperFits : limit insertHi0 2 ≤ limit omitHi8 2 := by decide
    exact omitGood8 2 (by decide) q cap (Nat.le_trans lowerFits lower)
      (Nat.lt_of_lt_of_le upper upperFits)
  · simp [eq,empty,expanded]

private def insertGroup1 : List Step := [⟨128423603,[0,0,0,0,17301630,0],[8325385,163081151,309548339,453328127,584221344,0]⟩,⟨130893217,[0,0,0,0,17301630,0],[0,139218602,293974368,440441556,584221344,0]⟩,⟨143779788,[0,0,0,0,17301630,0],[0,122524765,282998390,437754156,584221344,0]⟩,⟨146467188,[0,0,0,0,17301630,0],[0,99646273,268991953,429465578,584221344,0]⟩,⟨154755766,[0,0,0,0,17301630,0],[0,72660769,254402039,423747719,584221344,0]⟩,⟨160473625,[0,0,0,0,17301630,0],[0,44946163,233134394,414875664,584221344,0]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,17301630,0]
private def insertHi1 : List ℕ := [0,44946163,233134394,414875664,584221344,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R0 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C0 : rankPair (rankAfter selectedState insertGroup1.reverse 0) = insertState1R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R1 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C1 : rankPair (rankAfter selectedState insertGroup1.reverse 1) = insertState1R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R2 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C2 : rankPair (rankAfter selectedState insertGroup1.reverse 2) = insertState1R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R3 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C3 : rankPair (rankAfter selectedState insertGroup1.reverse 3) = insertState1R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R4 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C4 : rankPair (rankAfter selectedState insertGroup1.reverse 4) = insertState1R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1R5 : ℕ × ℕ := eval% rankPair (rankAfter selectedState insertGroup1.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState1C5 : rankPair (rankAfter selectedState insertGroup1.reverse 5) = insertState1R5 := by decide +kernel
private def insertState1 : Saved := [insertState1R0,insertState1R1,insertState1R2,insertState1R3,insertState1R4,insertState1R5]
private theorem insertEdge1 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState1) k = row (unpack (run selectedState insertGroup1)) k := by
  have point : row (unpack insertState1) k = rankAfter selectedState insertGroup1.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState1R0.1,insertState1R0.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C0.symm).trans (unpack_pair _)
    · change (⟨insertState1R1.1,insertState1R1.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C1.symm).trans (unpack_pair _)
    · change (⟨insertState1R2.1,insertState1R2.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C2.symm).trans (unpack_pair _)
    · change (⟨insertState1R3.1,insertState1R3.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C3.symm).trans (unpack_pair _)
    · change (⟨insertState1R4.1,insertState1R4.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C4.symm).trans (unpack_pair _)
    · change (⟨insertState1R5.1,insertState1R5.2⟩ : Window) = rankAfter selectedState insertGroup1.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState1C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match selectedState insertGroup1 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood1 : Exact (referenceRun selectedRef [160473625,154755766,146467188,143779788,130893217,128423603]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  exact transfer_rows (insertEdge1) checked

private def insertGroup2 : List Step := [⟨169345680,[0,0,0,0,17301630,0],[0,22816559,214291843,402480074,584221344,0]⟩,⟨181741270,[0,0,0,0,17301630,0],[0,6379446,204557829,396033113,584221344,0]⟩,⟨188188231,[0,0,0,0,17301630,0],[0,0,194567677,392746060,584221344,0]⟩,⟨191475284,[0,0,0,0,17301630,0],[0,0,166696409,386042961,584221344,0]⟩,⟨198178383,[0,0,0,0,17301630,0],[0,0,130503398,364874792,584221344,0]⟩,⟨219346552,[0,0,0,0,17301630,0],[0,0,107683081,349849950,584221344,0]⟩]
private def insertLo2 : List ℕ := [0,0,0,0,17301630,0]
private def insertHi2 : List ℕ := [0,0,107683081,349849950,584221344,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C0 : rankPair (rankAfter insertState1 insertGroup2.reverse 0) = insertState2R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C1 : rankPair (rankAfter insertState1 insertGroup2.reverse 1) = insertState2R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C2 : rankPair (rankAfter insertState1 insertGroup2.reverse 2) = insertState2R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C3 : rankPair (rankAfter insertState1 insertGroup2.reverse 3) = insertState2R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C4 : rankPair (rankAfter insertState1 insertGroup2.reverse 4) = insertState2R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState2R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState1 insertGroup2.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState2C5 : rankPair (rankAfter insertState1 insertGroup2.reverse 5) = insertState2R5 := by decide +kernel
private def insertState2 : Saved := [insertState2R0,insertState2R1,insertState2R2,insertState2R3,insertState2R4,insertState2R5]
private theorem insertEdge2 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState2) k = row (unpack (run insertState1 insertGroup2)) k := by
  have point : row (unpack insertState2) k = rankAfter insertState1 insertGroup2.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState2R0.1,insertState2R0.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C0.symm).trans (unpack_pair _)
    · change (⟨insertState2R1.1,insertState2R1.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C1.symm).trans (unpack_pair _)
    · change (⟨insertState2R2.1,insertState2R2.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C2.symm).trans (unpack_pair _)
    · change (⟨insertState2R3.1,insertState2R3.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C3.symm).trans (unpack_pair _)
    · change (⟨insertState2R4.1,insertState2R4.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C4.symm).trans (unpack_pair _)
    · change (⟨insertState2R5.1,insertState2R5.2⟩ : Window) = rankAfter insertState1 insertGroup2.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState2C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState1 insertGroup2 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood2 : Exact (referenceRun selectedRef [219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo2 insertHi2 insertState2 := by
  have fit : fits insertLo1 insertHi1 insertGroup2=true := by decide +kernel
  have checked := run_exact insertGroup2 selectedRef [160473625,154755766,146467188,143779788,130893217,128423603] insertLo1 insertHi1 insertState1 fit insertGood1
  exact transfer_rows (insertEdge2) checked

private def insertGroup3 : List Step := [⟨234371394,[0,0,0,0,17301630,0],[0,0,83714900,342054475,584221344,0]⟩,⟨242166869,[0,0,0,0,17301630,0],[0,0,59158627,325881769,584221344,0]⟩,⟨258339575,[0,0,0,0,17301630,0],[0,0,37819183,317498202,584221344,0]⟩,⟨266723142,[0,0,0,0,17301630,0],[0,0,0,304542325,584221344,0]⟩,⟨279679019,[0,0,0,0,17301630,0],[0,0,0,277220442,584221344,0]⟩,⟨307000902,[0,0,0,0,17301630,0],[0,0,0,272479203,584221344,0]⟩]
private def insertLo3 : List ℕ := [0,0,0,0,17301630,0]
private def insertHi3 : List ℕ := [0,0,0,272479203,584221344,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C0 : rankPair (rankAfter insertState2 insertGroup3.reverse 0) = insertState3R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C1 : rankPair (rankAfter insertState2 insertGroup3.reverse 1) = insertState3R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C2 : rankPair (rankAfter insertState2 insertGroup3.reverse 2) = insertState3R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C3 : rankPair (rankAfter insertState2 insertGroup3.reverse 3) = insertState3R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C4 : rankPair (rankAfter insertState2 insertGroup3.reverse 4) = insertState3R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState3R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState2 insertGroup3.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState3C5 : rankPair (rankAfter insertState2 insertGroup3.reverse 5) = insertState3R5 := by decide +kernel
private def insertState3 : Saved := [insertState3R0,insertState3R1,insertState3R2,insertState3R3,insertState3R4,insertState3R5]
private theorem insertEdge3 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState3) k = row (unpack (run insertState2 insertGroup3)) k := by
  have point : row (unpack insertState3) k = rankAfter insertState2 insertGroup3.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState3R0.1,insertState3R0.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C0.symm).trans (unpack_pair _)
    · change (⟨insertState3R1.1,insertState3R1.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C1.symm).trans (unpack_pair _)
    · change (⟨insertState3R2.1,insertState3R2.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C2.symm).trans (unpack_pair _)
    · change (⟨insertState3R3.1,insertState3R3.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C3.symm).trans (unpack_pair _)
    · change (⟨insertState3R4.1,insertState3R4.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C4.symm).trans (unpack_pair _)
    · change (⟨insertState3R5.1,insertState3R5.2⟩ : Window) = rankAfter insertState2 insertGroup3.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState3C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState2 insertGroup3 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood3 : Exact (referenceRun selectedRef [307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo3 insertHi3 insertState3 := by
  have fit : fits insertLo2 insertHi2 insertGroup3=true := by decide +kernel
  have checked := run_exact insertGroup3 selectedRef [219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo2 insertHi2 insertState2 fit insertGood2
  exact transfer_rows (insertEdge3) checked

private def insertGroup4 : List Step := [⟨311742141,[0,0,0,0,17301630,0],[0,0,0,227295645,584221344,0]⟩,⟨356925699,[0,0,0,0,17301630,0],[0,0,0,211196237,584221344,0]⟩,⟨373025107,[0,0,0,0,17301630,0],[0,0,0,183161169,584221344,0]⟩,⟨401060175,[0,0,0,0,17301630,0],[0,0,0,165599065,584221344,0]⟩,⟨418622279,[0,0,0,0,17301630,0],[0,0,0,147466406,584221344,0]⟩,⟨436754938,[0,0,0,0,17301630,0],[0,0,0,141293287,584221344,0]⟩]
private def insertLo4 : List ℕ := [0,0,0,0,17301630,0]
private def insertHi4 : List ℕ := [0,0,0,141293287,584221344,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C0 : rankPair (rankAfter insertState3 insertGroup4.reverse 0) = insertState4R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C1 : rankPair (rankAfter insertState3 insertGroup4.reverse 1) = insertState4R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C2 : rankPair (rankAfter insertState3 insertGroup4.reverse 2) = insertState4R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C3 : rankPair (rankAfter insertState3 insertGroup4.reverse 3) = insertState4R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C4 : rankPair (rankAfter insertState3 insertGroup4.reverse 4) = insertState4R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState4R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState3 insertGroup4.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState4C5 : rankPair (rankAfter insertState3 insertGroup4.reverse 5) = insertState4R5 := by decide +kernel
private def insertState4 : Saved := [insertState4R0,insertState4R1,insertState4R2,insertState4R3,insertState4R4,insertState4R5]
private theorem insertEdge4 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState4) k = row (unpack (run insertState3 insertGroup4)) k := by
  have point : row (unpack insertState4) k = rankAfter insertState3 insertGroup4.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState4R0.1,insertState4R0.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C0.symm).trans (unpack_pair _)
    · change (⟨insertState4R1.1,insertState4R1.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C1.symm).trans (unpack_pair _)
    · change (⟨insertState4R2.1,insertState4R2.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C2.symm).trans (unpack_pair _)
    · change (⟨insertState4R3.1,insertState4R3.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C3.symm).trans (unpack_pair _)
    · change (⟨insertState4R4.1,insertState4R4.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C4.symm).trans (unpack_pair _)
    · change (⟨insertState4R5.1,insertState4R5.2⟩ : Window) = rankAfter insertState3 insertGroup4.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState4C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState3 insertGroup4 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood4 : Exact (referenceRun selectedRef [436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo4 insertHi4 insertState4 := by
  have fit : fits insertLo3 insertHi3 insertGroup4=true := by decide +kernel
  have checked := run_exact insertGroup4 selectedRef [307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo3 insertHi3 insertState3 fit insertGood3
  exact transfer_rows (insertEdge4) checked

private def insertGroup5 : List Step := [⟨442928057,[0,0,0,0,17301630,0],[0,0,0,122380848,584221344,0]⟩,⟨461840496,[0,0,0,0,17301630,0],[0,0,0,89522195,584221344,0]⟩,⟨494699149,[0,0,0,0,17301630,0],[0,0,0,68983764,584221344,0]⟩,⟨515237580,[0,0,0,0,17301630,0],[0,0,0,47812354,584221344,0]⟩,⟨536408990,[0,0,0,0,17301630,0],[0,0,0,40612334,584221344,0]⟩]
private def insertLo5 : List ℕ := [0,0,0,0,17301630,0]
private def insertHi5 : List ℕ := [0,0,0,40612334,584221344,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C0 : rankPair (rankAfter insertState4 insertGroup5.reverse 0) = insertState5R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C1 : rankPair (rankAfter insertState4 insertGroup5.reverse 1) = insertState5R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C2 : rankPair (rankAfter insertState4 insertGroup5.reverse 2) = insertState5R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C3 : rankPair (rankAfter insertState4 insertGroup5.reverse 3) = insertState5R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C4 : rankPair (rankAfter insertState4 insertGroup5.reverse 4) = insertState5R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState5R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState4 insertGroup5.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState5C5 : rankPair (rankAfter insertState4 insertGroup5.reverse 5) = insertState5R5 := by decide +kernel
private def insertState5 : Saved := [insertState5R0,insertState5R1,insertState5R2,insertState5R3,insertState5R4,insertState5R5]
private theorem insertEdge5 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState5) k = row (unpack (run insertState4 insertGroup5)) k := by
  have point : row (unpack insertState5) k = rankAfter insertState4 insertGroup5.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState5R0.1,insertState5R0.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C0.symm).trans (unpack_pair _)
    · change (⟨insertState5R1.1,insertState5R1.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C1.symm).trans (unpack_pair _)
    · change (⟨insertState5R2.1,insertState5R2.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C2.symm).trans (unpack_pair _)
    · change (⟨insertState5R3.1,insertState5R3.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C3.symm).trans (unpack_pair _)
    · change (⟨insertState5R4.1,insertState5R4.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C4.symm).trans (unpack_pair _)
    · change (⟨insertState5R5.1,insertState5R5.2⟩ : Window) = rankAfter insertState4 insertGroup5.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState5C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState4 insertGroup5 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood5 : Exact (referenceRun selectedRef [536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo5 insertHi5 insertState5 := by
  have fit : fits insertLo4 insertHi4 insertGroup5=true := by decide +kernel
  have checked := run_exact insertGroup5 selectedRef [436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo4 insertHi4 insertState4 fit insertGood4
  exact transfer_rows (insertEdge5) checked

private def insertGroup6 : List Step := [⟨543609010,[0,0,0,0,17301630,0],[0,0,0,18576904,584221344,0]⟩,⟨565644440,[0,0,0,0,17301630,0],[0,0,0,0,584221344,0]⟩,⟨588343089,[0,0,0,0,17301630,0],[0,0,0,0,584221344,0]⟩,⟨603850478,[0,0,0,0,17301630,0],[0,0,0,0,584221344,0]⟩,⟨611718133,[0,0,0,0,17301630,0],[0,0,0,0,584221344,0]⟩,⟨660550758,[0,0,0,0,17301630,0],[0,0,0,0,584221344,0]⟩]
private def insertLo6 : List ℕ := [0,0,0,0,17301630,0]
private def insertHi6 : List ℕ := [0,0,0,0,584221344,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R0 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C0 : rankPair (rankAfter insertState5 insertGroup6.reverse 0) = insertState6R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R1 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C1 : rankPair (rankAfter insertState5 insertGroup6.reverse 1) = insertState6R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R2 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C2 : rankPair (rankAfter insertState5 insertGroup6.reverse 2) = insertState6R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R3 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C3 : rankPair (rankAfter insertState5 insertGroup6.reverse 3) = insertState6R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R4 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C4 : rankPair (rankAfter insertState5 insertGroup6.reverse 4) = insertState6R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState6R5 : ℕ × ℕ := eval% rankPair (rankAfter insertState5 insertGroup6.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertState6C5 : rankPair (rankAfter insertState5 insertGroup6.reverse 5) = insertState6R5 := by decide +kernel
private def insertState6 : Saved := [insertState6R0,insertState6R1,insertState6R2,insertState6R3,insertState6R4,insertState6R5]
private theorem insertEdge6 (k : ℕ) (h : k ≤ 5) :
  row (unpack insertState6) k = row (unpack (run insertState5 insertGroup6)) k := by
  have point : row (unpack insertState6) k = rankAfter insertState5 insertGroup6.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨insertState6R0.1,insertState6R0.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C0.symm).trans (unpack_pair _)
    · change (⟨insertState6R1.1,insertState6R1.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C1.symm).trans (unpack_pair _)
    · change (⟨insertState6R2.1,insertState6R2.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C2.symm).trans (unpack_pair _)
    · change (⟨insertState6R3.1,insertState6R3.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C3.symm).trans (unpack_pair _)
    · change (⟨insertState6R4.1,insertState6R4.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C4.symm).trans (unpack_pair _)
    · change (⟨insertState6R5.1,insertState6R5.2⟩ : Window) = rankAfter insertState5 insertGroup6.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) insertState6C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match insertState5 insertGroup6 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood6 : Exact (referenceRun selectedRef [660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) insertLo6 insertHi6 insertState6 := by
  have fit : fits insertLo5 insertHi5 insertGroup6=true := by decide +kernel
  have checked := run_exact insertGroup6 selectedRef [536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] insertLo5 insertHi5 insertState5 fit insertGood5
  exact transfer_rows (insertEdge6) checked
private def finishLo0 : List ℕ := [0,0,0,0,17301630,1287127040]
private def finishHi0 : List ℕ := [0,0,0,0,584221344,1287651328]

private def checkpointState : Saved := checkpointSaved insertState6 0 5
private def checkpointRef : List ℕ :=
  OMACheckpointPartition.rankWindow (referenceRun selectedRef [660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603]) 0 5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood0 : Exact checkpointRef finishLo0 finishHi0 checkpointState := by
  apply selectCheckpoint
  intro k hk ka kb q cap lower upper
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [limit,finishLo0,finishHi0] at lower upper
  all_goals first | omega | exact insertGood6 4 (by decide) q cap lower upper

private def finishGroup1 : List Step := [⟨703429984,[0,0,0,0,17301630,1287127040],[0,0,0,0,575401013,1287651328]⟩,⟨712250315,[0,0,0,0,17301630,1287127040],[0,0,0,0,557511766,1287651328]⟩,⟨730139562,[0,0,0,0,17301630,1287127040],[0,0,0,0,530048681,1287651328]⟩,⟨757602647,[0,0,0,0,17301630,1287127040],[0,0,0,0,501818049,1287651328]⟩,⟨785833279,[0,0,0,0,17301630,1287127040],[0,0,0,0,492234827,1287651328]⟩,⟨795416501,[0,0,0,0,17301630,1287127040],[0,0,0,0,432881832,1287651328]⟩]
private def finishLo1 : List ℕ := [0,0,0,0,17301630,1287127040]
private def finishHi1 : List ℕ := [0,0,0,0,432881832,1287651328]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R0 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C0 : rankPair (rankAfter checkpointState finishGroup1.reverse 0) = finishState1R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R1 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C1 : rankPair (rankAfter checkpointState finishGroup1.reverse 1) = finishState1R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R2 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C2 : rankPair (rankAfter checkpointState finishGroup1.reverse 2) = finishState1R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R3 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C3 : rankPair (rankAfter checkpointState finishGroup1.reverse 3) = finishState1R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R4 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C4 : rankPair (rankAfter checkpointState finishGroup1.reverse 4) = finishState1R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1R5 : ℕ × ℕ := eval% rankPair (rankAfter checkpointState finishGroup1.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState1C5 : rankPair (rankAfter checkpointState finishGroup1.reverse 5) = finishState1R5 := by decide +kernel
private def finishState1 : Saved := [finishState1R0,finishState1R1,finishState1R2,finishState1R3,finishState1R4,finishState1R5]
private theorem finishEdge1 (k : ℕ) (h : k ≤ 5) :
  row (unpack finishState1) k = row (unpack (run checkpointState finishGroup1)) k := by
  have point : row (unpack finishState1) k = rankAfter checkpointState finishGroup1.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨finishState1R0.1,finishState1R0.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C0.symm).trans (unpack_pair _)
    · change (⟨finishState1R1.1,finishState1R1.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C1.symm).trans (unpack_pair _)
    · change (⟨finishState1R2.1,finishState1R2.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C2.symm).trans (unpack_pair _)
    · change (⟨finishState1R3.1,finishState1R3.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C3.symm).trans (unpack_pair _)
    · change (⟨finishState1R4.1,finishState1R4.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C4.symm).trans (unpack_pair _)
    · change (⟨finishState1R5.1,finishState1R5.2⟩ : Window) = rankAfter checkpointState finishGroup1.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState1C5.symm).trans (unpack_pair _)
  exact point.trans (rank_match checkpointState finishGroup1 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood1 : Exact (referenceRun checkpointRef [795416501,785833279,757602647,730139562,712250315,703429984]) finishLo1 finishHi1 finishState1 := by
  have fit : fits finishLo0 finishHi0 finishGroup1=true := by decide +kernel
  have checked := run_exact finishGroup1 checkpointRef [] finishLo0 finishHi0 checkpointState fit finishGood0
  exact transfer_rows (finishEdge1) checked

private def finishGroup2 : List Step := [⟨854769496,[0,0,0,0,17301630,1287127040],[0,0,0,0,412378527,1287651328]⟩,⟨875272801,[0,0,0,0,17301630,1287127040],[0,0,0,0,380934715,1287651328]⟩,⟨906716613,[0,0,0,0,17301630,1287127040],[0,0,0,0,337700889,1287651328]⟩,⟨949950439,[0,0,0,0,17301630,1287127040],[0,0,0,0,281505733,1287651328]⟩,⟨1006145595,[0,0,0,0,17301630,1287127040],[0,0,0,0,234783879,1287651328]⟩,⟨1052867449,[0,0,0,0,17301630,1287127040],[0,0,0,0,174115180,1287651328]⟩,⟨1113536148,[0,0,0,0,17301630,1287127040],[0,0,0,0,123722562,1287651328]⟩,⟨1163928766,[0,0,0,0,17301630,1287127040],[0,0,0,0,84820205,1287651328]⟩,⟨1202831123,[0,0,0,0,17301630,1287127040],[0,0,0,0,44950717,1287651328]⟩,⟨1242700611,[0,0,0,0,17301630,1287127040],[0,0,0,0,17825918,1287651328]⟩,⟨1269825410,[0,0,0,0,0,1287127040],[0,0,0,0,0,1287651328]⟩]
private def finishLo2 : List ℕ := [0,0,0,0,0,1287127040]
private def finishHi2 : List ℕ := [0,0,0,0,0,1287651328]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2 : Saved := eval% run finishState1 finishGroup2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishEdge2 : run finishState1 finishGroup2 = finishState2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood2 : Exact (referenceRun checkpointRef [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984]) finishLo2 finishHi2 finishState2 := by
  have fit : fits finishLo1 finishHi1 finishGroup2=true := by decide +kernel
  have checked := run_exact finishGroup2 checkpointRef [795416501,785833279,757602647,730139562,712250315,703429984] finishLo1 finishHi1 finishState1 fit finishGood1
  rw [finishEdge2] at checked
  exact checked
private theorem bitViaTerminalSlice (w : Window) (mask a width i : ℕ) (target : Bool)
    (inside : i < width)
    (computed : FourthExchange.GlobalLow.slice w.bits w.offset a width = mask)
    (exactBit : (expanded w).testBit (a+i) = target) :
    mask.testBit i = target := by
  calc
    mask.testBit i = (FourthExchange.GlobalLow.slice w.bits w.offset a width).testBit i :=
      congrArg (fun bits : ℕ => bits.testBit i) computed.symm
    _ = (expanded w).testBit (a+i) :=
      FourthExchange.GlobalLow.bit_slice w.bits w.offset a width i inside
    _ = target := exactBit

open FourthQuotientCount R86RankSplit

private def checkpoint (cap split first last : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  let seed := keepRow (ref cap [1] lo) 2
  let earlier := ref cap seed (hi.drop split)
  (lookup (ref cap (OMACheckpointPartition.rankWindow earlier first last)
    (hi.take split)) 5).testBit q


private def terminal : Window := row (unpack finishState2) 5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_exact :
    FourthExchange.GlobalLow.slice terminal.bits terminal.offset 1287127040 524288 = modelMask := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = checkpoint 1287651327 17 0 5 lowWeights highWeights (1287127040+i) := by
  apply bitViaTerminalSlice terminal modelMask 1287127040 524288 i _ inside mask_exact
  have clipped := finishGood2 5 (by decide) (1287127040+i)
    (by change 1287127040+i≤1287651327; omega)
    (by change 1287127040≤1287127040+i; omega) (by change 1287127040+i<1287651328; omega)
  change (expanded terminal).testBit (1287127040+i) = _ at clipped
  have dropOrder : highWeights.drop 17 = [660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603] := by decide
  have takeOrder : highWeights.take 17 = [1269825410,1242700611,1202831123,1163928766,1113536148,1052867449,1006145595,949950439,906716613,875272801,854769496,795416501,785833279,757602647,730139562,712250315,703429984] := by decide
  simpa only [checkpointRef,selectedRef,checkpoint,dropOrder,takeOrder,shared_reference] using clipped

end HighBand
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro i inside
  exact HighBand.result i inside
