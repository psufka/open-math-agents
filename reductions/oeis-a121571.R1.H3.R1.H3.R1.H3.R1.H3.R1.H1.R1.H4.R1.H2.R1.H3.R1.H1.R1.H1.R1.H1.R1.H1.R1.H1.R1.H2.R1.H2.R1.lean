import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
namespace R87SeedPartition
open FourthQuotientCount R87RankSplit

/-- Split a seed at the sum threshold, retaining its absolute bit positions. -/
private def partBits (upper : Bool) (cut bits : ℕ) : ℕ :=
  if upper then (bits >>> cut) <<< cut else bits &&& ((1 <<< cut)-1)

private theorem parts_join (cut bits : ℕ) :
    partBits false cut bits ||| partBits true cut bits = bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < cut
  · simp [partBits,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,low,show ¬cut≤i by omega]
  · have upper : cut≤i := by omega
    simp [partBits,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,low,upper,show cut+(i-cut)=i by omega,
      show i-cut+cut=i by omega]

private def seed (upper : Bool) (cut : ℕ) (rows : List ℕ) (rank : ℕ) : List ℕ :=
  (List.range 7).map (fun j => if j=rank then partBits upper cut (lookup rows rank) else 0)

private theorem seed_at (upper : Bool) (cut : ℕ) (rows : List ℕ) (rank j : ℕ) (hj:j≤6) :
    lookup (seed upper cut rows rank) j =
      if j=rank then partBits upper cut (lookup rows rank) else 0 := by
  simp [seed,lookup,List.getElem?_range (show j<7 by omega)]

private def branch (cut : ℕ) (upper : Bool) (cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (seed upper cut (ref cap [1] lo) rank) hi) 6).testBit q

private theorem split (cut cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) (h:q≤cap) :
    R87RankSplit.branch cap rank lo hi q =
      (branch cut false cap rank lo hi q || branch cut true cap rank lo hi q) := by
  let x := ref cap [1] lo
  let l := seed false cut x rank
  let r := seed true cut x rank
  have same : ∀ j≤6, lookup (mergeRows l r) j=lookup (keepRow x rank) j := by
    intro j hj
    rw [merged _ _ _ hj,kept _ _ _ hj]
    dsimp only [l,r]
    rw [seed_at _ _ _ _ _ hj,seed_at _ _ _ _ _ hj]
    by_cases eq:j=rank
    · simp only [eq,if_pos rfl,parts_join]
    · simp [eq]
  have consecutive := ref_congr cap (mergeRows l r) (keepRow x rank) hi same 6 (by decide)
  change (lookup (ref cap (keepRow x rank) hi) 6).testBit q = _
  rw [← consecutive,ref_merge _ _ _ _ 6 (by decide) q h]
  rfl

end R87SeedPartition

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
private def lowWeights : List ℕ := [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]
private def leftMask : ℕ := 0xed2e7a3e237208cfc1516c8438fa5af0521cb2a0ed23c4d294204b0de898b029917f52f14c1abbc2526978163865934910250bcd96cc2a66eeb8a7911b2a1907b4459f4b0334f301a110d30029f923cade702c1065d905511e14a55b6444b74d20928f8e29fc7a101d1440ebc08f0d99ed592f2ae6f8653c4342b5590407c22c592def854dadf323cae97e686c0d914f7c6e34159a65cb96e31937a29a27e2703ab980d07de1330334e5894c24236d4cde0eea1b0838d218652ba3bd1fee024331c397a8d7f253a9348e0766ee7244d1d002fbc268c934744a00e1a03d14a46bbfb492cb42bba721c194b80634078fb33dce2ccfb60b69c501e243b99b09de48fb621ac4cd2067f6a03889d106d3f06878d1874dd3c97912fde71e538be8cf3e6403319f38c74c885269d747c96031a81b2c1abedee2e3d0190e2821221c8cd845a12c4f930fa814a4519a0edb6a4908114e0614c213683900925f7e8e730cc8c76a6f007605a24f2e7e20980e8521ebf69744f21b00fc73cc4dc2430b70199a2b94417e0d006fca6f3669b20c1346d232914c9be0dc9bf6e8d6ee5eb26a25a6b48826d176773b94460bd4079cf4be6014d0898c968696609a77d82ef421524d07da52e7b003b16997009a081b64d8c74233b050d844a0376c1d99cc4c422aa40644126ef10d39a17ce562ba82fea412f8feaf03c438c5fc592a504ff26d4131eb44ca851164cdd04bc19d74e8c2c9e33e416313d0968aed6db1c2ba434fa5f04029d592f26df1b10ac32ee3f769ee896f45b66fb38495a6ca7d99795282fd867ca8cf7920acef9fbbda82e61be0c90592c4c2f51decfc87c372ac29b31f44f8be8d72e788b55a29a57cb152c2d576f8a8237316a6190ad6b5cd0c27367b86814b9f295d1aa0885147bdfda6ba222881b96cbbd4b639b041216abbac8899f9ca432e0319dced2ceced7010493e2c7dd8118f01eb83f9970bc25b6a1672f26ff6c7815a940c9ca6c31196d0bd04591e1f3140acb6fd261fe147c0cd5b49b40f7445c2767b11fbc08da9b81e44dd2184ab3252f886500370699bfeccb0e4904157cf2669b18f01f63e6966388b12673833011171884f847733d01d8a6406b9741e78349ab4e7525c0098b022bc2d8e31641cf46a9dc3ae83ecdbd137ca95ba5727c7cae9040125f0a38c019742f92c6c8a8b7505db583426e82d33d8c276ab206ffad92380468631dfdfcb05585484a0686ab3153e09847e27844a7b9e63a1bc5f88a1ce2c0b2683a1da6653f0dddcdf42a44a3077b0795873b99b30c98a043573a195e906697a84cf108a85b3941154959208c2194056e06e4da062128054e1a253a876e648b7e01a46fcb3c0210f40513f39039ef5761745947249b9cca26049693114d8bc282616c8b412c715482973c875a2297338a4341495006e18c62c491845fab714e304c6c32de34c40a8602015c26ed3c63d61da7a840465b8468cbd26d1aa1c7eae88954d6506bca93563993f7515f150a192cd86ee940710321d2dc0331199c921f9159be2d1cafe56f1107388b06d55619e3062dd8934c9e07b842ea60812c89c1e0df3186d39272428a5158e25dfd0774831ff0587180153c4dd27cc3686d6dfd03077c90b6080171270db72c1e0ca1eb87e19e36ce79e99863a408d00ebb86d0f654011cbe4490fd8f64abf00a002c92b8b5bb494480c7152f8c60ec1ff39884b266f777a0c84b2c18229039990d7702889e0416205816eaed78f40c368e20378e3062e3624439e848c017b4edb55c31d248490fd94739c55db8058c35460187b84a30dba4322dff8a7f72c0bc8dcb674278460a5b38e486608340aee084e018904cc2955dd7dda887de2359b089d20258f9a4987fda3b532ed907d820c30fb26b29920cae324f824cca4e1cc79045e0a868a31397c95a55c17432178d6c8936abb2978b7b257833c6f9d67f375f218918e9374b9a88f9ff670d893621097e0570365f65b4083798b4ff596107110164fa9f70ecb0649ed3ed1d213c092014930e099660c10663cb196eb93bcc7b09d1d984207c2170085a35d96a8962244b2c618d79cc04579333131c3346bd3e591bcd5c95d0395b6c81ce65b23049b1cae77b2608110f64ee3fd133244c77a751533c89ce5cd1f41da34442b0749d976948e31c232079c94c7e5a83ec00247c3273b8d38a99c4118930449214663352996a4ec1618018ee68413431d02cd9d6d0d718ec82a66120075c2ad85d98348fb04988355b1a01a4932433610dd8ba644f73649435cf0e364e5946dbfe27698079528c2acead00084e24b9e6729868a2f11e2d29e602915623e1db799a34a179dd8f93ce9240be4ac07a4240170048059c2c8777d538530d0696a5166c86e3b8256249d8f0ca7a03e9a15b3c32327b4d7cb0dda2307ca114603cb9ffd91fef4f575bab4a05e032fa322b0c236a91271eb9465c6f3633839cd7e342d1804dc0d011613517833071012b80fcfe4b92a01932d425e8e4ab2c9d825905c4fac7a97f01509df584f2ec66601545903ea903f5a95106cb3572337a6c61b4354ad424ca72676043499486983c5de05944fe6008daad4c48d6edc3356a5616f2767b45d876cb155889ca4627ba6fd0adcd26dc6e33b49cb2d937e9ae59d336173209ba28e5ee75ab5e4ad00521f1437cdf8ecd16619c167f4923031096c892eae101f0837128d411a91ab7ece3c3ed99acae46c132ffb35586dc5637750170ce6d10af9cae8dfd92f23234640e473cfa44768613a76929b7616f50ae1932269d2e3557bcd1d2b4da8003a81e4ced5b20190b9c165f5d1f4127a81047db46e93d66616dc29bb2167f3135ab2ecea5653419848b92ec409b3981fd157016411c241427b2f37a10cb86fda701c6eb26c7872b5f018d0b267083dc3eef90912b4be337c500ed8785629871b7d2d28c38bafdd99ae41553ee9142c249a0ed427521840c4c1ace20d95c1d63224510085fbc80322aa188d5042a661986e8018407fd1a00d27ee02113d7744468f61ab2ac0d0e743389ea45b4da9a913a13176bf314571c5549c6787b13468813462d0a94eb263c083777cd3546a003d5c58f104538002ffda3f4b12c73ac8162a623ecf198ecf0e0b0d7a04a16110b3cf1fcfa443b66bcb15e3dd622011a9f0c0ab3a3c3c8dfe2ce750b5bc395ed06564b9a852d701d248a9c1a4e723f9869984e493dfd65515c3d65fd91106d966e72aeb9cb93a6f7bd8b98f18627577d0d645d8b6284046e5d233e3072aa43182a566c8389b150b2df96a9c578a4d8e3065c1d56c1465181880ed9a2795213bf31fc23905005ac37c1329e01590ae8295193147a413c73f5a27797ff8e51d1191547736f58a85c8e9f6edd186f9c330cb42bbe99826c934e30082085047433ab76e5b7d7e3064188b652e571b3b5e64db3ca3ec6ecd67e21c59efdda368f50f3555926c8e7eb2ca704d37531ed01adf9636d15cf8d920c9ba001e7b058c370cb68efc424b23ae0cc1c44e423ba463d5bb492620c6c9448e11ec12cebcb27338425c4dbce08be4f0d73c021a698078d5835650787688e606cd1f5a595869143796171498cf86210ab009866f653a518be2e6a44200d8c4b0ea0265bf6c57b4526ea3082b066c528c69af0a9d02635f2efb487484f8bfd1523f18eb4ab087a0c818a0c002e101712d4b18c8c4f8a1813d003d0a3837ad89ad0e65b63d03884a27e2bad8c8ac50c03923c5015254d3ca995cf44fc88788a2803c2ece216cc8bbca487c30cb6c838712820bec296b0e49c1ebcdcb21cf53689501c418a3e87b24a457343c8975b93e340d11728782cc0912b9eccea5a22bd80843f9d3c79f038052c6b605451f605bacb12311001f14563979a2417442792214c92a3fc9f705fe21064de2e88bc44f08e997326c7c1a6c03b222be9443d3166c92d4dc12f25c29f53857f49eaa6c835c41831501bf8959160299b284100c7af52ac176b17d31642462f85ae225988c39749c2f4d388e9bc5f4124ff9ac48932360ff2c968bd3a501b8bd8f2307e4dd1196a7e31ec3bee8eafc038c82a5474dcaeaad30c2a4f7047c130ae41065bd19b66d23db21abe611ac22c9b760d944888e426c3380f5f317b085302b2667a3626cc0e600616a09901483e5226733259d2df60e93ac584b50da69b44d1e487d318b641829cc66434a7138dcfb19b8f28d66cf6306b8f64c69cee5579dd95cfa19289788aabf213508594ec0ca27c919cac208e41fbac2bce26e29b4151e80e3aa70029df85222cfa1caccaea74ae191812a24ebd930b9054930430b93a019a0a861907093f269ec438a51744fe122711f8fc81a834ca93c9cb8cf51923e8bece5811575308fc0e406695b1d903b4e7b1b3b2fc0a592728381cc48f7a2db367741e55625312fce24231653c09df8792370f943e8b02770cad4cfeacf9802ac8b9706f27e4bf138e24a2def70079f62632bf23b4a74d2932ef386fcc6d0f4cfb3ed301426c9bfe9d33421e573f13f9ac721202c0ba61e40b5997a8190d45dd16748b62cebc04edaf809a63b951346ec27644a15ec1597f493309a879ff20a605fa86dc2ea40bc100fbd44a2db05981f336432b2b412c8c1f57e93a099a92e207a36c10c268f0ac095a78708bff95e04385ba277d0bc8c70c692578795147de6a6a84935d1b436083347318e0273d835cf2ae162695f18664ee2229242fd41534832aea0f705c132921cada24d63493b04c1c610ae113c9c24335b63c75d152d134101f61546857c88990e0cbc285522c2d1a3eb49b43b5e20d71221e020c80a078b818e51897eae6f94aca037b511e19b740e6d753aa834d15e6aa6303c98a2ace90a8ef25e05df326f9d40c41bdc5ae3f41da3ad334279aa786835d401b79ec42e162065bd9122668b92e31ff447aa218388609cb4eab3d4048aef45f5f88098079a390870606a2a06681f87366ad04f19805e13caa3737c31a775fa708ea858a9282308c3c41da69759d954c354ad753e8c3a70c5b2868f004fe0760af71145c967301287a4458e5950106986a90c60f1e024cdecd119e30d3eeb03086603c026c147ace238325f870637cbfdcc205c66f81b9f444784598430fde0825958006ccb067928813c788e5967258103927ac23d8f3014cc185fa79b24e86e514711521dfa0c67c6f2374924237d1945b869c8b363f41118ecb369c6510f00bbc6d8bb4868c6297384da9bfbba93524bb0c9541bbf236e5d23ee726b2a40d4e822f6d9480210c0c1489d1618842627388ecd226329624ef7d466c33a018e75cc76b6c01a7adc63c431123881c16203ccb301b05651461dd33da26e3cee14e1bfa481d94b9475ff01e780b38074c2666cb75cce3a4b1900fe9ce35f99260fb22ceb8812c04bee9939e03c61d8f8c237608973d15c77997f9f870031dfa794965dc03e4c9b5dc3dd5588170ef3eeb859d0cc974c148c302612c5841e2c503222b08dd3aa1610ae68ca38700a23122ce74633805d9da811e66b1b3c41c0282ec899829f65c33204104f764dbbd16c23048da356890635826a3511b18ccc464c9418191ba4e137ecc268ed0671d291f81490ee5933f823be74b738839a5126641b4793272c82ac371301ccc4a7bb448f85e841a22b1830aed28e7653fb5e9461c32a7bb02484293721d73e180e89f510201f2e669c65ca13e02e533eeb908d82221f8939c68c65a05192d47b01fbc01819004dcdc4321fb0ddd7621540b13822254d07388e9ab9c992bd98a58cb5057a1338fc0daa410f7299524613722ebb6b4c4634033bc65b86e6081f66dd12df1130a09f9cd6a1b2cd599ad6a42902b6c5a34eb4325a79a963d52b7ca71dc2087f32c1fed4aee97b877adf2062c6334414b69192565c073c8c3fa2e796b24d30f7a529b309e00da78dab9842fcff47b4912fa88f08dd0d2553bc7903f87e29661e74285bb64cd0aa322819d97004d2104dbd614c8a9e017515dfeb165c9ba0f1d36e5521084e3b8d99b640f914c5ab7b8b2760c883e4cbc3301bc1fdd31cd4ce14e932d69bc34ac15086f18450dec073853347be6ede08cfbc4cb48372765510ee9374030f670e5864762b9a910d818b10c5d00048021096818c49f64c8285140d9a6fd3370436f91c5a3f1d2a0a380ce0a11f1d84114112e49d31d166130632418ac18803a6e89ca829c9308f31292f5c116d9f2862aa6ac831328f02631127078176555abe01a40c665d137f3399702d9a1ae19e8faa8b7fb18b90cce83bb69d84ee0e1760e11aecc843c426b89c634f4cb100d82640a761aa82a8c211cc3061084d6266c83c0bb522c5d8348b956a8ce04648abea65877f17715ada10c363018f32ce91688001c1185d1c7f6f87e2950e19916c3998c30c1052cdd2e830c18920220bba6cf10730a44941e03cb75abed837e3afa012da836db2c2eb28bee4aae7079e7d84f04b4537d898a530232d893d4450af60825ad81544fc85d7cdf261f03036ed843f2b639e3ca149291a738d3ce8b7d0ea15265c0245b8b19ce9051c83ce91893c62f8111830c75a221555c25c4114d387b331021ced07e22822ac450285123fb09b06c1785b94153a0097e5f52f5fe399079f70c536f80522960cb74e576a2ff36e63c813c21a7f88eb85b9b56859c66cf74c18a7b88720624b6ac601fa4a7122c0ac2d415bacca982587960507736e43cea702b9f2c6501f48e7af630e49231b3400a486e271de5cc7aca65a090cb990cc760111df1e4dbe7601b4a5e732e7138e4cd893404264eb1522cb7e6599b54c263345c176442569b598398498c19a764451dd2cc91801122078d0744239680923060e7345a1c64d202447c8100910751c310d90b6183a41619e0054c51d3f54c4ce8077463919a59696593ae20f726bf7ab95ca10d4662043233dba686fdd62cf2061a2edd1d29a19106709bd37c50f3469b885ca04e1b0f82af96e40282aa30f330ee549006808b95d3673b20d985263109ae14cc64eb65b88ce94605a5d87a0802d1c9588739ddf242143b4902f88c216171a3e4c2ee627139e593f741b2948426445fe35d7104451252949bf6f4b6294511db784c665120813e0cc63e36650a38c8efca39a67f2cf1693b2d54c48cc4803b80114511eb4f118289c436900bccc96c4a6603a9995a4812370113f09d90fd4d6d6b0c5ac7092ad5d31c1ad616f1316ecc65b11031dc05e345b4e67ce7a043d7ec1dd14beca6a1c811f8be0660815e5a4720e23eb99b23c8055fcf099f6aa50f6560106df06b6e6b12f87b34c74763cf1feac6d830d7754018d63b22fd5f0267629b030aa4dadc1058704f990e80b4af38c800f6d4fd9f38cc8e234d493c41935f3502bc42be660f7814b8d3f51997c73d6275c70b7dd39cd895e24df11e9de174fa6271c6a1508624f0175cd906021117945a46b0cd257dc8e395a05219908c783c420293a1e006e99a58610b2698331470035c621636d11c459a1c17fdae1617b650848b958d3c830771022d08e602a8895abbc7d8ab277343e2449b328bbce5884915537be5f13570011d701933cd1dc55413c696b3b811d7ebe77444263cc751e35c2181b84c52590e697601a93eb31413309ff63c5f3b171491f50392dca28e68714749a091f08e46a0261fd908d51366cf128d56fb269b2664781f310025862860655c0d3813d25933c4f99cd8d2ccb10e29ee01ee87f34ad8d40c93b2a0b7096b49b2fb17c0cd3d4224e38459e34ec6b29b32a40ed5b7ef24ecb1bc02dd2a25d4a9eb9713d8303b9c13fd7f94aa73f5b4fb12d982feacb1facbdee5803205592d1c8978c2133965146e4071ad2cfaefa9761707986582f3c049ee0324673122af8da680fe107c1fa4fd15c1052f021f62c6a927fc882e23f0a9c59c2ec2250b343bc8eb77656d8429c4b32cf9388d513625aebf197f8c03153389cc83b9e710d24c09276a570131cc32488ae78e5ea06ce4e30173881876b0a318020cf67414e249583cca12488b0b0aa26601c158da80739518472ef205fb463b0790e7e9e2e0964425246e1926617141289fdcb9cff22c7fe348a107b6073fa06e3ec3174fb3c37cd8eb8b3220ec517a50a565f284f1e37a6ae0114c08070227ee851ea3c77148e83cc4790e1c93cf1d06b587a1bc836a435340c85a21c0f82c10f99c9b025632310ada254c3be6390d6c2fea3cdafcccafe3de8733a8d8218b6628f4858eb2d04dbf0cda6294b189829be8b42df28c69c086c35871845fd25fd2cb992e50a3032946f0738653372140bce68d212f9717cc604e92915d8a9426077f21b949ad2abcc1c6aad252a50bf278eedde6a78a3e149446472920d09d53cd0eb2387888676c68036589d76c94b8329f61d67be491f0ae48a6b0883e2cd6a9f2aeeb0cd9f20eb4241f95f9a4e329df57631924252a490c68cef9729f1139b3cd23439915c7a06b2c4b6619020512b929c944429f3a0cfec6500b674de9ae9566621a11f95ce690976db119d6dd65072bba18c73293342270c642402702089fc6499371da2cc90ec77b16c43d51585126ba7d813cd724f19286ca7c73c4f2482a6e4734fa5c7f528595a26d200e812248834b08d4325cc3bece6c5843adea9ba1e479b331793c7acd80680bf2c748d06cb3ad62a6536b0c3cd91de3ac374019dad9edc07861f4baa3cce2c1135c900e2c264ca06dd2c246b2b68ce63dc61b99c82d77e837abba16a1c1c7518bdf5fa4f021732e88a247519f86fdce68ec7f619e2c5358353ff027d5a6b55bac8d0b14928b004b99a4c13802758227f4ea4b861a24de31ddb640e34387ecc36e1ba86d9219aa1801a992c73b748739f858f10651c144c9d3a09ba87881c3262cab8eb3434c8106dddc08404c23cd48e5ce2774777470a426d71336b9d5998e5166a13b18e3c75e9d82e3dfea53fc3b9dbcc72a7eccd9473f676b56872b856f6e0951e78b811ef51c8530ce671720e91cb5c800c49038b05917fe1b7880c067ce8a329a9aaf88de2675c76ce1655748e72c1dd28f250898d05e9da54a00004fae7cf679118cf505447324b1029cf10860331ddb34c4aa13cdca9e8177fcd88cb8e0e525c312a12a8fc76b33626b0b68cb197a8e2a5e1b60d852f41e875719a26c076d878b24369a6e057b2d18d28ca52220b30dd5aea1c4ab66ce866ea9b6bc76ac61229e4ba5b448265788b288d4e61ee1fe63cf007c16649f44a4ea72c3a4b60cd9261961428457a4c915bdad13e5f97b4e112cf8f40fbc9864563e21ff738d0c8256c23ebec0a749973b279b66cf034b46282c6a95c10a5721893e4b9077d493dd5173bd75abadce27507b1bb6c10a6016ff15cc8c413d6843c49dc67351ebb74db806a8ba08d98408ca26f1df28cf3e7418d9fafb8754f7b83addb23a44030a3bb49c6a96111b05320bc2b129c04963fb0f649f27541a72a4932c4e5a0e53b67e7ee21d1e11e0fc4dea63627bd90eedf2aad501f68ff7fd3ff0f081bf34d39cefa114cdab62b5b8ab886f0a3e6f8abc76e99978b100e800c92a71b8ccb1a66542dbdc886043485671e22e5897a44ebaeac22e604bf0add6e49fb0d4cf93ed43a648e40c6bac227b9d7508c2e4460b94df90618f69bb2fbead1b2dbfdc4434f740925a0cd396017b0a80b9a6cc356259e7d603f5e3a39059d32c37785fa458845abe1d8d0e60013221930cf16c470cb30dfd6750df665b8fb17cc3220418e9a56784184e0d3866e84920859d164545471c1af2111728b39244ca682f04794581a63e3340119b2c790678f65ae25f38f39928dfe5667e34bd905ca9870e456c6d84ba2750badcb1caf80b63bdd680e89363987dc005b04319b5dc684201471b19ba264a22480edd48d0374db115c1b23e419a764e8440e6198e47e90e71a220347aa15e784a166abc23222b27804b8c8c1379e2d16ae49d1aa361489e3446a19360142ada661264130dda670499538c77816519b9f0be21ed5ea0c9364684e75f57dac8d1e8439111d0b3f00305c6ecaf9db2df08c0e9c5997a8f987196610f18efaa6e4e03b09471cb7498392c08a8842bf64c435a09937ce03177ad9028917a63fa919cd9b6adf7886e4e62491b261e0a71314615a56a06d398b8b06542b652da304f899b2bb94a694b84c95c65fd51f59eb04c9b077c8e1c5ab79c04d16585766df8e1e722bde4fd3ae49c0c265b114d08148200fe08c1c8431f11213c55e736b6b3e82917ee3065e13b864d0be0d31bb7643fa316cacd9d55d523a030e90679387250bc25fc132019f761d641399f3feba68eb20e58e9b028ada773c03ebb5c03499e7d4f31e15da366fcb1dad1b87d46210bca3511963c9a1d43b1611493369840002efcf5e5f4440110ce2822bdb6b8bb935430ba938c9222ce2276184769ab8270bf05e1b035658ebfd3350d3e332d293544c22f0190e0a79f3ba5038e40207559fffd8ef22012c9a0b3486eb9a651246d37c010e094d8e24a60455b5c3745643600d2f4ed075af2996008a6795f319604c40b0b325eb00e6419562690c6c6fb047cf3d87bcf332724b4ac18f07ab15f72fe9e8a1ebb3678b20d6935cb8b358eee335db9385d6f323685fcc13e662ce3a359b29eb0250c08a48a72c6271ef0ce20109d2be51987851a8f5acc44e1a138458bd3b2b46d4116d7d2af55441bccc146ccdb25a9855efbd2549bfaa44be64eb7234d6269c5b269ba8af4ac005d87ced91b62aeb921a9d243d0e50c88c55fc37ec39fd5c2de220cf1c6935343f687f1e4fbc323f699aa714b6557f5f21da3cb1a8859e4be169e5b233c28dc8a2a913b9348266684ba201f22673e859eccaf8f33777fd29cf06d205492358c2cf94bb9b49accae0b10c5095c655da3d93b7830951bd86ccacb6fe2575166bb96b774bc186208a82eb799fa1b86348621d19d896bf537bc7a3a546c24d9d3806cfeea562034a9cc4484d8a8c79c532abb4b3204eec98f605640f3344325bb1a8427c5bf3789b0c4a4ebff1bd07d976c65f57c9d9924945f1e19b18ce5f586be55c8f3ad7e03e18963cc0b149913c42c933a33a31a71417c5f31ed5d468642066f6bb47f30540d25e38e2dc61913dd938693d198449b46536ae70338a2d8d6cefbc86ee2107ccf661980c67b389d415234a91e13ee58e1992ba75e8cdb62c73361de199c38b328a980bfa7a10d4182fe286372f1796990e7427d0d2110065c326795c69e01dcac5ba66f3852ff53611d126ef9771bdb73258677f9046cf90d7f3866a49f0e26c036c4c9886540398d30672eeb24988680586e67a2ad419321b2b1e0d5d1c486d2c6c1b678f43e99367b3b390a56326bbf2261e303295f0efa30707413e93903411a67a985b405d3454da8b5862c0332b52efe2662d7e3ec4056442a7763b153a10dfe7d968c44e6907212cf8e78a1b1519d7f4468000594749b059644d180d5b0a86112ff79c64629a296470f64aba6cfbb7d0c43ccb0239049645433d4ac9fd00d03acc3ab2351ae1be13654c704586601618f17f930623d77a66baa35a3aad50a7c6716dac5df2e5a27bd528f48462ebbae33986ee7548bd3f8a608b180ef9337e99661057a6126b47c98772589ffe0d21238cdd2cf17413f8dfe5da23e198310c2f1618f79ce5d4fac73ce0aedecdd0a0ddd4dec88f14faad18c2446bad5ce81d22cf13cc12edf49abb6ac14042d16c4f6076cb1a060b02ac328584cb1a54de94ce665011cc7479364eb888c9f40c69aa60c93e279ad18d00534de7042882aff98889dd2f79cfc18df9a376d10c0dc10e0908e3a14d3f4bf429484420fe43408384e2ef1b651ae504132e9a642922c7c0017283ec49c96a33da7050b34b68456a1e4d4ed19155d792c194b56c5b0f2f8d6666727e84c12d6e9856b0bbaefd6218f3a0faef4640cbb0685b692350803cdbe731e2730c33900f17f0980430e25313578bc30680f33c0139f44c12568b0954a04b341f8ab984964d9d1fc0b077f7d377374d8f25d2022312c9c2e15ab3252c8d479a18185adc4a8c1620390887360f2c52ad1126fc93200fc73947116c08b2f485f74e4a709dd2cdacee7e3b16677491b48b2f752ee28c2b0f88547ce2ec01c03c2c992eb7cd80ccf87565e12c444413249830cb2a0a02e02e18eef000602f800c86f03f58950c9838143713a491e09a0fa01506e8ce7b261a7ab012cf30951654fc27ce3995dcf6947c1a29f3c6ce02a3248a310b7af2091fc8035681fa9a91950f0424346c36c1c76742f2a18c41aa63c587b143051510b682b8e499a106b3b28dd32c28442a6cb4629c37c67892be40727f83205a84370f198ea4b78b03779ed88268e4108595048372741519c6c840c60976f453342950fd4cf8e4cfa246bb160987a6a8315aee19e4b839e5ac20ef1ca2168084c0636c4180110b9d27c0bec26c2b26f8360d415cd2cb4b57b2eaf952c7c06d0601ac71e3324bd0c1c28476c6a25c1a2318d50c69db6ce4e464a90be47f12ddd10604ce2e2079b10b9a63c93a91a1bff215e7ac718bf90316b88bf2db64e096723e59a6241347589e75848873e432527803d572800c136af807641c02c063d3ef196c4ac9b64dc35008de2ec90a21c50f4c009321b8ade26e837883be4982640300be8fd70dd3ea0869c418cd42711ca2161e845f53fd44856c030b4882146c978a09f06ecd18030b1a096ca643a7402f8c62ec03a3b6b19a042024a7ded9102776c25a80d00ee83a8119ee66d95697d70ceecce00a99b19dd4ce8fb75998826cc30bcf9e65c022b76f3b6d96238ed402884b5062397c157580af0a758a923ec2b49b0ea292de7a8c72013927ea32d7cbaa0cc4455d5ea111d2eae97e353c69ce8a8b474b8b0cefdd52e11730e8664c32809a91569dc6ce43a88652382a9bb18cd2c707e126598c46204840a08549cea034619000e0fbabcb300994ac26112502daa62aa35cbd8865c87882d551b9154d2a61b43db27d8d5f1b155cc4b6778130ddee807d70e338c01208b2bbc0dad2ca72e1bc01ef09c39eb12664d6a6bb50582582e66ffc87081f8e683621ca0a990761ce116e88a04e25dd1513464d297813f27082dc27a07cb6988acc01aa9bb636472131bf65c35c0f6c3a145c33551ccc30410c0df6b126e1c5209b236ca20245eee6b0115acbb675412dc473a06ef154db8d9828ae22b6b95f0da54702673a69c60037b4f8ac97a499590dbbd5917e0265be60f6669ab94cb99c21c9260eab86c14146714708cc074883313592575612f239bef856803478cf66fe122a2c3ab6291278500acc8116673261cd8ac9f87bbd49b9c4ceae6ee29663196ce996e498545053b261dd1e15c22c8e383acd366c033729b536a0312a5159e4364a72eed9a2ecd772c0ebd069c459c03053d4585b282635bb498a8774f2d2881206eb16729518c8260a625b4755d216327254258367801f6ff83d688d2509b3e6e84565558de7eca6985d0b42596ade247f0b139d64089fd013358cefcab961c8289ae8167cd01224588120dd322c411f48e183365a2b41be46428d50441dcd928be4010a24ffd0c49a27546af9cd80ec21431b32a401f406e0865aed69239edb745c2edf62a9f35a8372bb10011e873638a61d93057eb76deb0dcb8940f05a4c1d6edc349304382eccdaa7b860bdc3eb43f8bd1e554a284607879392e2186953d0e0183327bf225f819f5acb0409c09985da075402640075c0d9221d90201782298d28e88973b8d9a23828b7451e206bc907461ac5dc8da0465704cbc3d8272044593444d02f1261c788b17d4966d0612f27e53915982cdfcc7b16c5871b8e3b43fa99a8409be1c30b9c1e2b60426196d9dcf6e33cb5e498e6e87bc55bb34b74601a8b2aa0c82373ded188db1e831256ba0d5063624ba367e4aac5f89bd481440025a1b2ea64445652579e46962c22041fadd27620c3596424eae0b81014b113ecc678ebb68a67404280620cd83c96b39408cb435c24ebbe2c58cf237a1c3d0f20e7134308c16d869232a1a51c3408a76133c4d9c020b676dfd6c6585a24bf1ae0966d76118658438e43bf324ec627579009b8f8cc28a7231b2c58a7b52009314e06ec5dd48848aa4e832cf1d34d6138148c196cdc78639b3f622b0effc2a513cd57be87579b392d83e89ad11140c8f4f2bd2a8bb854cf525e959a5cc8a0a95daac4de627007b43cf27c163e4920ac34e292b101959c9283add0adecaa4eda311a39c0ce07e08e2d8a4964d5b8930c9a3e08b52c01b521e426603f29cf80d34c098c0f923c5b5421cfbc47cfeac2bc294e0ad649b1d25bcb233f0d759982e69489ac4d9c6f9338e895d481e6c00ddc6f7d5dd875301975b4ef0f39b72cb40e958b1de3ca050a54e91e78b32f7a306b991fc418e701838ddb643739156ae0ae4c1ff079caffec91245909b58c8042e7914f0025f4798374190ec507a4d112036f16270f694e85188c290ac9cd5ed5deb92ccc8900305638d686f2ae50b11a4b6f642238a0c821667fa1e8a02b4cabb1d19500be214f343640491501493e1d897dab023783bc61cdfba2497c8a1afc7e1b1e71680258b296c050447e833671384da37d21d2c13b5e05c8fd0c7d27826997bec74dda4767502745d8f44e8a2718086c19c32673de8de378b0931b4afd61cc1a1698d8fce43fa99101e8a610f49882c04764592821a4bcea9e3f2d9a5bce32934cfb4c58d2ac75b8b98bb5a63719fd89720fe2c691b7354eb6bfe7401758577c55aba58cc63da37c199cc215122319321e0060926074a3fd12f5d33203b86208c1261f2e8ec0706f86b6e91778460d2ee8884dd3314e2f056079046c9c94c307c2bf530318a064814425250f950f348001ed84f3335aa2c812bb505614021900773304b110a02c27148cb152d302bd46665c28c26c268f9052757c1a75eb81f097e9ebb9364e596e51011107c3fae3ed23c619d6b91d8d0aca10efdd3380105106ac1aa4099d4d408a6f1b361628ae18833aa82d210809abf498a45d210441a414db9be80417c08410afa93589f076f0f5c8b91024192e58ab76c18923af116c89864812f1cd4a92cb9eae0997489eb424e59a881e1e83b09f90880653ba4bd2169c41a6d03c7bec863687b1033ab2c989af59e34ee22334220121f12ca5b494801d545c0a6c46973c4caf66cdbc94cc26e743ac04d5de2410e30acf407e81e90d05c68ce337038446d63425785c09964705bb49230d0443b348ac4209c7198737d494964a21513dc59c4cc8387b9832c0a8654b0c42889187fb61bf939e6113248af069269db7597e0456e905e5a502a85d8472aca06d2ce08b28498a6107b160cf63a4f324d8119608a006caa421c9ade09e60c61a01c42c4c5861b03b0cbb363ab950d85ff046df38c60fe0126099c1d500c1b1e6939bc4adb0499856e4e3b633156a93905a4b32b304d71e51b317b204e4f504219d10c4bd659a97ad59c3ac2300ff7a44719174cab5f994373219162c5b2fd8010d7cfb2480b0a44c30078096ccdb8ae8c52c3aa33609c025c9368d0edb9ac23200a236730660d71a671f32fea5842e64e39f0508c4e04201b8cd49a2cd23d60c49aa888882038e2c8f61c053eabf4996fedb55331930eb1474d390591a4e80d47355391b9103d242bb40d13a431679ee9dd348ea7c72802aa1d95d9316a5845c6308430225f7e244ed4db8430f14e061738e9ed24621fb4dc29052da4bd6adc738232512875cce2d6f9b18c3aad4d1f1641863660096305886dcea27ea9330f02b8bdc9472df830e5a4215919ce9457829622000003071a2ad9b2f71633c866a4120b165be0a0000b7121386ce99360b9e30ce1c2c7c38cba3e01828fe8991ac0dc04a4193fda9644611390805da3f450d1c304cc01226e4d92d902e83164f30ccb49a5b229d12c4e023c801a15821664a0b506d9b2b4d10038d7acb6047a4ba0cddfb1c7339acd9d2788b35c257a32a5329f9944d10c136e35e43f8079538b18c1ae1288937a07c29f610778c560f1f62c6032a18c36e139dc141686fbc371a98e0d9f794a40ba6f8c4704f69568cde222c16795682c846b1c9d3bd1e8fa2b893c01b8a7c5b26e336e142d86659040086834442124c581e52b19ba4a5754712e81a39549e6330d9851d86d43930b062806edd5975c90f2c89b229e9b4cdae819c320f9fa7c540d9dfa81f448a9a61c867c69e21c1b32dc02b8230426fcbe0233ee9b33ced5656ad18a9cf869ea2ef376dba30c83c090c5a443c17c1990fd41f9071fa01c929645ba9c52ca748cd8f99e053685a6dcb9162794a7799eb2a5b026ca612b88f8c5029c62fe1c7b852194b223cf9165f9303e0918b44626c5df5e40aec4cabbe252350291ce90c3006d316486106607a8953869180e3c0968d1389a22c03440dbb2177893617984815721b1b441a804640670430cd226d34211931246ef104830cccb92809045ba4ff27183669b923c76b4224d1b64e8f056015c74d00e102266929d7688018e0041c6c67af65ba4aac851c6d5ea01d6f7652108511b50f547e2800ccdbdccac69002ffe6ceb4e19538d43813fd4e40bfd391e13931d82c702b3b4691a02c3a5efdd87c09a0a2439b8a8874a19a8d3cab2d5dc1449117f1db37333cb078caf65d629313c2ae928b6a81d8e96f73413186bc16f63f1f1d8f9a32c193e33f30e48b2e787cc54cb567481e2d5e1f4674b5a0c8e99cb156373d9e6cf3b506abbf05e71bf12909ea547557b0ba9c2cf63166838c487ea7b05630444f67ef1fe3e81692cd743d98bb00c0733cb76c483eece6142317730c79551fe98cdce90f8ba85976c164d943c9d9ca2eb1a2580aa4702761d81a654e1164aa066d807d64888af4d6cc8434079820d5001301d58c8ec4b3c139128d3307c596962ce0de832f4cf25ede8d1fd1970496a2827b3242670c6076f0bc50f04a097610db4884e637f322709324369894cf382ca411e567704909602d9908ab127180126b887aeeb16349ca9c0112370a184ce41046be11aec9a648d23258c2b064aa56dc284360be061bb242c4a6c174113124734a2361452cc2e846269d1aca343403a03008e427dd3322daf40ae802958ec6fc85619e37f799b21cb3e193cd0e0ec63649bd55042621db2d1e58d0c67148f04d94c105218c3afe1e9a1401f699d23c2da29c88cc73c15a23b4e493d92669199f280b6429a631ec512493554e8d0c4d0076c5be18ce8c3e7bab86dd32e0825831c094fd7ad4308c5a0f38824939d18ac75a31db1ea34c091744deacee0fb2801f47cc824260dd66dca43e322e7051a625d85d48177002e515788e04fd3472c8d90549f7469fb2d03918ebb572dfa07aaef30c5560cd532f09e3f3f5eb79edb3408637dab2027f13149eeff2681c1094dde6fc7fcc0e4532abc2521379ad4632531b74aec563e9c248c5ca4d071007d07f86ac47a1400e5c822c7cbc998745a2856e51d969f4f5f0304bcee0f4710150c1df2355b981907d42f8158af546caed176f8684dd2666152b4b0d95ee8b571980dd27bf33a01e288ca4c71911344bd60c83780188f50750f20938c090c127110d8bd0ec03d819283fc86c2702ec264a8bbf0797b401027b134c7384107e203231738830c772e8970c8678270e11c49c62dec5d1f69b4404b034802c43c92a4a6ed2a8b50e613f02dca51c69c7e5d232ce1783aa1b884d8572c14c58d19dee4cb843bbd6f4108047134cc1b0d74293240d1e7a910886f86c2dc160acdc92a17ca8cc23c051c240f382a0df6f792ae3ac58c8be1b6e7f42ffd0f51ef384859066c332061817b4ec6445f51dd8cf03249a0cd5a36b0b921ec3b5524b667e31c0c764a2703ea999220150918c6914241318290e64c51122e0abeaf1e71669b149964e6b511b4296cefe2f2c2bb589ef9e6819ccb0244d6c32308d8ae04a011995df3977ae65958d516c575cb1aacdac04074fac54bc6a772e8b39e3567ec20286ccd8c484f3390f5c42ce2b7799b1eed82426d1b28826669fa5b2a494664ff70580fc8ce876b2cb3d986a626739b5549c6672834e4bc52641ae310810c1ab22481b2ed8b3c88938ba8186286a6ad11c24cc854b1a8304134d41a2365d8141d3904d80d56abf16945d65ecea6eb18870ef186198791aa90a34b1921be3fb42d2bae9334b8df5c7710356a5c3c9812925dee95162224232b711a8f853e355c3244a1a08fa353cd0134b848aba49947c4a18658f5b8c3b788853ce602659988e4be736842844c68362f9a334df812cbbc102b5bc0782688f208e5ece4b1247cd31a4011638a8b916cf7c693049ba04f2566a4960fe3c57f45eccb64b40b15d2a218472673db69e7d2a90c03eea580e84abb6aa938155b20f090ad4ef666a61b14cd9a7c1290721c6074001a28b9ee05e296b73212541ca4436b90bc2324a60248c80100496e92080f1833627a3700d89cbe9224b5198246326889a2d476de1d2b6edf801b6f25aa59d99fd500133045cc897130f51d481604c309b18e1b4c85921c25ab23c30cea5e8b4913224318618c2e7696c5218860f8bf009d3e271eb9ec5b9248a275a4908dc5d06ec8771bc488440d62445326445d1877c1310850261b9222c0d11ce97244e02658e8605999a8cd02cc3912fea887ade6b843115a211a601abb25012705b9c94aca54a1e32894946fc803c0cba568b13061f3305c8e7cbfa9474593b9845aa91dda71e985653609e418824f311f2b109c0637585d1cafe832432f0fb260965cd202d502576733621d2ecefd6d8f02f708b00f83b2587a2461c32ce41cce8ce19352cbaca1f64893826c1f01fc9d668e98d6c7b608181530e11cda4668e516661b1b8c5b44a0d5fe293874589261118dec1f5c56a8766d9c47f769b688da75cf05f0bcb360e487a4b14419da5df881a3d013fd74361708ba0d804ef0d8c841e4a9883891608aa52930ac295e799b3edfccc0c65526db381ee8e0dad11ae0c0b7a33fc0d42f549e774298d5db7a0d6a93219ada259821531d2827a7ab01b39c23aa4539a26af924668f10dc0de0e9921435160420364bef3c54cca270420f45057fb95549a88a42c44b712658ca1f137812225c466005e47bd6b62e0aa30d788568fd46d48b27c288302415ec14794cd2729c7d8b24a12c1d285ecb122d453a0de92e48d0c67964e8c04699961deeec1fcb17a74d11a06debb0c1d27565bd448c405699170791de6817caa8bfc04ed26c85619b69124ce016189789eb7421671645cc0a7a78024e8d4b518d1842864d520731b97a080ed79460da58c45670c871a29de243374575758c43990ecb28159567073c7286186c590d5e7ccdad62a60aa3d0f9baa40b0441ada2ecb35a7d00046155b0933ac0827344d1068549f62cd342384e264992a350874e1c527f999809ab666c4fd223992749610f9fc660d937619616c9ad20761924e533702b029123810ce27890f6310ce29e1a53559046ed55e68bf834c0666a0e36ec1e683551f0c2bb5c200be8898618ba31cbecefc1dd636eb98f5c1f4c3282f947c766757261a1ce4c63a019ea98480a32c1ca409020631a29beaff6fee22cabcd546d3b6e3934ce3a6977dc2f04f71475cf9b835946feb3d6e9949e43e812ebd4398c76e23026cbf86b367bac58db00d06160b6bbc011c23ea9fc7802360f2535c652c1256e5b97cde6bae6583920aec6590f2620c6accc9217d4957d1f3b7899168fd3d83d783242a6cca7891acc46b5f307658a01f59e7284ffc79e02aa4ba8698fd21dbf34772019da7ec6847d4fda6b2af1ac619fa46b866f511ce1cc24e3c9340f726751f87741db20e26c51f8bb4ce9a7b40b76d607696091369d20e17f91004da6bc61341a2284a76062c718440c17c4fb3b482f043d9b51e9dcd0ccc133d9920c9150d27bb6e1ca7ca93f8ee48a332d2f15bbc201b204389e3c45a64a076814c45a0e5082584a75244c2ee094790df0209b2a2c18639e339e9923426312fc90f41a8b6791507b2fd8f7b4de26d44509749928ddebf068a7050af82882d26492b3da280ce2151238e15cd387ac9f1ae903eb938f705892cf41f23f77927ce3369328bdc79232c511cc8dd76c1e84bd9d006c030c4c5f62ed834a110255c19f29102a2ac81a4212ad8c9c42c96bca1684da07362f8a880d2470be4138529a5fd9b71b42fdaa2c72221f76692d4310348cdd1f8d1320ba49628233534d3ecc526685f54295c16f4d630ac9b020c4072528910462221019580ae58ce6d72a0cbaff986583fbaa53cfbee01a0ac01c275501c1888adc74673bd394466b5ccd5c83a2ebd4133c0ddaa66680220c87ce4695e5853d52a9be6279dc1d0338ced6a28bbaa89472da70098e2e1961bd0cf09860071a150e108531f3cfa46d21c3a6cfb24b850bb5298925fcdb0573ab28fb526a88f555d08e68e16859b2cc8d975ab10e099052685a913a09e4ba037041bf2ae214345b39e12c4c21c1eaa9ea0f900619d828472e65a07feeaee74e1597fc60146cdf2073cfc80cd964a990d1857e91b110cdd565533717a25ccd89310b39e645ae82209e20df867cd7b0219fc30e978209daaeb1c49371b307ce3fd108bf36cb412e266b0d80b476d772436356c8718e319270f7596f821cf0ef60a4336588a9db49b36fb19e4a3da413d918c81b44d97d095ede54af56659c5ae00d665a4dd89197a983ce2e65b163d322ef9075ef0061dcfdc67c5e8d719215d500f41f3d2a1809294ee115da5cd146dc6d3ac58e6dadb282bf5146cb9eecd1252afa15c3996c690cce78c02f11ce075b1ac9db8fd76c1650102d550f2b4ca380496c308161730cb1eeb6690a70e602422f5aa2dad92d9b9bc89f1d606c02e8b953adaf835dd91220b06049d11a5d916ca3b4807ec64da032e01311e9647f01106de7e7dc571434d7b473c46dd910878965165ab00c6d0ff8072294a4a5bfbd7aca804e42b42f13bef9e2481c4ef2a5da7c093b3120e306b21fe199dd88fd2362796e252c651e155aac51085f6e4abae88abe26447828d8e6f5d58534d11e8052603d6fe8b8d279158815ac7f397e07489d06c71ed1c23bb621912c1120da40267087318f12eb0ff6864df61e007617157c5e5e31202a806f23c41e3100c0864c9f154014148e4105915d0730e216e8560da3b5e41a08b639c5e413469a0c88eb8032cfca29bffd0f8cbf3860729b275bb30c02f3a07412c3da7af2c259d4c89c5d8f751d2989a4a61011bcc3942bc0dae77f570c19c717b555a2e6b2f5baee5ca5b975c91e3dc73963caf14518457972bb7849b66203649f0cc5f212ed03f0450e760e8978c12124c610e7447c52c887a119cd9445e0d19b380ca9cd1a2b8d21cb9c6137d9f408823ea31f3d85c8406cb78be8cf26ed363afb147860922d19f048036a3230b395cf8ffb4419e48e644214a8bd85cc407a232146f18650ae0c4ba99a980867133a0f7ba64fdbbad8ea26d28172dd50c519d13e10b4dc03428806a20ce69c44ad309daa4fc57b5db03f00772319ba2bb70027960b3fbbaf17962848f54c5b01484d31dc5a302e91964ce22e31473de59fda881fc0d1b1c6220f3635b34c415ae3cb7ceb89c6c430c592055ce90e40ddadeb6c1d4312f6993b7e10a5acf5ce28c93a097e0fce3a6d0f2c29e97f045705a0c89567b27afb246d17986419dbb84fdf3899d545c3cdc164729c97821c7318eb877b06b48d59206a85c4b71d5a04ba246376617051bc0e38fa76c2c62e1b50f1285d80193d140951dd2f58d20d02c701d8897997888a64601a94451c7a8cb016dfc4a6aec724452c0f046b24107760314e48b24fdb0d1109b7e4fb2442ba61b099ec48c391371037c348e6f9608e94f08dfdea09b4d5a16e907b1311842e4287776b06c288f30e3312e944b8ae97bcc1a0c559728b98d3ad8c4379b996c000e655b9079b20881301980cdea4a3b4a18e90f53f75430be9dc658b21a8f09b4663ae609528e8c7f52a889f007b2691d19a07fe26cab48615642400662581b45f1fb025482a88388814e1c21c82417243929228c0bf33c31ac88c2afa717eb88782d92679f985174e366215f0ea5162a4119e148c64ea6100d28c42d9320019866e63522b829d7bc75a11c0b4ad7a350076f0029d6bc6889b925b945e27d39504d9aa0e03f47c84b0eb5151cf91c62c260621530d4126c0d9ca6f05b8b403600e14460e90cf6b9004b4e69b89208f106c436802a08dc3f98cb13111639b205cfb679d732f30f08c64c66c6b325bba5eef1b86d8fd8ee4a75a31c3a8cda2c333a99002e54c18161bb5cf56e19d44ab499872a32e06ec3b1b7cb794db6c5e7d1c3bd520df83d4437ab247852c3b27499f1967632e9af7868e604150330c7185ed3111bdb76a5449219a948fa5aa12050c4ef52a9023274c0c230e7509ba025cb580e293d04f877a55bb128d5a2f0b602eb9c452c909b89340cf2d222a532758a28491cf2bc99c67c07107f2b08e3a5310e1dd9a141f7313c14900e0275898147e18c52823965b06effb23b8e0945e8bf0613095041926518f05e63003de0163d9162a5b741c41294ab35661d17857dc205cb10648679de2b608eb904c3f659abee356d16e187194504c862d9919e034d513490171eb0d25a5d10ccac000d010718d08745230933172bce302b07e5bcc4422c5fc449c22427c873a8858100a64f18055d40e17ca7bdaefef29929e50f07e418a18a0dd0245e7cd1807cc4e6c11919247067dd38238c8f2b9c37e16d108455b7dc096a05228130709580b4e6e1b77961180c5d88a13bc2d00ef10d98b04d806483a80a2fb22687b613e41c862d2140220c62a3979c010cf58c467b2b1bd9688d5e2f4f2203fee07a07350ecf46d1b30b1521260831673310bc20786883f2620b6b0cb047cc22669a121897ae70ce324b9e1dc06ed29e21088cc7f4a6220488bcccd71251b83b04b28600f44c90e3ebb29b808d85183b0298bb383b0ab20bbe04b26faf79a194b26fc5671f7dc58a1b57600391ccdf795e93625838e75b66a26b845ea2be99c2fa037d4458148d91224ff413ec5fac21322803e8dc28e04d18229a4af91e0bbb83ce64e765e90101be2832e0288074279f6c1e414b32ed916303d882ac672f78a5b507fb3048ba2388410a43369341bee893303b8e5a07e0630b70847ddb3453d1619002231c39d1cba6ef1ee41ad6d04ebb7a0d4dc6d2eca130034836d4a03118fb8fe9ff316d5629684e46a8192b08af5d934f6a49c4441ab61372ddcc9b627da327d13f2eb1aab89ca84d12704fc0de80d5720094f8c764e93d2a4bc416d13c00d56594949e38a405c14e72460aa28b7d25b04a5c29283307241800e4cc7467a88344efc388b10129858479db2b09b80086af6e39a33cd5a80b40303189d1c039cb00b589c51520d217444ad42e1930fc3fcf00202bdde146832f3f9a0c630c32e3e9119502e63ad2078ce0641380a9de631b724659d90cd0628739ba184baec1624964fe648c97a8be8d98f09546f310ced7740381b64c8c4331334cf1866c76a644b7e290d7491e006e1100e4209ad9852c4ad82a3c93669a8727549bac612f02fa9c288913501e2fd461e88ca764395cab847e67200d84b964f751e49ed8ad731888930c130a4a1791e08bd2e239e73ca4c2f4e40cf2b0b8ee05891cb24e583657d49f0c578eeda305491e3023113e003ae716e6d7c1af4565146b716bc487b4592639139ae4cef5e21c50df5c6cb3619659bdc43c1e604b14682e24cd1842d823c871e2464c166d81b0420fd26fb17aa51cac805000f83e70e33a6bba00c009a0de744818942e60843da7c9ee9c810055b88193e5223697d54748e50b619f904d9c43ff17565a825c036a2882b051897741d248ccfb9770b2dcdbe7c0e7b9dcdc405244719c33e2f54216b8857440645296794813ec88755a9013d5262319dbc5cd32254e2240a8b31685f49969f065db7c61bb44a669660a3d4418d4b4f00718ed80e0471c9f085a4287e518e353d3c9200d2d950a72c03609aad79c89409fe34caecf2166b7f416892c27302745a367e7c608cb10c99a2775594ee83ec29d47016b0ec6e9b98880307898219880493bec92a8904ce1a4413a6e918546c4b4491ce46467c07c8314bb08267c30f1bcf0a630231948fcb0631ad1b5ccaf3f7cdabc9b8e850c1b960820d4ef8970f3c3ca84e2d1abe7895924c1f000d1796119127f99599458b75c1b0e48af60d1040da6b0e6deb25e10d55cc906958188a62eb65619641ca24d1d6667088728336819a0bd808129073101982603d1946adaac43d11b81026026e26400b6dcd7e0548138b89ab1ddb8a3419af62b0b8743298e4c887599b7a722c41810cbb46ae99900689bcd4004326018a79e224a3a7b4d07228402163198287330651bb9ea00652d4931e9b0cc335a21e2ffd7b2398f58b83d23a23519a6d9843815040594ebef887608f9526354da411684dc7bc7159184f7025a732c28719265063ba9fa0226625e33032ed9a401a6136b9172ce38e2ad93904c98077322685efc3f581858bb2bb163572ce55bf12f18d7acff056fae21f3d8574f15f398e3141fd379838ec58416205b92ea906305e30135560059322d9e359e86b2cd09b64e2342f3235ec49c3cd6033482532c0ec710c186544f8daf98708f882592618475412dc607bb800515517c049860c87e79c6630c88865c8719a50b3c48ce6d3bb06d986b6cdb14c87196029a24e90924b531f018a6585870d40d354e148513b8544c6a5c87f209e80d2d6e2e60ab0dcd149bde6306581458e3e59f8ea042e87c1b2009cad3a7a1f625c2fa38860ec00519f22f71b2b92c75f3600132ffa06c6755cac0c365c7bbcb74802e1b073fad804a0e7e18587cce750c32f01455be448bbc32d49657512481a3ad361262570b99a6b63b472f012894dfb1f24484c9b22b01a90e20fd2252c44f434f2e89efded3d01ee3bb039f385fe4528b1131d594acdf164d6330ed6e33ce1983ec46c7ba51aadf25e7032e290ac047b37899fa8d87dd0e73ed2db06f613a3ef194a741186b12c5a8f9bdbe5318c060320b98cf587b45096318b5d713c47351df25e80d639dd9c257705c7327b989bcbd825529cc54a96cc3759e90d09b7057d8a89c52a694209919ececf81f082608ae3e1aeb35055163ca5394002bdcf2b748ef1cc39a714cb72281b28c92854f1b60a473169938ad4e3cd484bb00f0c660591b30fec45f997b1914c42e513299214d4c37a340a46c8f4ac64bcf8d85c551e30b19f48982c5fb129a4c984dce92763c4206e0120b8c0c4bea97433a0bfc36e675e313e1cf438b0bd3d5f84f0126cefd8809e6e3c2069c4fc00b921abd1f88fc13288a56d80f07d5dbe0cdac6661e92579610b3a7649794f3b6ea1a11a5549086218230a1126ec742e3827bc02c45d4fbcfdc0e7040a38bcd3a7055943b3ce00e856e295b1f018c224d194184d4ad33375259d421e710e988584c103678f068a86d287516cc51487f8673ef4b228b3756b1dfda5442448b82cd2a6dffd6b5aeb0e3c5d60b50c67af917ea986c58ac63dc352e4a865cfbd16b11dde4eb31173a53262ce2d4b64948f492bb07f41bfb1e3174b9984f35028f83a64c86c0b7fa25cf8d6613658e3aa086e1a74029b24b8f3478dc3648abc4272a139b992e441cd18a64902e76a43a08992316030c88caef5493584ba56c319b380cf64e83e415abd45fab66c319ab8060867169a4e80e8fc52a5c0f7ac577608bb190fd41af69e31fd802883f88c9304d980f8a0cefbe87c62839bc5e0460e6a94f09c31dda364a61be47cd2ec38728e9de48ac89cadb723550bf40061c40a0cd2d358c8a582f712e2b00cb03c2ff6b1fe586c020555b42581a6c1ab53dc7edefda10d5b8768b1a0f0ccb04589235c70222d180cf3a445133ccecb9fe333e5c0a7b011808a5d24ecbf70179c958ff13414384c3862f8e19c0aa50639f14ad72486cc252a04707c1d4e2b1bb44c13ccb7121308585cc5e55a0543846001c18d795f94d72923ef79514ef17c19c386aea52dd92c7590d8c7283f70f3e4d14f95f11cfed137050744d22b867025ba898664e96e6650fb78cc252caf4ca4a22a084945c30e49c4ec5688214c85730b418028b19ef9bf0c473c4745112ac9674f33fad84b74438b3f092c928ed947cfa41ff94e3a897ec396544cb1129daf24ecd1a411d537a111343aaeb632e75e17fc50a2b2c12f54bb64325291651e68c73f00b90305c300f3c2302920f44c7927083a0c9063a2909348d31021b835c25b8f0f230c3da0360a727a899c38c0e62379809eba6288730f795f55ce12e19948e83ce0c81ea819f47852aa81a7140a5a329dbdfd9bd13e10137cd9067073fbaccd5efd124b1843a42c5a3443c015c6f231859d098037f2039a5c7c32cb362993984b2c38f2a9a27e30be42aa2b09d4c0a37767067b5111c68a31a4c32645710059850ce102561b2c58bdb3c611b78a907c0193386a8b84c7bf0090f0cd1cdb62930c76bd14a76a524b30b5107ea28dd9269006319074435582ae79e49db89b93830e1b7204710e2b0976e29c5258904fd8b211539278a08bf0de81e41e602495217d03e43f2a3ff9a0e99bf74375659d2265fbb292d28ee3067329df98bd04c533a1bb0c6a5eb7a83769a40bb90083347ada513ed0b04ad806d3cf37e44364d9b66a5910425d6748036d557517eec5b30da8e7251f8619602e2a86781b7e6fef44d39f320d12d82a945f458e2562e4988c6982ce25253bf5ad93c07988840780c21273dc3512d4d3061daec5e0b60ce078218867c8568e9f1b3421775fb392e8135647ad74ac9af4573383aafe3d2946b1793cc68171b5bcdf9854e77363b85d8425e368d50b680dd3f49430658c5fb591838cd01f281769c8dd4440c356a19a994716189f4877afeb2e1024aeda755122dd69070b461c309b244c6cd76213c2d337563b6631ac1e4c45500d18130ddb465fa7afaabf321900fecd06c618479703f491f26de19a6ccb7d973d91270d4bc8f95c78e845f73eeca3507697737eb9abce1d6e50335ad3f1659a229a9d7c430c0618d78f9ccd743f1a24e836fb1ae5f028f006226512d35485b4f1d13f458a688d7a64ce684e9a3a5bb11f80ecb9ff2a32ccb07082ee67499436f10499d11eed0677f1a199de6ef5933b58f9855e19806a8f9c4e31af9f3d838628f35936cd9c3e89a43cb09b86db38e4f951c26a6f64f9bc9eee444d15b496d746557709918a8bb23b3d1803d367d937197540e25a6b5c091ddbe6e07c91300e9e7da7089188c98f17b106178ec6c381762f00cf18a620bc6b1fe946411bbfb0802640c0f9f9425463e2718b24d18c3cae12fa8c14c63fcc081106809b1ccbc8358aa926c818c1d06b6d26b9df6fd42214559cf9ba0f5b0d91345eaca350f0b850bb37c55220a8aef39e77203b04cd721635c351cb9459a674e5a8a2b95933495b49a35a32c01084082067af05ec811fc9119acec45e4eeaf1dff8ce01ab54929644faca63b782ebd9769c136c9829bc489e6811386caf298195632d10ca9c6e81b3447dcc1a613e0dd1b0f0abaf5c25e60c173c00d2947312770bbbf30e721b73971cc7577cf80d108b32e5b3e914fb8548f87e0182fa615df0191a6dbe6dcb277b1467208664001988d9ae7016fb7cb943b203680edb0721e50535fc32c4d834a999a8b6452efbfd14e394f998e4b9486bb2a8fe938e8533c20bc730c45fa562fbae9dda4e1c6e366212cdc6ce4c91fe3ea77fdc288556c2cc5d66219f868ce2b849bd697020f0797b7caf2e223f950d6cc9821d561130a422c105a11d6df96e1289efcd1d0f6a8bcc13648df3e6af13e050826117a2888e2e4f76f9a1d2032cd4945d5da8fc3d2b069fd22e32f6833759cbc44a63740fb50d8a2875499264cae739f4871a9a77c756609c284c4cec562385595666655926c1fc44e152195a3a06929254ba14b7c6461750575dbc5f90b12b21cc185e3e774184ea284f5adbcf88e66a774940d72c734349f70da21ea1250939fb8a2c24f9d852da73217af9cd8c0e653740e93f84c4a04c42a355922059514407d02e8176253674e14612f22f15fd73a0e607baf2924186ab175de00fc5678b998ee1a4067a03187fa4c3a3cbd49c6e5c6220b0c24aeb272c197ac455603590ab88230d553c03080334ca12a9a124e0eee68544349bd3d7b3630d09322291363b24d79cb61ec191c4d7ec997d3dd432147935809eb484807213798458d233e781380e93450ebf2a9da0f65db7715d04c84dc37f06aaffa0600af818854fa40382899cc6942807e9a106dd47006419bc9b84f213529809bc7c32e45df81d617e28393acdc124c735217e5946736f34bf06cc43ff6799389f467b2522607a914e06d8bdc52f0d04074e5c4449a9c22f731dcdd668732bed2d682f80f9c83cc8847a007106b5b564865e24d49447a9bb0fb8c4fc3ed827e51c8f1e24e383468aa265106f0c9197850b61418355cea14666832abca23465f63182d3104b54c37af59c7f6318a20095ece378123193577eb5169db6c883174e9a9f5da326839720c9b0260ea959bbef8651062c9725f527f9670181dc70e4f581bcffb4456fe95984afcc7ccf101089c4165e7905306f382c13704ba61718f2242dee4cf460a85b9810980e5936a3864dd409aa0978a40b87044b5b7045807492a318acd30f932243ac5062d73cd438c68063c85d38ce5592c40730bc1634e6706caa33878a6fa961686cce8ee3126a97b01641b32c9b63c8e208718358e3a4324501f8c812a22980d9d112564028151b54adf4e23e83049cc2e6d20c3b69fcae83cd68d84e8e300e327386594751e43201137ce21c74949de6134f26a94ec987cf677228e5993c8bb85a505afcef476b884de904205a1862990b2cd4e62c8195958336db98629ab083d0360618828062ae588ba2751bfdae797545b20ee1a55039ec2e2b9b00d06a5333259d3d4c6ea2e1b08c84143869f482d5e46e91b14dcff69cf577093e1df06e0f65bfc71a46d25d1097550677ee3008a78b4601f2993ed7c0b069931758ca0a442e2bc81603d831615124c493a622238c33e8358e934ba1cd6f36764b136dc379b3891672ce2a603213b30cd7448d05398b674ffc7209940f00d66d53038b106e633f30e98a942fb3330cc195c4ab34dbebca26e8217c7653de8cc81783bbaadc7b56b8d995388ce8eff109d9c1d97be2fdc5ce50e36fed9048449407dfbbec9ff7d49b2fa5ded8e9d2161b9b6b0497f551a7bcb2dd756cb401ff38eb3883db15c74caeefc309e8ccd4a85ab9ddbd6e4a367929a85e49cf619c4d46e23a7319270c13441e01c30ae62a1745335e7dcdec7d086b579eeb34718f31fbbd90af10a1761eaac6d6791e1f719649c938d4b3a46ff69e019dcb75b28e918654ae3c619a38e60ee59abb5d6f899e50c7bb3194f5e237cf9784cc1c08d1d3ec898601f3be709862d822645b07bf3aa3bd9110bbca7873297b2a7f284d110289dbde62ab3091dcbd87ae17d52088a1181ba704d13daba124d159c725ef50c8556041866b9ebe64d33c604af3ed11c03e4e781bea11c51800cb8480c661c82fd988f704bca346fbe60b8cae60ca7badd7e94e41ec9c910bc3b79a949c841d14efbac788c2e21124b4219964c4005be454cefef3191b9434fcaa712209af2963798dfc8ac0f1356f9af084b7bca210804de27f777336b972649973ef8ffc2aa22bb1900076346246b396bf54f43a1508c343c5be46a19b165c3a2801841cdd8602f497f85af4c65e640bb55659a32e0b90cf867e23da266293d12b736a9a81cd0356459340e53240b859105f205d9c288deb8849576dc1722406cce7012bcaf43ecbd18f6496f87dc420da7f6c45d27108601edb8e139bd575c27c6bbe66d15d0cdc062a3b90d0ab23e59fd33680eaeb78ff9ec8e6017280fdab2e2b07d15b6068268f3b0608f9c641f632a4e6886fb2efdbd1cd20b60ee9906cc066c3a33cb41cc7d8331a10a45c48c71deb80acd6fbd2534e6ffbc689301d4649f4f87c250524f6faf5548bbd5ba66c61ad32872c71c29d90b9fe93390e0d774dd07fd8e307ead4cc3cb15899397b2ae3341b2e6de0f2d19e3027e5bc1af70e48e971796e13c12ecb858b4833b6497fec135efe0286019136c19b6893b9527a7f6ac86d007b6dbd3dace24b607764c6ac324fbab0cc4a6459403889c867473ac5843f405fa7149dcef20e9b651f1dcfa3714c6a02c0b22ec6a31800b0456a217ab230ce32dc3c62dcd6e24daf4d9103538980bec3584a0974157f0d89f5142fb619c60da6cc12463bcde4b70a53cfa8f01ac04230832e58fc1cd78a099d09eb7665d100be58281c4f1a1da26783ec1bd50e479374c3b00dc5416d23a130a13c82c261d8df2257b0609b8de4a839271b9ecd6646fd91c864b6675d305358d5c4af03469724a04a60c370f4bcedccb106fe39ae66eb06518635c6462ec0be0c8f65667891385ff4f513e4ab1bc307b015085f9e01fce9398565de566f2102dce90a7ed62cb8e6acc7b2513808ced9742132df0a5b4d7352b9fc10b6cf6871b380660acc59543c8c82987c5aed01a0ced2af5bb1adc2a03637e30dc8366a5f71b809a64c066379ebfc3e466093b152b66d99d18078404c1177d3188d6bee3e3906e98e2663ad84580cfef5b26b9cc3f46b9675199abcad69291b5b0594a6645e1891dfcac0276b1c79df60823481968dd0ab66f62e4c8e2211ae0c6855a4c9652b121cde6b94e181401caa60b1e88ad2857b64364b0025dbfa5749d006800678a1e97988a24a3328d22d5095a124da5c2a1f10a8872d29de6862042790f885310270343c8ed226099cb85d18601960b328e22e70a430f9ce800f4bfdbe03486c803da92a6796011201aab65146b225df26c909d6931192d20a7e9406659a86671a21ec9e80925b062c7b86d69a605d1ad8005ae4e1eb0cb91003a156b01524c4a6ca3e052c504208ff82bdc878c54460b9b12610110770179cbe0602b43244dd72e202d58df887ec6746bb8aa1e3ee17bff3c8a06ec4ba8c38ddb8eb06659b04fc44f6051980fc26ddde1324df9cf9021424faccc701534e8e0efbe24e998fb14aaac19fc09ba86108b25992b40c736558951129d315e136b448b9825ce378982cec1f8cf3441add33f6e212691df8d7631009a9a2c226734a3a15db74a4014584deb6a043907bac4af738350ae6858ab82b31531d4ffbe83632c6ae8050f3c092a0820cc75a40a8dd1272767a9488a226e97b8f193246d08d42bb58c630230aa1ab3adc26d2c5dcf3bbe4d62ecb8ddf9e6846d11988f5c451c738f4805dfba9e13444430765cdbfa4dc967983db76b62e14c52b68706ea6e5c675942cd05779044be3cdf52768c046c18a31b012d3be49ae24724f3a1ad0c6282c9cd1ab58648f299b588613737058f698eb637f491c909c46ccb2058027e3fd038e194dc8076233b370cfcde537118abd8b16c16d3586be43f231718957d8e2de4845acd40771a32223d65e6f557b4aa06d3aa11012f198c90c4b7f63b43d0dca64ef32341a20fb604bc06dae7003bb3099b2cef37200fb0d88c02afb1b66c8a061527388aa76049d70fc17b314c422ca255491fdc761960ccd2c649f5fa8dde4e81243fbf1c025d864c9000a6320e79f43499246ef680fb496c668362063787f8904ad1117c6378fdb214703d8792f6df8d3e086f73d2dc9480830cc7e1115e2c8651b298c84c8410646d2f3ddd0a417833ae12879ebd027895ccebd3f2cbb0a4fce41e12830ca8af646f09f88b62ca3b305c314262066ad9946047b0e10053c68474df760abe63d76556b54ab05982d15521704d752409a326c01c548234fd8434a66cee98b96c994299860a108100f9cf747b77f60ffde41b022d896975a33801ff71743d8f8c1924fc400c1f2d25c78cc09b24d50b9ead0316c87500a3a311e0aeea9062eeb00c06d40cf8074669e43a8212edcebc86b072f9709e300f782905015cfa6f5c33faba07e4b7a1d492146106c5a3527c8a68233beba39722073fc996d717e93c43d31ad233c37e29ad68e40f2dde114ad20ca189943ad82cb2c4aa99fc86265cd9e529bec8e832054c17861e0392190e498f772705b909006641a55fd8777effb76d91068c12bb46990c9fc6f6334bf449dc168a7689ea728709af013185dc634109216950e2bc40219ec8661e6f250b981d83c3305bbd25cc2ed74609995786699346c5a989e7a4d13387d83bd51172cb2cc6ef7e434583ecc5e666d4bda20ca9437a0358d736249338d16c0191342fded01c49e76da11f09c075e3a9fbb74b225a36887a168cb4936c5b11dd9f39a3fa46dddbcb19e218ca4a2233c4e51b3c5504d4b661f042c2ce11436a4b706d1021555e7cd0eaae37a6808ac4a5dc08e4958af01e369e405916b30478828c43f4a953735d98be813004badf04711c350308d888e6b190b2dc001e136b0a91162c911447e21402a4157933895df7a05130bc8db68e0163431cb63bab0e1c20b9d927d0c43099db246d1f81d0de46fcba91f03192e33c6514c87c00605203fdd0be34a030b8b4f924ae3347b5255e1f4ab10309a1e46c27320e8e2cf606f2013a4020225ea17271672079a61942d9a08f00014157daf54804813cc284564ec962961a8a99210647cd2568bb497e70eac4634a5a7c9da6ef22d09e7e9fd43a735820a1d677685e0d0df9ae2e8f18e0846ac7d4c2fb54867cbc3411767dc72cbce8adff3a446fbc5359b21aa9179b121891924be912d272b16852b2f04f8b8de37e49bd79c43c22d1f7a559e64c710b781b386f9261c13241ccd12c3bc65dc1bcb746af41f1e10aba0e7ef86c1c5500d59cacc7d6680926a636fb3470cb8dca7ea71549ad5d4fb047202561fa28d1b15a5cd99abc071a56aa72530a1f80c88edca911115141d260433c98d08227927ba2afe44dc1e358d078d9d0245b3b82d426aed83212b30c00a21ef1365bb90aaa98021c1df4460356a4c22a2794a3629c658a5aee76785cc166232a11da8522882269b823c6a0276880c251d400a3a23303f26384b5003cab2ebd1408cac5acde34f09110b936f2b9e2580943460266d5a41b090505cfb1a78ae99c3901fcc03ea1023409c2f214126c18b16c4f9ad8f11204854707301f8438ac019a0aa0875cd714f2527c1114e29b389808c144d96d4035d5e0e882cf0d0d882380724b425ddc40f768f184b0eec92319668791e891e39801886c3a3a10c49c639f0548f6be4a574c392b84c78f22a62c6800834e23204cb2c9a0ccc6261f0797ab4076232f8ad66094294f280a447614a75632d2d7863c1104c39e9cab19338e354973efdcb0e4adfa6ddd14fc5a2f6712b80ddcf3a952c83988ac6578e8e51c48f7691039cd9c2c6c5bf6ebadc774a3a22189596f3c73dde91a7de7107de83dbb276b9368e5e17c1e3239992008a66795567489a864e2725c409da1227e1cb0ae1c4ca2c9a2dc95dbee0755d809cc646a6ae9662ee4c924fd32e79d2a26cca3384ce571f7782aa70a4ae97c47918c22adbeba9be5d834c787da98d7fdab27285185106b0cb0866e4fe6476179af8a5a66c23498bb58374577f3b105c44ab92e9364554d56c6638e9b80f564068da2e6c3151239194d1a20d60c8b7a8a2862316011cdccda53b403a55a221dd16233c084494c73e7926706e83a00ce26bba650e7e774ef3687f5d30291e67a42b44d14692e5522583a8c988784609550a94c7916409f32cc4e203409d45de9752b43840d8e54451aa3bf00d111d763d9a2cde292319736c486a6b147de54f324755763f048bf5f309c9100dc26d0a905142986aa0619bfe646ca12768902cfa1a09cc187ea524641c53f9dca42d953a4d14f9817aa24df02e92e7f62fa95cc2c0e8b252d0f963df77e139f78d9a8e7f788b839c3b821002957904c06a0ca00bf83a1869292b0baf6f99e1ec28e225293211845c81c823f9b705dc72227d5659d5044ccf18fbde59474709cf189ea551d1e51380d97c617b4c215da4ddb68e484cda393f3221124ac89c4130926b4244cad62b239ffece17215c34de226c6c33411833d531e9f9d36440e9709eda63d866074bd09cca4c21738822b9be93b5afdf35f362d73038ef9a96f45781fbf810acc830c8495409c305289faac16e334a1a828905cc1aa138f98ee7a204f89c4f61e2a898909d68f573fa4628dbd2fe122a881cf85396b71ba498a24e66a9d52d88525537459129264ba61069040c9eb2a39df18ce2ce1c2b12380184e4fb0cfd3d82ca45601dcad409cbffe37cd744608f20cd9e158a16a583f5deabfd0b314985e664caa27a8954827a276b86beac02e3af802895c22652b8a304a30409926c958d28dbb201930158c33342346f5b04e8b1a70c911ca716be8218dfa64253bb9d4ce97261165894021e5e0b229fb78858117d294324466ad734fdc49867053c4e948680f0c6809796bb2041fc02931ecc147babf5d1c4a4a0be52d77f446a27a09964885f40f3a0023d34e82b70150aec1c00f3fb86b4b12323531a745f32d874393040cef9833da12399aa3476a8b4ce8e66bfffe51c42871d6721d90ef1c626203a01cc4b14b991aeadb3aa233c63f26cc40973b9125ee5e22d933d699270609d61e0cea40470be50c358e3b0dc3f1165b6ecc724fd883e4c58410c00fe0cf87ad49221daa3f0715a313977fd33447a4d5f45907039fa9e565463092a4fc85498e310d0f4a04e19f0ab1188db8bec116a89c914947a71099864c0375441d982f983d5bb502088256c1922dd30cb1d51a8c3c459d12594be33c43a66632c0a9f6501f1cf6f90b9f217090aa4b4da932e1066059a88bbc87e139a2a481e43f953ac122546b0f31dc6d5e70b906f16e4a375ea4df834cb2c31ceb5441e39512261da75eb18762cf5c46ae3925ddc86cf4441c93a660f2127610234e39485c66baf0c962d762999549268967ed7c25aacf4550a9f8eb146a93f59326b29c122505a4dca2553897100f3827c12133a11b5ccae3093999cd6fe47181bc264c23e7a2990ae30e392828a70e65e43fc6947cbed6ce2f274aed56799fb5a982a7ce3469083440030e6043b3038aa0dd63237e3d747631fc1b23ae05143aa3202bcf2c055b50c2f8a73b7d2cb8ba17f724b39ec56635e4766ba0984749d48fff9b1c27cc36283d614cbea228b3a8da1f48811dab8b07c13b1d3119623471be31213c867c81cc630850468222d358d64c4fd221bec05526414a2b25ddb0ccd4a1c9b1edac827e09fc0c8a0d64799e454f23f032aa258b964726e8a7b1e36f330b91158c4fe771a18a05d837147a149c51e4a9575eb39d78615471aa19c5ca4ddee20a69a241a7b612510ac1bf35a6166b6a69b21f771a9c84fd37a8818d11462262221a0f43b06ae90f47de2e61ca208c93fadce2b418640457823329e48946120f29c69b405fbc325bc4b7fd374ba0b81876aa677c1ea57d8009712abeba1b686e3707f483d4f38e38a51de82485fc7e6b1525ec17298862381492290d467d971c094d0056928cca168943e40ab43e409720e02635e71a089d8bdcb5a26891c04a4294cfae0c04bca6f831249c2ee5511639fa02ef3a31cb00c8c9133119d2187b425695c2c59a258c4ae93c15c6be03d35acd3cd7f3a32b62984c20d1438c02a66e61d461031dae5470f6b8268d2680beb11a798c6c227de50af06e3352d3a0cbaae5b6410ca0921cf2c055b29910e263d2b147d434b739513442df700312af4e01cf11ab3b7284e8d770637ea472db451780d469009cb76549e3664692b05938db303007519a09b26e25e032b1de02d0b6684d75ed67e34cdba9984ae0f90a31098cd48872832cc32764a628ecb4d71461769ca8f851cf94c43f099ef6e736bda255062537753984882710b1b908a1644b44ab2992eeef73243524d5440b3bdeb3846376911406198012d827407196c29698c08abaccb9663770bdfbd85e46242d1a1ce4a0a31f90e1c476d7331b4c19a468b62473c1b9c766421c314c70e327330588f7acc12449841d664cf2f1d7c4660a3ed8ff36fcc6385b310a9ed4ae01a682df4fb40323c7aa57401942147880db83e41104195b95d882f6869022cc752f2b6b0ccaaf9ddf0c916944d697ee9b9dfa4d117c19535c923406bf00c8457759d197b281b36b6239b72c583a63653a55163aee0de149e8ce24f004f17dc169781e6a7b0d7ee6383787f9d1d4491c285b64801c276d18340eb79a3bf3d9c9893ec9be5b99105c4b234d35c289cd57b18a7c1f87e667e19e1f960577660aec9d4919b0690b91d1f236ec1285ae027e3f639196b2ef19e70b706a12a344410e5cd92ccbe96a447d86884725d1c288c9a3488a82d9cf74115a5019fa4fc96d4af19a1ecd5a354b2486ca3f900b9e5c82f62ba132c4301c7070c92a160e0180583611a8e4764f1be251608c2aa2ae40ae31620d53a4ffc624061f786dd76582118e4aa3e84fb20dde08c28a7e6b806404f4a541347b5b417c9c77619558d2b19715308c8a3e8ca6863c844620f6230f3ecc1f324719f6ced14821433ed1cbc9a65847c9f90660e16cf8b20eca24a5be34cfb6f22b3a22f0d7e4a52222dc354c1812a01e15ce9760f4a3b0d189733214900cc3f5f38219d0ccb1a407e1de088426af26a0aa0c65dc33d9b94ca835e336eb9c6482fa4768219e8c4462578f7adfc1cb34d0c124e601cf2d06ad5897fc977859c60c4a7a68c62859c6b526f81290e8f7171f39bdd5640e33629721760c333d09341dc58ff025de4f2a64e07f032d51454d36d7b92c59aac266436694648f1ac7fd49c825c1170999e98492b270a729888f52bab4d989167495215b937094212e48a84c8225bcb150909766e3b20198bcaf78652d91464d2b40514a7ac4ffec87c71a4f9ae468364ba5c64aea5741fbab982fde781b94b386617d320acc90a6106f5ab30d1af614759a8d826e4aeb59d40f68ef17ff77f10a5068760f83dcc65c4353031df89a723386b28a42bc6f6515818ee4f71f2a427f8ccc552b99df3859a36549aa018119dcb0f3ccbbde65785694ae16893376ba13d04de306938449839fc39ab87aee4653760ab8db44e946b5ef74b1ddf0f6d1a45890660afffdcb820c9136379e83864cb908c714df3c07678b8f81a075b06b37b8bb4e37434d3658cfabb96a35129455492262ad0b956c56f095fbf014a16dbebcbc42e5d56d8699ca2c07142bf81cd0a832c1f345c847568df4208b4e5d23b8a8a83a63817610bccd71ec2e8371298804e40f05b58f068dc4a4d2893a9606243510ef886cc7b0e748d8a3d1968e31ac0ddc90608b6dde3ba7b2302799906463100e0393458d0bcb85ff90686331739eccfe95e13cb1a9954d64a5910956d0ff0aa070bca356f7477cec3ee44126935c8ca2ad66e1be80649e605731f04bd4ee3b251d78a74cd02e0e16684c92abcd9b8ea906e28109a84f84514fb2698cca4fea7379720cebac267596c5a42844121f54910801ab7aff71792a8ce85521c44ee63512021d93ee868609848ce799200098a18e28e11f947851c6f304ca5c907c74fbef5db2f490c2dbe40c044ab965b2b2235496b9352488ce4d67253e9738288c3c148e37d93a4db1808cf9846841b0d0d91ce114c37a05ba30028da31f6d8df465c3a60119cb01e326d9071daa2335a73cc25d60ee37249d94997d872681f8b0630c630033ede045612198b4826a247337ab00c4124136b63009a3e600034999c48cf33399f296c1e2631e398df18542a58a32d324ec1eb2cc1c5d5f48e61085a082e670d01a1958772a1e15939f2eedb309f42e69deb0677a81f5bd7127a0aa185f8b47231182fce76a733d20175d655add4d684f8f162b3a758441eb152bea308fdce33cf7972c892ca89a3154fa403f336c1a6f161f557407309492b28f38b580d80f43562d484d97c3de689b49d48e4f143bae5a6666a34094d5324f3f769cf187ec5a0dc853669900ca3f5ab4372612176a9c8fae81642403c441cf28cbf6fa68386d9bac8dbda57047bb42930d912e00759a64ef9eed8d09198196c793751858528176c528300ebcc7cae2457fc3daeb39549b00fd6256e21971dca25877c070b5d46241ab2f3c1ec7afa65697804d16de7d9b345f585e4d222d9c3084e17331098da59324781026cc7764792f9ced9a4dbf23edfe0b66952511f34d94fa2c01271fc9d6b30670063dc45805a08ad5da259177a640d3bf6aa7a26d841a6f0b66043856e46ab2cc212014226218221c8c8cf451165851d64cdb208510458671e5418b10c1e458c61268f9084330259cd1240e423cf1b607462fa30abe0888601b4b8b9135440f57658b8a704012081264deb2ed55ab7b57360c7e54e1f61a4d7cdb9cae0c990db67f88a09f8aa32a70a135dd6c802995d450e01867a198cdb87f4c19eb08edcce52355f986da8aa0779b32c7ab230c9145781432d902db818c6aea2eefd205fb2afe91eb9090c4662170261e222ea0e91ad34d5d6617e1d23d9a0281bf919f9d05ffe36239470c79f564981efd17744859b6b13e4e4d969900fe4480e3591b66840d236f7bb6c08f251500baa3cb2424205acca6c0d0861d1318b36f997334b9da55e987ec8871449c4ac1bdbe2f83cc115fa94d2266da6a9ba050481f3369b4b6c3367442a87029a36224e15d43b9698217ca124d59890f17fcec08e7800babb8af30e69e6c877dfbcf67361b2a35622923d39a41be52912b0bec9fcf141322790309ee5e0bfa006c91418de89f917e6ec03a3e7a4c350a36d95e3fc823520a130109a256a3219b4a7286f0219b108f92f4a1d155119646803e1c910ce69c23ec6b358c6e4760cb548797680039828e52c7a27319db52b0625047fd80ddfc274eba295c3a6c67929a0af2648321c9180a78514697b7c45faee463e4c90d2647eba179a9c238e708db0a44c0171739f677d14ee4337d164f8ae49fa0af1eb102464f9b348682605a7b627db36e731602ae5c59b8058b74f2084767410f11c92ce39fa1cb9ddd4ca1a4ab52fcc18631b2de6ddd676127c2ee03666cff6c9a0463f54864f03e848b64ff143e40f358b38201749dd9d01943f842cf756f0904ed57a46482b479be485ea43a8c065c626d20a9c6c19672c539b00b5e8d0c31879a349cf14ee9c130cf6319a5102249a3ae98375c7d9caccd8a0bbff3eb4323d798a88fe8286b472a5d2dfe2156611889bee3f6a8d718952c39fd99999800dc1bef2c300ca66936d3665d9f3429612bcebca44971523bbba5b1a6088fdc69ac9251905fc9206568601d699b7da518748028e756f91d3b869a34c0e7361299e42607c1632162e6c7035b001dccc4031312089a6a494504a4973638137cf51e3dd6f975d6eb5deae14528c100a26ba2d65eb3b8cd9762819835f759cc9db38a39dbfd9109eb8d090e1b470db2cf6be27f3193d9da0e6a9c07b8bc5798732fd94d7c754e209f286ddeaa42f932c3aa47896229712579c5d243b869e944f09ed344dca64dabc1f0e29c6514d05e9a52e2632da8d307991eeee731a68db544bb655b53a50b4324c1f76df018696a234db90460beac94242d5d0a11d9a400421b0a910ecce28d2a684149e7faa5a8838d6e4c3e33fab296c89e46c11bfc6da47d1261d90cf00e293dccbc0dc97f30313e5f9e08c796317571eac4f2c5d3906c2776dae7e06c9b6e1f720cd1924ccaf731c264ed5e2249918cca90a738804a693e5c830a158ad4e2a1330c10ee1852b5e19cc7c3bcd8de1ba0da89fe1b74b87a12610e5fb610178427a766aaa9f9242c35955078f0c0b6d419e4ca1c84d491e4a996ee13292064746635ee0da23b8ef07788b54498974131fd215f68516e618d382241267c49a7bccadc572752fdfcf70eb6b124ad4fefa251c2c8e367639c97e2b4a46c59d3c481820c92ae909ec2af983708fbac78375a302f20c72768bdb0ebe8ecef49e721d588e3b503e5b2449e63ab306b1d06a61a167ab5e429db44630b7003906d32be458ee78d736361a86cc1c57193b6fa0d74944d913eca86e41384332c765df6d8c8af6874ded8e3960df0ee655668a65f60f13d8973fef6f55320213cee869460ad5b8b302d11b409e9669e9b6267e140cc82b78cfbf51db31491861de0107085662998d5c1c72d61984cf39cc8810f2828646f48c1bc0c0859d11751213d86210c1a252fbd6541321a1dcd4a61e4751288196ee88f989c0f925411b17c8fae960a0a65304bec4a33ca916c1045aa0bc474c01064ff64871dc7deb91953a40bc7e3a9587409b86d601cd19cdb6b181236d389d40a2371586158e8e6386f99d083764b1619201af94fa349b80fb78508a03bded802fb036658ac32ef48479ac4b8c86f5ff5b512efc9217613db311c4ca6065829ae7fadfb1a929dceac893697d9ad760c008cf007afe1a6f8928a976bf14c21a4d3820ed035b92a364b1bb1dd18c4092f847eb62d98a658c71eb8cae18a4f2386f10a2adb44021c5044183880329edd667a70c6909aa8490db5338092266513aa454cc68b917546192c49f320ea73fc9f04522536b875c3627d1f314c346f7332e7238bce517f5905dcf30e7375b513942487721fa49e40be8690f95e964b1161931e4f0c6e1bf083b856b663b602f82e895811c7196c8216463983ace5b2f00b844cda26a480f7cc31624e885fd185069825511d61cd77e7d8336e4dc558e32324c1b8893286cb2b4289898c30380c98395ab1f7833e69ac78e7bd954e0bd25eb376addcd0441666e38013b9d3a7a6b7b5d1d3012a048a9e246121c3b3b18328f76e9ba039d28ce5e3818ca446023ec9fcd71cd30e4c9119d80a20ad21341f22ed9b3c3845177e113e9587ff076124e9794e80469cf9b0246196c21f76c954fb08bb2a1bb070808650c53ab9b8befbd5e1bc4326e823a1c9be9b0528279304ef12355d31270d6315a9e439a210e0c600e15e65ae84a07ca21cdfc0608254abe12cc4914d194e09bd542559bc65e01fc408a438544478137a7f72cee15665297158804492b92aca1d048f9cc819a069d116c99f39cb7ad4f90dc56d86ce336d3af00140f6b2110df7d891784dd27cd0a657d2083ddf55442a758e0dee6e24a75db85c260f1321bd7c106f2a20ce147ab5c9e36cc1944d0e712b91a8bd818c95a471f8876c673051b59de2bc90c99d3d932820606d8c6c2820a6a5cd0d061ad31e73645ba3545283382d26439e33e4507996894f2c17a0bce560c991205d3d3c3b70d79c9914422695ab1c6aa835e3a6cdc6e6eaadbab488ea2197050a98f64303649b6b6e44641c714286de24461ba28074870c3128c912588df7240a3c398e68c3d0ab8e4b445f444e7884e1613652c3b0df04a51ed90c90e52e81379abe0a65184807a84bd4f92289c27ed186e7db22edd925c6b2c28d537bf9e53431006d076f4677f8e8da4c9c3a11fe52d3e73ef09b06dc0236361a844642ee3e611f03f0c4d113d36a54449c884dd0e4d672f06d8520cf1c75730b8714e614032559da5fc798318e198bcc44a7b1779c6da467fb04f19924557dfc8432d033f699002aded327b2c61a7b481bca73d733c8d62df57005e4e93f0c93291a8f92f2906fa868db38d535d9308bf8a2601c73813a05ea01b7bda58aa945ed8723bd9649df3cc80efa5c33330af186c7e832cd83415b3707e50b62b1524af1eeeb959cef85610bb2d5c65827d9e81d387bf18372d2e8f4dd6ee21991cd6d58da1fcc398b7a5366371fdb66cb6a34cf5860c2b2299ffd008c410e3da088a36546201e101e2d6b3141950996bda486860d98674c3ac2eade74e192a1980d2f1da7325b210dd96a798b7ba94f03c31937fbb79400b24cb466602518e953108da9c14732f30d4c1e6361772446063e74e51320ac6eee2989b86236bc9a3d9d0bc887b6e0406ee9a0794cf1e264a32eddfa4c76cb1bca134d3ebf8586296053324ce27c66b8714eeceb4bc501d95684452221d1a8d82cdf3653ac1f8606f386cdc3da0fa63659e8cfc48c82a8974c585225969bf01f52aa83719353cedb403e70f20fd523b3d3316cb4eed17eb20985002a41b327257becd07b6f308fc4ce1b46990a2e18c365395e75a7587e79624f3d3ff8032838e28e4af6021dd8f24e51621b841a0ae480d826033523751d159059e54b3bf7914aa532c68808a25cfaaa18a81e1db346890e39000cc24821ca94879aef7739679cad666135147fdc0c67be22bd25a408c75c71bac1817ab1c313ea1926b9b12c98c8a5737af4d71a199c4db569a94d7e13db7f18b29aa265130f3866863679084387f2004e2241798a7927157901b32f00e7c31ca368c89cac6158581b34ee36bc1dc0c9954eb703984c61c97d80709122881935881eaf4e590a4581b0f927b63236249d227522f20e73ce03d3bb87020887d82f59f1458bd0730396adf854485353ad10f46e926f48487f827e20881c40df207d5fd695df2da8faf5b384194e51b12d4297a02e16e2c72040f4e12e2b1221c7025ee856e59432e033f5703126254272cc89a5c9b15ec154ce2004ef93e215e1e5c1a6a560f4d09e5e2091e1180470c20d1d9fd96cdf39b39ca8a13a2350f159418712c91a22e9da70b8b30c9882ccfae47cd77d4ed87461725cd3c12094b30f926e46d341e1112609d241a99fe868072a0988f8ca2c27838968b50468684f95947ed43209fc8cf0061b5593104476e83a8bac1100751357751444afa32085ddedd88747e5b348cb0fcf1664c81be256812c11238c117f1f6101059e28d9108d0091da2f22adebade0fd080599242e4efe20293d0b560c915a8931044257a265f97104057e35a119d4840996a0b78d20c1d12ea81a48568c209a1bfceb2ee3a0511545466e771a912c4f8ea22f43918ca6787d20b389984fddbadd90ca6041365111aed1806378832fb92e0c9dc7a9c62e46e37709a2cece0960b4d66c90ee21d30e0089caec337401caed1693969b347cce2ce397661c9e72d033a77c1206297e2d9a4ea08f4127443878a2c6b4e21fa4c661ca3c53b9cdc15cef9e2e7defcf166ef1f3f502611c659fdb487e04ad1db3e9517f24bd7aa9b934e31662dda9060ca7ad0024d8aab0b19268498886ada0ca0322001dd63b30e0c4c33b4018d549ab842db30b5d462c1b052e10164e76775b32166c350a53bab9c62bae0a60b9d14a4d3302f0ba73a09774d124d080c8e35061581c0f412700ec8f61b71a13297ce7a020165543d8573aa56d5b19888382f08a38cd8c603323b34e61cc55bf91fc58994603293903c25f61343906dcb2ac40831609ae099f3441b4e4b6b832d07a00928e934d50c53840e972c0bd6006249b2ccfab0ae699a8589f249bd7761799f207a866902b2e0c430f933639f64614adb3cf72c7c616d1a2a291d9af8f96aab14270c2c1760c21dd92f4107088973e1ead067c9355d886b449804aef6f67d78f1c4a9058af30f9cb709db3271c184c9fc317f011cdc9f87f436326d9660d271ca7c15c5e294c5120ca444123372898400ea9e339cb8b106633f5b536e62646f3187e19b1e45562a88896568314533df4a46827033a2d41e859c742e194744760c9d8bbd1487ef8bb825b4272a5755905906b446415686d325ba124032a9ae053d7b35adf332e7123987adc2ce316d9b35ca9ec01e4ba411c6f4c21177947c2f4f3309e9ad48689bc98014ce10230c71e2c46d8d070538c7542c0163198985145461a9639489a6707238789144a67a93588244e8e22c99d52c962c726b14ec70f71ebeea902fa454464197246bc3b2c31bfe85eaed4491087a90209230f0897fd8ed02b8b2bfaa7764c1403a81eebf1874df9a235207722abadcc2d8325790e5880cc8fa0d6ce5c2281b507f816db8286f73306730e8841b8a48dd4cf3663d9b0af9f4276318c79c5ec5ef6904f99eed8923362ab8e6b3efc43941183e4a799965c50f11b74b54da4488258f93239c952e7027b7d882454fa7320df4e05c1b8071a1fc52f2e19d3ed676803e453e09029c43840d092901ef2501607ac8e2cd21b24dbe7594322c94cfc0c80379fa981a4ac23e01281cca3b1bc0b44cb0a6c20955a721a03b92632b40c90d20c739a45e61df34321c2798ecb3004b94edeb28e5c93d07492dc02aab3282b4eef76def0d3865413e1152acb04a1c9c74990a49523a17987988258bcf1721a94001678b5acc62780e80a899122421eab17b4ee7dc214539900e1b9bb0d5196cae4ed3341d80738dc3c0cfb2df811b4f485cb88f6f700b319d7a70c8227c5a3259998e1e54acfb9d219b50c54c8e4603e63dcb9b60e96ee7a326fec260f81084098a4e3b5a8815e61ec82fdb980655a1bbe65484592693a15f029116e217608c9108d3e19ed27ee56100d25c19850e65ca760b10485978bfa6db34eadf625e1eb8d4125f0973502fa0476370c14bf506d87c8298976f866642a1b8af62e8b20c1915e27ef3ae89e25c45bf6a121aad566c75120194fec4858300314c438006e6886ad003640fb02808a4e5cf221eb21cc29a2ec1cde49492f3315317d381a4c606bd95124cebe40c60d604ba64c9542ed5ee4fbdd8681884592241aa6f00f7b5610fe4c5d0a1421be809390c38027d65ae40faa4e6f44d459a7022d3148c262cee05a81cdaefc000ddb66e96f027382254d0563523be04094cd836b0d9007737a27d8aa0728e9d14845b0e78acc67d0bc1a774613675834ad25ea3bd19609c451e45f70868ff79de1e25f610e75c208734e60827031b5384ad00c7937af8535ecc9230302c0a3bdc28c38e09f444e43711883cd473f03d129adc060cd09c04cc8be438a14351a533d6660e144a9108efc1132c19e2847091264b0f1257c23fa8db0a1328c0914c15a63690418dee9c675f938f7e88b7b2721cc67d6de0b80fe91dac675ef18a1f9c2e4b344c18c644c22519be86d9083382a3adf8e60c31e6aa0905c1d13a8b9086ae74bf11953856266102090c823748f765fc5a447d463f515c48c26c6ef3774279478791c9ad7e8c6e2201d2f60968582584b8a93f21172389b9dc867322b50139c7a8415ce3915246fdf51629049ce50f25cbbe613f5323723c2ca84f6543f61dae7f12ba048a828bd80e68cd0999d430628f02b119ef5441ecf89b4f015379564856cda38a1bd088a6547c75988fa62abf10bb8a27cde87b1d78b78b62126202b886a6d112234809677f25ced96dae2f241fcf03deee6b13b897fff4ec2ca736fbdfdad072419570fa08ea0c726c43a6eae12cd9cd561f39f6ebba03cee49bf8b38cc8e8530c1625b503c2bee53d1d8d5e095118b04cc0217b7d9e2f2f668ce21cf4290a5a5631a3111c2c12171153c1906363182892e948ff3f029e4b449e42d03309ef597a13b9cc9627ce86e052727346e3e3402f3e5667e7513a8a3878aa16ee4007e8a023741ba551e919fb8058ce3460db375e8ac36ed1f2979e07e3c3ff9433c590a7bf421f58791574cd60f49e7cc5666ed1a14dbae791b39c10fb57400b5dcd2aaa4cd0a47df06c81de60870b60b37541d877c8b207c9f03ab41b147d376783a46825a27d065ca9a4661f7b2eddacee62716b978a8eb7fb68f7a35022778e9efd89a4cf39667ff3cc1c62565981ad060433b5b565f9f70888c6a9878d486521a01ed90ec9651195ccf24e3370bea12a429e7e0580684f596b690aacc86646c9ad1f1a76cdb931a19b61c4030241a58915677a93bc47ec4489b0518594153ce330e30fb1bf32f0a394cb1c41ba6b2d09b3ed212ed1d19df43a30f19c8dd4007611a16aef9661b16c589f58e613b299b92cc8e732711a44e8e2fba49da0cd4b0ebab6113bc4ffc757a995d117fd003d9ac85666c17403814fe6e9a2070155cd1db20f73c0b7c6af7b3368cf1c4bae7ace999781544769f705496153b600cb0c402e6000596944c2703c119309cf8dd38e122ed92f3a9b1bd93906e816d1a78aec8e224011d089f307d0d4efb21920aa363f1971091813591b709dc29d72b2accfa2041ce8ee388c7b01bd11976323a6634e8ae8606eeb92d5c911836163e72d560cced5615b54dfab7a38b9659991464b0228936c471e20e2380589f08cf0ed2c57ae7cdb73c994f84b4113cf6ca1827d14693beddea4c52ee8405346c607554854c4e8a4769391d0ec4c8f7af223a9aa59f705682d447fa47d1962ccf9658871068d2746534053d6105019b0913adf0e70620782017846b149af971f31e43e209b2b8e428b1cdbace5be441edf3191b912ff34041ea4194b36e6d30cf2b7d05430e48ba6f591e20f0ea706d9427f8378b7d8639b9345fa36e4b96768bed6dc173bcb257d2b81361bf315a72dc39624699324cf7a6789acac58b32bb2c8193f35ae98708f52e74eb00282c08cc9a279020547cc728150e5a436ca14832a588544a3c6490b965ec4122ab1ddaca46af9eac0924fd7dc59eb54edf785969858dc67bced9124ce08f58b613688430e80e608c9c648aaa6697a21ccbee47c18d65c377a3710698382ad8372749dd9a6e900af9a1cd266508338c7dc3eceb3210220560faeb4d1d48ec7392fc8529d216243b8cb2842dc70e1fd6321751d0995d16f6dc3485bb3cc83d27810546583e38e6546ab12cabb6288b988c08f92e63a327c716183397edde8a4c91485fa2b8f920ef63ed4055c62984704b30278de4ffbf3e18fa0e207c135b4b424e3f45abf4e40f57f3e1023b962e3298a349d3ff41bb414967bdca467f979c2786117d078e7048ed53da104fd30a9a3c8188f3ceafa5a01287f02a559a7f332e9da3c653cde057147bceb1a8de10f75fd3d44ff420a3ee149cba6e4127d93a474ceb266605f87d98edc465692850e64b6b5955a0a16a25d0307b9117cc105560eb245533d8b401798dbb3b19328335661881c5f00f6c690619f7da66fd33c7f49139377a210318d5c8d7af9030da9e7020c48db679b7ee14331a94cce2847ebb9299564a3b823ed736aae034fb9d2f9cea8f199538c8ca5b861ecdd025701e70beb3eef905dc4893aa8b1f629906a53966887f4b388f0cfdb6758b78a18e05d371b4ad236007be3c89f42c121c450b15a5602a6570c40d4780788f5ca382e5e803d4542094363ac883f8dccf93c1bc03916be0b457c94946702e4df50cbe225272b99885ca7f20020f11c76a9708fee16d430637619f4aea26c86e4ec8d93658cb5e757d06c5903edf1a8a914b6ca59aa58f0080b4b08d19e5cb7bee4846ec77c24ec91244cae2c54e414c944e49504bf09b028a96321f1efc3063bf94220980ca53c54d606aaa4964b1a9718df0970868ad9114544216d90834525f1335924418179bc2c2ed45ca3b1112fc7cc48cf4a2df45cce13e198de0ccceb84108b4ecac4f3b271e2fda58455063c427e3bde2d0a241df26b575974a4387c3b677bdb4c8cbf2ee39b6113adf59a93f718d7669f6eb8adf226d473883cce392bc66da64cdfe622ff7f88435ef91c430770665b96102bca7ce675a39575f194476252ee12facff2639bc98d2d8d16cfbb5081b7ac13d6b8d8ce4c930f4d8006a25a2ac8d15c486ecc6e241b478fb98bba4c7ba48d27e6fe12dc41b8bfef3cc9876d033f40f41b65105129bde2c93a2b45b809de145ae3d6de8983de035679bb1e7dd9e34c1f478c932e89d1fa9b14209768b94bf0abbaf699b28bf3631e419a88f4c710950b10bf7c5c36b33a54db069d19a070678a2d8bbc2c04dfee7366cd1901396b74fd83134a94378b61c0fe42463b7ba8af22519674802111e2508582a2aaccc444f88a67ca34e42322309d9e4c720e5484b243907f45340a9b640373911b1b3668137992b4c886729451e0ee82e58833bb755a7c6a226bb3ef55abc650df8fb84637f617dc5bb61d57e8cebeecfcfab6318fbc6f3a496067614a0c605230c858c66a73c091050c756431683f8d8ee6923b8d00bfcfc13f4999ccebfd34eb91363ed75cde9b8c8fa4edd324b52cf0c61235b3a04d3df6274e39d2cb8f21e42beef1e4c432b5bac8c8cc42092b3bed22fc4112e155b00615d1db80feaf8232fd3d4eed25af22e30ecb61ef6384abc1743cc379d7b8bfc23ce4599118c372315121e9b77aeed6b09a411474605f9bbe60ba14358932e51225f02b7019ff90d2374a6fad46bae0e3b5375d0df290e26fb3aeaee636e95544e52e7e108dc4d1a09a2b6c588a064f0175320866ada30ecb00b0a36635d5b0ae9c63f10bbb84d2a24831bd0319eb6183c51714cda478ad90809def8c645349c131eceeb2610b443c76870ca38ae29e342b33cd1030442c260d32dfe6eb2d61835cc87bf8c84f7f59169d326130a8d854441459eccc76bfd791c29e79a526050dda94948a8b642334d2aa462bd2ec5ce57470c1439d94501b9616381480e029c5d6a8e2e603d61c804bf4ed42298941e845e13c914acd4b688d013c8889c398650bb889ac1d1012b1b4bc1f0ccb2104add21763521440806ce37033191cec1a4f7d392a9d2755319d58c026f17e0a0d2d510f377739a12a99412de8ac21df60071391183a447502ef0498faa26a389ab7fd006c371714490f20806a729399612f8826dbc1060c614b19298d941da60847418007136448b2241985e4542abaa006514d33e7b1a799b02fbbc49c5bd7644fbf5fa1fa1eb9384e33eedbe3a298ddd93ba665ab6084ac469d352f0d5229b30d4e051ae5d62459b896c0fc6de6d91cd85941b482b09f21a73cbdd93a9479839f7241cd472dd1bdb48ba837d26cbb0dbd463d4b683b2d79c252e6399ebda51718f7b9cc8c5e0b271598faa4fa4374ad74cf02caea83ecf560499f36fd9eb259b7e5f974995b0f35e97ab1ff27d632095fac7dfaa3a0162d6c7f8e514b40409e849c8d8dd25263b28e299746145677c0283e1d361cd9a3b437b47d2c3d9189f6078a6308584b0d6e25fe888f1af040c72386f888fcf8381d5598823667093c7fc2629620af75f6ee405c01c2cfa624034db147da8604af335ab8e7aefe2e29a61e5ff86e8f1fa64ba42e2393bca526746258501c00c916fd1df9f660d04801465ae03f4de211613a4622b00ffddfe6633658059c2b8e06651b1a983a7a1b0c9ccd2f6ca02171f040d6fe625038e49023ef7000d6db50edbf55b6d8b14d4d349120ccabff10a7de15910cf05a65d42c27e882047a515e0ca222811a9996e655b4a61c24440071c9cb9c86492a7fb5205c364f094b4b020c3436d0e3ef7b0f13742838d6846a49591e9d4b6bd19c5444c7a1f037cb9c0f0ede80258bbc55dce79beb2d499142885a599486400aea31f823f75cecf7960038d24e11c639133ae9503acfb2694fb66d08535cd356584620b884f0c833209b9c9a49017ad3883d4bea1b7d3662b46f502287b0cbc68e0671caf54510b0e080d0f6a1c6e9668c4b6a6d5b32c9b256fec8610878531c6b9c01cfff4ac2ef81751db86d589ae661630081af3ee47c285c2c7059c74ee1ef6c92a6f48e6ca709cc0a08c735051cb30cc042cee3ce5242541b8c24683a46d039613d7a79fe12ddfd68bf7502a5192d08f67f94ab06455fa6c86c6e3eb59a39aad93745f90fc8200fec81bc46a6581f79eb1c1b84f3e050d59eecbe2f853a10e10711be03ccf9b56b1185f898f856d7686fb8753e4de663536ce282111ba5f6855a8233a21b1bf48490d09556741d34f081755dca75c76a159017063b53601a18830e5f95b4301226a5adf15135845a0a364d256f83ef03861a2a6107db5fc7f9f81470ab74aca9c8c9d43681c2ac89e2385eea59a41d61d221902581ba9241b2e5bc25a1435da4040e20d563cd8a3e44e0d7b1b9ccaf0ba7b1906a5a91432a9b25de04ccd7bc8f9c80e7af735d90eb777e306f9f2b8b04b63112e501bced50aa1b04588f6e4e83e46dc97a43b922c4bd8eb5b2988ab65b4ba75511e6c176b10f090652c3f737a7ee8b6661cb746190c5e07fa125331f9f07440335e0ba3061f860b5fb6242a62641f4c8fc433dc179619227503fcc7e6c8cf132081f6980a562f43c38d8c0df05a14b42e86de2fcc9a074efaa6259ba481846cf619b008f86150d368524e2dc582613745ecd14b251778dbc8fd35843203ee2f17734fa41145d7173878cd886c60a2fd310b40d79a4eb9f1dc1e235711fc79c96c19c6b3cdd86cd8779399cf0c5f16699113d8c7606439187dd0c5b4c16d84e420de3c5bd57885a29799589aee33762b1a23fd60ab86d48084c83e237613813c82ee0b2a8682da72d97761b6e90478732ae10cd9522661c91ed9f0ac8c808344b75be16833f43c83ac8fd43d828c17807b1b567db6a89a38a36cc32e62778bc3b5a47744e93669622772e1b7730e2ddda30499e95c92646054b4e87d758639118d78feaae20955a241db8f200b6e9d25df54534669045e129134abc7dfe46ef990498c214d1b121dcdef23eb3635b7216c974134dfca0cc57832a02d96d4c5cd19c9c142616018d571bde8eeba9322896cec0895b49801de1725b90b380e44fce39746ce4934a1fbcd91a6f9a36058961ef0a33c9a35508e02628aa2cd6a290d15ba908465893a98cc530849d646da0fbc5ce4648dccc826ac60b37899744684286a0a10840a112d1744943aef6141c2800f458aae3818322c81df9fb0d005e387e9eb68dc2ec3bc30495c37d932603a5c1e1bbf851359bcde45475b82c71544867a4e93d444c90a093210dd20f15a157c2f7246e36a7f1b9e646b70913ae29b3977bea31893e701381ba4d284cb11259d4af414e19ce129e9821c8abe00cc89e6ed3494a5df0711d7ecdd0c808d26652bb28eb26258d18ecdfd47c232f3411ccd4e5658393828edf472913c0d06fda3789d88fdebe66b35c1cd1b4e45731108824f290a6824df4cfc930c3aaa78f417e11b16fc877c90624fa9d80d41df60d21e4b62b8ff1bb9d426f05e8bb0c802681be0f3ce14196a759a798c02d0125357498034cd50106f9eaa1ca30418620d1bd638db8094e06c6f30e4d15a6b10b377728c9ebb216d9e05ede030fd54ae5e2242320899df1860c97c13a30e832627897028d167e435b2c27dfdd2144d9e07848f61255f02398692dda482a9902b1d133f84fd2553c6599b02f51510cc39f20e30ce9186403d6a095366019299dc4736503bdef905c171ad606dee7a3bb57b997d00a2d049204cb8d863d0ba1088685518b1a6296404370fc75880000dc29461c056698e31c75b842dd177fdf91eef88f569b168dd684ad2eec801b38f66483088ef21a00e4f1c8e4a4d2f6a7b8dc933d10e6ac67ef0dc70f7dfc30e1a1e3a5394fc82364ef1d12f17c559e3591b46c07d1704d229d10ee47019f200202ceb4166b31c6ba922687bdd9efa1f693b5df168594f19a99cf2c3aaa60547cb4b821109b66cc6f645d261dab82c1d356898e506490265323eb85e3c7733368f1b42214400f3906647f5ad9a19ceb906d8333d8387a7a6c23057e8a516b5fb181cc9527f088077f1f4468a78ef866ee31458c07b87f0af41860f5dd4e2e40b21ff983901737c40600cd00728f21d050a337189249d64d07c96281b82651fe4b98254ea226d313cc0196a2c7385aff23cd20841b528c16862062894774b8341030c5c98748359780ff65e19a0b3d12b855e368830ced361c238934b8ea4cc43a0768972ac9ab92c15695ce34e611320d4d6208636e58bf6d335618843f2565b393fa6df868b23c8d8bbd362c86ec9e1ec8ace0770c20271136a97ca82c0b228d13558a9d289d73fd591d5910e7380b746caee867f96283fcbeb9cf48b187ece11e63bf1291e68778034c8017e502809d5f9655eb61cb925e86748391ff6c992e247604ca6b2e7541d8d81283e89aa983235c9432329d2482ad624f724dcd559ce6c0688d50a9c640c212926ed0e0baa31f57fbbdcb35031e519e3538c8b1c8f9473f291acadac27fc373bb3cd2dc757ec980cd913097c36340a97685f670581d61989725376e48432ce10a32e9d4468c00e0118046e3320cb62d95b275ec1968a00e93581326d8e229cab2f285307cc27e197bb5c7e10821bca9a16ac27020f00cab1dec0208b540ece83d8e64ed85cfc22c400df924f5712ad21705e9dce1b8b0ce10624b50b039905575337c2b98e1bbf04298cf6e052a34075cc966fdd43219ba04dc15011b7ac6bae37435810ee204ef829a2d9a634af1091223e4a9a33e13f85a2ed27e18262beac048010969ea2543be58031fc4c6ef605b0f8ee36bdf8358d9726eb0384d08482e12a511b958c1ae3b2398edc661b552039d96838b23d129d17aa33222113648e46a02f8e499d842103e9b9a1b5630109bef948ce61654c04b0546cda064ac56fece9002adb5dee26a02419aabdeb5cf5e3378b4546852e2b185cbd9f32a4bf8adf37c1b35074cecae23b7902a85a7aa3fc118a46dbe6235620e71e67e202d098516e5c5218831dac8b25d00a40ef16e006a86e8881783f143f9104c8563100578cd111b13099ccfd806587fe861a247f82f702894cf8e82c5212019766130873f98863ed4879df2e8602924500144dccbf11904e0b91a54aa21d91c44d2715298f454e03e727108c9b82c45137bf42d1e0c73c05bd9c84b8177823c1e04f6177257a52ec482bb27d41ec720a6e112c6a8e6ee39902ad00c7bf9407506a0bd5c5b09a8e080d41c520642d460c28f998097074c87662c5588812468f1b4fd92abc151b71830640377d59056d05036b9b93bba28cb854b8a0897f27542e102f9c2e542ab907cdffd6c71563dd986d8b355d2b8907e3179d23d4abdeaf0bbbacd9786e19f9fed59a6fcb959da7decccc669bd09785e366cda219ce5de5d751c39d87df91b4f3c40c35c37eb360cf9ef7e4fdfbd0712759a30ec0d30497b8c89d39cfd4326b2b1404f20c773d6b93b06d93aa5f7c49b4b4ae3922d1932e74633c789cf9b6257358b9c42ba0e60b864185712310f84db9660d266f1884474f675d3aaac12f684141fea20bb83a219f6de83483264d2bfdc8692b4c754ed81a3f140c2953d5c63620f539e884b504a0c61c98744ec118439af2637e57ec5d16ed1a42d112dcc702695310ce9a7266c06d2eda2c40e72ab46c48fd618c33488a3b0f72ec249124ed33282497eb4dda78189c8405c32593d3cdd19ff59ba8d23af20997223011d40182fcd98acb8d000e91a1a938af0c0669e28523f582e1da2a45e6663c772414f6e41f10e164946f3263fd85557f992e7cad77ca06ceda9a3294a6efcf6c9efa968dfb9e9a2c14e7be8b10e8d61926881d1b93eb9ed33610b2255576be081be49bb1ed997d1b9b7f4bdff4f19a72cc7ab2733140fac31c52d115752c6c724a5f98572979ce2fc58bdbdf7484196fc64cc35e75c6b58ce800d5b116bccaa6fce3201c4a6920733450c62477b6c285f2238a05a7d36ac06dce7ca310cbbfd8a3b99f1cbd4779228f94d29947a657860b950a41df339e2eb54c330f9f96ce70d618b91cc996f00551e0c97aeb7cb52dc55808f552df2c8d0b1eff54b98019c645b2ec11ee81a622318b3fdc872162e49b3114377c53076c9aa66d6fb9dc4cdda4551611890c56b22b46184a306d587a3411e196ed6659d010dc4206757c121d904030331f9cd66c57be598345d2120582734eecaa292a522adae7e795668948deac3a6ea56dcd50c737f2c048327de41f5fedb3f52dd7050a5f708b80dd703a87947bbc608cc1fe9615122b8832e3a4f9e88bfc0cb24d52b7341fdf6cd22e839f4afc52f3f4f725ca4f2fa1f743b6ef121349cd1de7253520b88189294f348be80e14d93691792d9847b13339992fe26da7e186144cb667b055b002ef043b38a1e10a96dbf2789e648c5904c91fec19c6a2e339e5d563ce1a6d985640412f2532ae48a01f45b1febacc4568550fb1c74ed7237b8d0f670b339adfe0bf9a5736afb639c743f37e19bf364949ebd1b3694e244cdfb3b8cb0aed3d689835309a400784680c4bee83e18ae5c825c93354825adf3105280fc494ef00f5f7015d0fe10301139d8b37220702920e64430c08822e57b127bba715c8c10fa3023103e6b98a688c970d92f12fd85e10ea9405b20fd538b0ae22a85891ee71c60501dcf60e107724760d996093263f2794e84033f9b3008e46d58972dcdcc563372e48bba24283600d3d4ed0eb6359a758d0036c7a86349b106d11b18914c44de50075a80dc7fcf6418dc7d860863d835249b0eb17d95b073bc521b290e25d7af514213d27b05d4362cb88bece1d7e09475df827ca3983711d24d45ee9da1cef7d128e99035c036e13fb7d71c80e4734e3ca78ecad7e648d867d47b3da67a0cd0a68c393b41926ae571e59578a685523451f6682f70dbd535419346d51b1fd98534f20339af0dc88a6176b23b9d528b72833de97c55db0819947ca4b9af5c1bdbd4e9c81f43b9fffee82321c739af8b7e6701b05b056672d03a4cb1fec333e094fbdc663355338d05ee92769a7afa57ea82512cf1934e53feb1599d669026f79904d9296fbad9869f97755317560ec4514163dea441d512ca7ce06dd314ebae2a241faac83061388e14f946af25f8e514168bc5f4182c4eb72210d1de3cf2ea790f25fe44873c9bb089e2448aced6cd74474b6b21e5820c652319d16cc32d8c97738585f2f732e74f0be6198744e1d518e61ca858fe0ad826da7567a8ae8a9172704b00f368d04689e0ae42e693f763e80da95f6f9b15014b3723c57105c84f6139b4d49f26fa5f329f48ce5c73f75ba22876a61cef1af08a641134c129f8ac4ff08898549686b2288bb445f06eb7020ba4f400c1d384148ac0dc53f033877804874332aca19ed3a3bac3961225a10841f60f37b7270db721fa572bb29a64b1279633ecb000cc8be6ee911baf23c87f38e9ec2145b5971a28057aed372395c4497e15568269289c565286fc0edc07c13a83110f30d02f23f50ea0d6662324d626e6c581509e81c418a23c31f45c85c3c1ff6049c80f4d52498166c8d22738a98c4d9a7e6811b79c10261118e191d26cdb6a7f9218c9b536c8389df9646e77827a53d3619264af08f7cd17641f85cee1eb11090985a47ec110653821066e06e4c10ea86eb3f5ea2fc5beae1693ab09aa8e6a774eebf6739671e3bc67dcf65d25dfae9d9045d4b29a9ebd1543070ff9edfc96a34b3ea0d8267f825dc33e8fe8b32782cd3ae2827c539418146e872335e56b4e3132a8fa5d61435f69b9b99c3ee81d1b6bacc42dbbd372921471e8a8039b3184a267f7378aeacc823229c3ccae1f726c320cbee4e3b6e92449977c772a9f0e1d6c8cf39f4d50aee13671d5a4f6b469cf52f85ff4461d79afdfc8edd3075e4a57cc6f4316bbb488150ef8cb185fc0491f2d538dd887243d4bf20c0244affc340cce674562226c506098dfebf1305e4baaaf98344ab6e615339ea5a024533b99870f73f9a27147f5908ae23817cef42410036238d20e41333201464bc53c1ff1f68d9b3e5317b0089f845e715498104943415651f8e79664cf756179a72fcab2b43d04e15712883fc1cdbce2479b2885c34a823ea8b9844ec030e5e96ee87a87a0b781864701e7c4b8acece421433902f00aa04338ab8898e4d599592bcb224239081b1fc0642248972de91c7a69b97b5dca6df5d7bef1c07fdaf6f9f1b4fe8766a8b029feaddc70d312cd40aeb6a49db0c879e66cbf5295ffeacec739414567d710f50bf0054817a43e27388d967ea7749940ee9f18f199642ce323cbf414e89ff5251265d8dc667700658b60d7f718a5077c0bf1f98a392e3960ce459c7cfdf4a6b4429daa7ede9b6c38a1ac69a6e40b5342927a8d787b88b8065c9b54f0ee680c236f113d85de60b51b664f07492383808d5159e63c999098409c7558b5080294ee1529f6582ec2f61d5971c8aab339e3a3740ba0519461c19c3541d24f7cc34301a761cb2f25b5f5e2750b8c9a04636bd190a82f4b6eceb31d2698331e1518966e07319513cfe0fb3240dd18dd6f13645134ee7b6d76cbfd03bb7660b42a10b9a4a8820a3e24334a21668b408080170b131051d90c67b332ee3d968921c159ad0d77e06c0333688ce4d598089029cb887b077205a17d2bc0a61d8566e4907d4b92b59ab1441b79fe212a7e9783daad7c4214732cfb8594271f80775f6fa928398c1baa2e02f9a719f678d6c09ce18411efb6c9247dc6210fb0a71c5b34d062aae109405cf87f2fa9f2df26b58194898b34f74021cdfc2ef450ce393910c8c621bbfcf904086f80f15dbac6b223bdd4a64d074457ee1666340ddc19b9c52eece5be34f35fef13780588110e3fb519ac0bb00673b2b60fa9fc6f3c669dccee6a32c415606d0c50b8933d9e1e1199742f19d44f93163125aed70112533f4cc6e3a45ca560cd8241b536b294fccb206a79c2f918426c62bb80ca02c42a2845357a8c26eb189d5db183b21ab61f867d97f9da634a5ccd7107b1982e2026849bf99f756e4ea6ad98e3fd03317d87d6561c70cda444f22ff75ff309f8467892e949cb53bc13f6fbb70d4fc30c31be88d23dc71af7c37c4ebbd4fe38690a5d82f10218cb8a5c40e9669d526c1f60be4cee9d430a999655c4e20398dbf9194c60b7863e4034298cf18591422c81454b560410ccdbef2104b827ec6b751c31f652b66eb0001846ce71defa15fcaf81310d29e07eea3208139be4eb164039f5e8ee4431732cf09e31c118f885d00ef0609233cc9bf51662136c522ec68a47d22f42593b189db1f84aa8f772256b926c6e267288d9ee5be49770530ee731a5bf4f98e6eb7c9db48f083c1e507946d4809b66dff8cf3c284cfb938cb88f0d1bbd128879c817e59e40d02d4c63194dfcc33ffba31183f82cdf7ccb903dd699a359c198d37f918f01e38af4761715bf195c23db7659df54c6286614b9fd9c17d04b095b8bd2309277171a66eecb56bba35c70f93e91e389da7f01b23a49bb8259af4952a7cd5d9c338164c616648a5cc73307e8b034598a2827e633593d01c87d5f3a06dfe5424ef56330eab645502e59723f28c1a56787218e32458a55e13dc2e932485a43f4c2827ac324cd4c68810a233c7ac1659d2ad8d8b9e115b5d8586514720a95f03d036c82016bc584fecd00dbaccaf37fca941306a30d593180d8a9e1ce8a43df951f13037fa0d7c9f27abbe27ac7db6eb871af1c5475791ed2a150ace0a2cf06b85c966d19f1bc37827ad96a60b55be67c034e93265bee69724c2007a6c0c620958df48f04545ab24c22146ba39629dc330a34c194d805502b5c70a9b5376da9423885526219b91705c211c9ce4b041cea42ec201352ed06de499154ac94e40e6cc4dc163a1ac4c7f64130677308ff78f106f3dc12bbdfa3c783481b218af5a2388d0a97de664f31e625bea75a776db21b8cd94281bf0cc6b109d9d30d8e922423cd1275aa6bc7500cb8e65b7a2da2a62cd9e300820bff88264e3664108192a2e45cda59a08697cf567f45584151369a98854be2b770d1486e06c99d90e811cc6611691873751d5376270026dec7266b32a459ffe0d227fa6534448f48e8b0b020d725689346aaedb6e2b8da8021e904757a9505a87334639e151d443b2f66c7b56e6e1c8baafb2f18a641b34ac88d6e15f96bd83b20e37871bb96dd834c8faf7424f17015f496abc61ffb28a59dbb495e8a2c84fbc85a36bd8d39982b20b9840a032c9f98e088c9ceb1f378188e484da609ca214864d39791504d439ab7ba6f33f941a96ffa93696c71f253d72cc02e51b95e998cc54f0374362d9b8d826a8a5609a0aef2c127dfb006de33e5b3f94fc972a1bb7a3d3d6a5cceaed21e5c51dbbfdf9609dbb743ac58ecc5767a3137d5ff580d3b584570e7bf70de84e45c3b5c0fc844c5c442f2bad19265cc77278c3bd6402224bb4c4e8760c51e55d5f0ae06d14f08ee1e552248b30da7d895c91a7f9d2bd8180344809201ecc0f9a47d4ea122203c6590a1076191258326493a4a5a08846734510dfd8401a04cd3155d80451b88580aec6eef3208f1ccdccb244c94a6df9c468eb28c2d9ae62b90f9535f03681cc98dc54c0506d49305da870167b3f2d876793478a1e9b74e603491a49520d64ab3327faa292a30132afcedf046c88369c20653a190720ff3c993359c99937ad7fe439267441fd3cd79881862de7aa758bf2ee1df59bf4a76be174b01d26a98f42a7017409bee77084c10f894aa922dbb1c384bb2bf912897026dbff8a259f74e99a741f200a2dc26e71964a4b70850814f28204d27d7f857ee55c07f911d5ce06ad675928c9896b01f4d2c3bc60a33040c9293a3b4789387d8867e0361b3ddf2c481d33c98277d33a5018964ec1eb6023383df2164ebf9188a25668770a4306560e92f00b10d9086d47228cdd53052b4189c6ac3b405249ba46f00c47ba92f84dafaddd288e8d1005b37d385acc80d68f82bb3842c6678300404df75ea604a8406467c66d5b1051f3ca0351231c3807401638992625c49243b1a4feaac14877c41c846883e319709640e1acd1f06864c2b53b1c09900ee5780c4a892aed36c30190c82db61ec9ac19a63e2706198980e6997d8db884e0f8b6681231c807b37c1538bf4ffa1941aca98e22c256c7970ad4525341330108af1e30a1c489f8e31f6695b14626636339c21ae6efe3463a599068d01b21c0a68fa9650c16ec4946b89518304d86c31869ec518661d23f1abae81d8b7fe61fe0d83097683204a5842c8c01e993fb46182719dde483cb576d9bc5945e433299f69365c8421130e9702ca17c9580e07314d75652ddec0f817a04b88777dab0648421c74343aff248cea629938c2d872a649ff4ab694180f34b9a9a8af924433312b11dd0af2b71bf8cf12dc3259bef0c010be44695088c14421daef09c36d963a9bb8cf53861466db08c36ea6e949a0f847ca332c2d069e83e165758411b0b44490758d8a4d741703a1455cc0d7e1e84a891f70bb18237106f215613882cce88b75cf521e55f977b1910cd615f4762c0b9d23a083cd1a394f030a2721b25c4264d61638018a7ea6a66a11e22034a328d980c58221e5090708305887a7a655a67081fc41c648807147bc774d5c3c5c7a0f3cc126da3d369793580e65e050828f63ec61a91f60c73c66376b2e93e66d100c9bc5d0eea87f105ddc084307e1a97d03a4e1f28bb2184a4f3ab33ef8dcc1ea0945c999c4e413997930e0b6bb6e8b716ed4e7fad303abf104b997a8d37fa395320e1406cb030b39d1b2881754e6507649c06f5fc6ae71a6208170c3987c8531a0bd322861e2ac2b15fb2b50c5f730a83257d0732bbd467c727482e780ad874da414175452fd26c37c9b8565965f119133a938c8f2359596318c49052c2f3e83c022491c639d5201b4a56ebbda048496d599a3adf8865260e4cf2966230b380dde7ab626d4380a49a023b9bb1c80922e2618498154853613829fe46f92e1c32cf98780e2a130d8a264d314aafb9e1e81a268e508c432701c196cfa398c7d8021a13b2c03b4d5df5a4ee4b10b600e33c605a917d8c49e6fff7caaf4f7c9b1ec38a1b8a9a2368fbac186b79c517e0d28ecf8360811107ccef26096edd45308d491e502d7ee78b55c699e0a8166139942e52625b1af5cd30e496b12470a04ceb142b1a1c82962863bc040d64a73e031cf1b5d563350388a9004f6e03128c3c6236492297966668a092ccfa91ea16a79101ace0767015a6558ee8675733ac9607f02f0d4be7b8612ee5d32ccd5c71f21628ed86f6e33e9d441a2d0b7231b573cc546751fa2ccb4e2e726da4c3ff483a570b106e5ce22e0b5bcc8f85393063dcb3b686b42c7ce3c4a086632fd9898690232e2076107c0ef7da4f924ea22c98afab8083468f1bc3f80558940d8c316467c3718a01988908f639ec3c882929193e49fe048731d3848147694744daed58d91a249b18bb8f258624ac78175eb766f152d129ee44f91131c9fbc51fd17cc38664c3e03a2474478d660ba0cd5aefc8539aac91b3c12e096831b7e837421f34546ce980c8a169941fc281aa36f74c6317a9236577c87ee1b362ed1ae3e021eabf8cdc5fa3fa9330059833e992518ec3675d8319d1c67df24c211e40643fe098b0f4ee426e8ca2efe73424d4165798a6b617897a4fa0e0c724bc04c4ae23fa574cc9a50093c87e86da45813242d05348e567a8fb9f813536d0a6dae2387dba309802e0abb3ec80ab39d52432a1b9d7d24fda85635fec868933c0174726343feb631ecf03c457bc5331ac3ce263ebd018ca1635533f4508262f3923e8af8e49772c7d8941ef3473e510251ee2ae609848973d571973de58432c0405d947c883d4e8d33e51daec07712f65a44718a218c95eebdfa825982d4c26cb5313028c06df12a2fba98d521c72e59a5bc02b37e1fa84d91c6dcb06a99f806d1e718b2b9f43430f4184bdc776c10b404300fe49f2d919e266ba8e349be2472061ba026f48f02f3182aa8d9f0ed23450d0c62c8601177924c80a04c2ef3ccc69c5a009ab52d0ad152319d15c83659193256d92669b6a020c828650a704918c41f6047173744a9cdce31b0f48810ecb3c2b8d0c281e6c2019284cbecd3a8d94eb925e6317f3147a0e111e60168cafdc87f54e76d107653a7bf519a6ccd6d15ac2c6adae751bb8eec26e83d87f88f265a1ba4057a64093a66eae654100a31f07d08c020c62a217d698689a762030f5cb290b98ea2fb11e58da6c151c1245b32999756e70e34e21a2498fa1bdd2188501245ebb06485c54431ec401def53a824d16740ef1ee3829296a806623620792b194590143898fb517517ddea4550e0816385b0c63c88202beb2bc21be516bba6c90698d220b2cadae5136019eb249ca300ce6338d11fc16ea3396ae77c18e59e30c139230c71994ecf18299d1aa35b3480b65b48fc86e23369ab05fd1e65dd16218514201bd32e81d118d6065194fea333375668e26ac6e1f142d69f84793ef0951dc4ce03551b871fd224ddd85f28c85041500980ef975e01903906e234c4715038f8c0038a6fb9a9002c4bb211e6beaeb4e3d4024f871506a32080fb126327e85d1831cb3c329996ca1ef6e195c372613674e711953dc5c7128c0b069c16e9b903105ff678d6d3150ef36adb36808b9404431b65bb7bc028001da3d01242683aa86c4236af97382d9040ae5e13f5132d720ec46f186109c35cb2a4594c0e0cf7aef306a8967e62a0f907986479730dd14decb843c1a534502851759c6c0d0101a20b9b599252e4a80f358da6b87798d9c09c260cb1035d8a9173232adcc46d37b068193a8783ee36b3b5ebdca8d2a21ac3c0ac28432c31417a8ee9805b54cc2d401212076d91e4816708d38fc1351709153c583569f0b71cff9fea137011984a1eeffb19d22ea0771ee1da4f992663c62bc918f58f326721834ebd8a2413d8cfb663e712fb8d382ad92f0d550dfeb92211daaef1888414518b782660a20253936471d27ffa8145920637bbda12901cb2f70b307eefc46261bd184db242f7294c5d464083cd52851ae76c604998e2acaef103ff595412339c690b05a09b37022e82801310a20b087b97ed7f147be1d847cb816c3d5694f5a57f5b2772849b6434a054741744a09c6dde54613dce0058872cb3248fbfb8c38aed99f20e90718050fe418c11d35289942ec1e905cbf325cc23c15ba778f4061c13545f1c8cfd01739c3e8ac06ca29b830c835683c310e8fce6cd0124bd020c58946789185f8d741737c788b7423b2b1c56058acb73038946d0a4b3e85b8cdc822e38641ba75e845e129a96d0debb2e41a251716479d62d909871cda4e03dee8655a70f92989da75423833bde3156945264c2fb3036837d184ecbfcf26db21def42468e3688031419a1121fb04fb584515cbfe8c9aed3115f2c7fbec52621c3ffe9ec9173fbda181ca13e143a45844f2438df8ac2c5da832e33004e22caefc3f5861d557c783e90c2621163130bce217c1281bbfd592e544d860056b24dd36177b30840d100d9724eb3f20e199133fbeeba7f1de154154d90a208b3df5977195f94ece1900ab03586ba6c5a9333f3ae149e01419b74cd5c86c109bc5944fd27381b3f8a97a274c51cd58ae30ac083cf4c0443039d52f86f809a773c359e58f705f1c8988a3e517131496626da708e1995d0dbd709001a6a363ab71be04c18ce17e5ccc5d96d404c43b0ac42993401be85bf3741d601058e84758db842d1428a8d1578b24c41c220b86b24ad44415db78ae8def840c4c986aa5290249f3d94a864a783d5095c34c6f441bdade7967daba0ae1cb6a0192e6ceda4760f644908bebd18660a25a72a7b1a9142287c64fb1663c5bfc62c72a39bead00a8f8927953d2021855177303f7c71269b510758d53a6a94d7eb3f7414b34099b244ebd038c85c61f1ff576146e878329b1d08cb266ac4d6090737ee96829a0a87c51e5e1cea4faf9103d9bdc6dcf3c8134e40735e79625df205693fc36513f00f10e0595b5b83c36c8e36edb218c3fc267c91ed5ba432218a76bee4ad2a31a91c128c810938671004261b3bb01683bd6ae0e1870cf453abe07185782665df1192a9827597e9aa6f91bcd34e8d1e2194c53ee11f86c890ccd412bc5492682642040cf249c0751f0194cc7276d20a1c0f06eb11bb8e18e2d4a3f119857819b6b412b85502048a71aade92cf0137a0408d8229c441bb43f9be016f1e545aae464b98204a4ec5f1f6cb386680a6148925147b0e11c7026329f51728751e9062bfe266313c7ec08172187000156c5364e0b42e4a5d334b1e9c5d8f02939fa45c1364fdae6d513c59862eedccc4c830449ab0a59caae8f40bea8c15641778a1472702b0e65e208e726a748b39b9a6674778470015043df7004bd02c2d3ca1cd1ecc806347124b0c692449aa69eda0af6de661d0891c3a2292b6f4280661b12e590f942f30e40e7a6e24441efdd3548039599b7b4eb7477ab7ab82158c7c2ef13180f58260c1032f48b20639e508f00048025cf25415443ba1fa56cc5bd94d39ba588c6806a36ccb287107ed167ba50dd33759176a7bba2668b2809b63c8f48f640186bd9e681ca9356cfdc67ba31d90874f02a72c903df0fe714945791dd7deea9bcb30c0e64b1308f3dc83a9b7a2b6c9aee71c90d05d871ec887f88197ad58224d03b25dcb571783dc60b860d2287a44598690d5093986d9c37a4b90208e3463953b2093c343d0a881f8b680bd1603b46eaae48291010c51c4c0b3a9fdd005f89366d1410ca7f2e2db9a694a2c65721a046c67debf3d8543386038b69124d82258a3753e8f1c2ce023dd41dfb098869ff2b08465485b099698e26db32277d8c4c5ca7a89b8772063842c920849792ab314ac7530e4146e9cc1bf38e38b057095b93d71466dc058622dfe4329294b520f399979d04e15af9d5417276e7c500fdabcdcf22604982ea7f82054bbc1d860cdf213e01dace81277ab9b042672645e20dc23ae32ab5111967cc61423994c8ab6439e3badf4c7d8450b716fe0d69d391c0b5dfe51e6f1a99343f377bb9aac0abec95caf1619c2e50322a8cc26ee26ef4b5bcc6404ddfdda0d8b22f1d7297e19c43554549f5dad90a373c336ff07739763033da70ccd6f3d718641f8d0289250d930ebf4d2c127c22e27668ac8e966172ec53e6f8f5c1680334dc1dac182914ddbc2e0937810771fa92411591db9d4ec4196369ff88a3974275dff64a269e3dda0d4164b333ae7d860ec7a7c3ce1f629c906079616741e24523a0cf14e405c08490247cdb2289196f8926fe69b6208f4243741b2cb1c6ce61bd258e200ff0614b994086b827993b5491e244d512fc90a0ed326688d71c54eb7671100c811ff0c42e85da45c3590819b9cc60963ae519f86af1e168588ad44b3cf698968cef07765f9a5d0736925aa4c49996473bd77b17a6e23778ffba55bca14fabf51e83ee61a51aab91e587862032c8007e916c412cbccfe67ddf56acde24e44cdaa9b267662bc163d8f3c658edf8142ccf64dd5ea71b85ac1f733284fe6439270138be40d5bac5da0bebccd19db2f10872dcab563b6e50f846789764f395660b78a704d9ce0cfbcdbaaf98642e159f25dcbdb3a893e489b3c6891c7ed38414d37b413254a8dc16db6107d92204ce0013fca161138a9238df98b32e189e13a20d70375fccbcc3d4247988e20afb32358b70e3ade7cfb99e0da4269ae23453903cd616197231eb6e019028864a6344133cb4cf5ee087699b20d050382a1b413c8485f7c29cc58764604351ea11e65862a2fb0c0c062160b987cf928200553dc8a3065cde184050919323020840e5ecfd7b815cc0c47dea00c9236a8e627d5d6446a0f2016b9268d89fe9a6da9b0b86d419249c4242818b619b2cd12460419093a4b52eeef353303c61e6f0681764cddf631ca34c8eb2b41ac22a41c9c30d73eab8c68f231c1b0301fdb73b6396510cb34caa7d24835e4c515400d320f77820733d64f30e9463a2375c50d1dfcc1202c12aa4d50f22df71eb31191d89ae0deb7179b24ec91a26c5dbfcc3a24e709236193e51c33081893ce9666f925e09630e4d5014c3b96c20be42129aceef12d7f70470dc04a2f954cda054afb1a555e25dd11e712a3aaa56cce1dac2ec504d42e32cef9cfef711fa504403c9a2d995cc21771663bf83f9e407a567e5b0a2fbf3c70c32d6c7e67a9b8508c6fce211b6cdd10ef1573cf8ec54c71e25191c883b4fdcb18d3ff1784d392ccdd4e65a349bb8fdaebe76558064f867c8d2e425d32f51b5115e588d47ac0793956fdff4cf3136c6a8cdd47b37dd9fac1bbe689b6c89aa335ad3e6861068b67a78e1d8168e9672b57f845c68a115a3ae63c45f13c4cd154d9a030a33b0cd460d63749c28cc19b948b3fc364d3e4f216fd44c03e4ea856b0ee460dbb6688e481162d54cc70923f001ec4825f230e81a119e7e69be292405143c0df44006326e96b2c1a08c155409f13049dae5e9330d54a9700d168d991cdeda9c1b5f0e6fafe85391b18af107c8539c1c2e280632615961913afcf6ade259d25d11b26d0e8206b225de81ce983be76947cf467801a713f16c73e239309a4dfa1e7e34b1014cc6a71161605ad8b709be89b696d621a2b557847b4cb7c3c86d4f43ecd2da0a2fff7ee365cb9a50c6f872a5b40bbb3718790ffc0c31841e3d9f9cf469e504e5d3c53660cf83bd4582e68d383db053448a222c19ae789bfa558b6ddbebe578537d8285404b6602af8c30b1a0551cf588efe677ef9181c081e3203b81a89ba0b08b612e3bb00625b2fbc93e61b2350ee882aa5381bbdde847235c2b3ee308156bcf129addce30007ca802c9642e7794042f0ce9f893c63caa48936d2faaf5dd9f719e2cba0a710ed0c4b8e1b600bb0ac88a6065166382235c48e354b1b29be06c4b9ffed53c50d1429519dea59422e8bf0dfee31bad077c58a29fd7a3467ff663b97c4d1251445adfed3e3ef0138df685d8f1356a1e33a180718e5367a8e024f3fc69e716dc5635c976831a57486623e45885f96f87638601dc7e45f3508649aa6eb26f27e918ebcd6cc59db75f78028873def416b5d720bb84bf27717238326ac60197464c20a16ec34f3984def64a104912a443489235fac24c0a6e8c3d0c81904df39388d5e2a7c55e771175e8a5e2890fb29854d01bb8390bbe570d34f4904d942827112b4ed85e0d6629b28d79c510629c518d2fc77f9346f8ecd3556179adb8ffcfda5fb80d57b202e8980fcc6b641e964a8d2b4c87851f54c2aec96a5188f865f76b04300ff186653bd271d3b1c40969c1986640b324dcd1aca1b63041d448da2cdf327584af0cc53fec030ac4db811e79d05dbef5107c2904ac5ec65cf9d090f1ca8ba450607f4e68e7195616b380b70138d3e09117341c504d28aa344a8d59d67e03fd0fef0c62fe72e2b10e8c36a6ff0988c612f2a973958c76c62926d0f10e08cb0661cb0ad295b44938823a92cc194130d55e74db644d9deb6e2042c82174ea85e5f214c95cf0a71643db1ec46be71cbcb268452863003f5b984a861541899df622e2148b7882d9d76164ea1c2176ad93c460a160f99e5984b4e75135403131988640310ba5ef4e651ea43b08e6e221e3a8ec55f63602d0b20904e34d39e3cc4bcea9c22de9844cf22c499b64a8c6e79231469531b62b3f59d104ff0737589120972b5f2d9ef11d9558a343a98b1a0f696e07710dccea07c9060cf015c3087ca89f00c8772e9ac2c462c3153369c880e20ee9c61df9fe6161ae332f662d36299bc3d5582514d3f89b5e54e1d41aa6dc45a16003b9a7a680e8f1a241792768d7b81097900813772ba24c5dc74c0112e9db9409d075899207c1ba8abdc1c2ea579193416a0e42b592e65c3f4e87790c20ba20875f5bb12de53c63cd7674b9287b3eda29aadc6ae360dd547d5fdcfe19361dedb547912e95b6764cca0b82f39634b686b92de9e3fc54db149b53fc3f248bd7a407eb2e192937e8bdd5529dc5e403dfbb0628398e5da5085788ac8e05e6c9b0814de3c7101ea9007679f8b36b8f26baa0e8bdb32887e0714f3df702ed2d5922980356be379b999fba734741c630cc66a3093bc729cced85ef39cb83ec1b38419857c0795553338c9e26074ad8fcbe45cc1c35ac2ae9dd430e3aee4ea676e353c16af1cc593bd879c1c9b827d41239f5b361dcd9771c5d62537d0b559e2dc706718e0b8f0e519b77acb085e0331244cf746032cacfb5e4c5dc8918215c950237219c29503cc57a6730550690870cfb84695a2245a7bcc99558ae713898c6ef6276689f9cf28f20699907d0414009d19c9f4aac852668c1726ceb405072131b4436a53c05052609b3a80eb1a30a7f449081c460f76dbb18c8aeaad1d9bb8c784630211b58116f1c04c1d6ab01127388bf88db041d97a33f1da44b1ea6d109f58cf20f8de56c7a868d5339b9bcb1241141bb2f0437ca3c9887e045ed11298acae8e3ea5347b21fb454d2012f98b94ef3cc38665e121a9cca2d81d6618b271aa7e64b1c030adb064ca60a8d2476d7966487891f67e4dc52c25f309cabc31350081dbc7457b61b41a8a17fafcb94ae78f3fcf2953efde04fce73169fa7be972491ca3de5fd417fd1c4fa7240bc8084418e62e6b4bdc820471fbe02208facfcd3896f0de0632bf2b4bfb8c0ff76449bd6d8e6e66bc9a0d5047a836288d63e277ba2481827d4da969b957d802a9f9939ad9a7629122c36cf140f2b2a9e907717ea41e92220c44ca89e91654c803d39109d304f41ce1c3bda59a2a8fa803ac5851e213fe318e6c9542660f13cdb6e21b213da88226e47027111dc34846801302d20f80e98ee1e6044c0e352189b36ed9291db58c5ec1f325b1145c04913e032098625ef621b40fb8838161233a7f426d325f819499a6784390a93f004ac76e1d26666cef3d299e6ce42559b37e006034cb2362eeaa1f0153a08b3cb987754850b08fb6ee007804c99a28e384cd043167fe53f536dbede201571a45cf1e8dbf310140c44678ff1370970af664b52a07c0c7c11183b441d86c3754fd4e7c426e48fd158fa0f7b8200a01f230916e89bc8ede8b67e11007c0cb40ee032c4212b80d6489d8a84c37f3d7b964c1e617793629a938290a550d1be6fc0d2db3834ede8de1d3f469ac701e243b6a203ff47328bc6944f63e31092a3c00a047138056a65c4bafa09bfba09421cba4d9019b4442f4cc984471d18955dd627c3c633ae5494a246e0a897c6a6c6d93541e58664272ab3052126852759f1498afaa757ea0b08a41546fbcc1e666cbd6811071cd1ea7f0898801166896803a933e2c1de04f04b26530a738a7d9877a28c3305981466230ad01b562700250fba8cc7b5cc40910e58726c5009018ac5503871da59dc45732c1b22690eb8f5d87acf2b0e9857e0fa1282ff066e2188d0e4746fb76c68a92c6d72bd25a0e3a26e69081cae52b26ef8c6f8a7e0a56139da147a93e1688842c827cb9bba94242255c33b07bcf1c79f4811278418b339d39ec527114112706e22d81c55b30dd51cedbe0691d5f3c110841ac5aed0507aa331fc9a0c8a00c136bccc918308384c13f235b96549b22d4136786438e64db364d9cddd712335833b4e888a4155d13cee26eb2709f06756c61a211b0e864ae994b25528fc5e537c58920665cb5e9f90e4485c2eeda7d0a946a2a2bcf03842ea33a03d1a5882c34e43a057562e718934d1bec547fb1fb836ee60a332191418125b279926ce2ea337335229c299d26645156cde2484abaa21904b34b318de1b1cfd976a5f19ea89f884db13c8e51e5fc308c9ec6583b2391c52e170f32dd2632cf289d0d97483aaf41b3d3eb0f85c2f76510e0ee024ba41f9ed5e36451923da51c44c566c075b54c2d3e3953e0c0a651cc53848eb87fd9a15527765cf56eaa82360bf645709badda34c1311958df7d416440b606e46c70d41ff0dc3a0e6e7286758d55431e33995c6c99f2cc7f064eab716db032dd0bceaf11192ce250e7a29bd101605f25a05460e260863746cc4a895dc2b5368288cf2d4312f10f2fa55fcaa4bc82be052a5b84d94de433f1b80acc5cb8742364c48774c52930c8d966c1a4ee8496108da8039d24da71a66601acd1c62113e75bff9ce2483858b2ab9a7f154a390fa24ed1b11dcd6104dc3b33194bccd1d73e1172ed90bcd3843ce6d4f6e4724a10c724732fe99b986a86b1699bba2f87ba5d6f4a065a4446ba195294c9c3b9d333c098ceb37400790e446e0815ce2dcdcd4168b1541864968a533a8f9604cae0b1099b46f82b47c5c1e8d2e63a82488ce2a443728e1ed33ce2567da28ae86332f1b3043e06631a339d778fbe8b74403ef92493a891b28ec16336b156cdc5ae977411c8c274ee095dd3f38c4f486b9800448466eb8e3fcebc54909139966400dfb78158e9e23cb1bb0d113c8b185192d6069ee7761f8cc0438238a309b7666e0e7156f06184ece7f7e0993889ae23171360bbc07567cb16d5d4cf0011a2ccb78e174333d32898d0c7ed027c8c8a737ba20ed12160b826c197fa4c1aa368b465cc45a860db888946fd8dcb4fdcdd6c12a4195a948ec71d403cf5880f433833aed3eeded71a1985d880a46a0354754564a01a163df7445e5719910ec1dd534113639cbba75cf7275827ad17bf8b0635d42d209be14ce3e70121b70daf9cf436750f4867faabc6798bd8a6a52093143c3e399b3f3046b5e6d10646adbec0c40e45f3b0da4ca35e313b8d418db2243983e4d2ff75c13d2bc667d67c2014d7d5d0e7d2695f16f32e749cb2516c7858aeb858829537acf32caa464a62c6a83aad4886fe9921f98891aba0ab4b170b14e6fd23923800e2c79aa2d64f7301b1d4f805bf49705886f66df7d8cc418e8280665bf52d804e22fafa2f8f20d39953fa3f1698334e0ba64c860cdad730c8dc7b4b100bb9c649b6473388eb297001f40a403826c63d88b4c214b6a4635919505a233b91377694f14ab78744fe34eb1aafe191c5cc34e858434619cac10138db96700d293adcd8ac3a3209582100fe9e83e0564101e363b1d849c06d9daf93837a1281fca298c0ae603ee853152508107e0c1a4d7c5227c1da04d6af3027d1964db186e33a44c59df4c16a86e58a84fb02bcd90dd22900f5ba325e98e22b6a86448a4c796e8bc4794f8db134d001d842e1b689bd4f0df25214a104824b6be68b833d422f5c269967c304db5c378c11e6d826288b104cda005dcbf1010fe039ba4280432fc08e154eb9508a21fdb0c29a42983372e84ba62d4178f19174158a219d3ad60b30230b57480915e1683e6e6db878f330b9921ac226189736d5b21cdda0e36d10243f3214bbd2eddb8c75d67db83cf3a151916a8f64136ebfd228d5c22f85b187cad2a658c32aa017493c21e20ef066b2b48d2974bc31bc9bfad70a5e22858b195906ca340eb6450473f61c0e8df27e2092359092194fb1924a018e6f5764129db4842ed6dd1fa5d8376d36867def95cc2a52e9aca128d3e019787587fc089508fe183fca733bbde842c8a784b92c4cf7166b95212db064edab4c15b16670531dd6286ced134dba63d98d658243c491423ea721d8de52499b2b16615dd5db43b88e31e6be55e669eea58ed9275c19004d7d813402917deb920b02f997966e153648c21dc9e494e19b28cc1ce87b8bf978f628b7b6bc81ecbd09b80738bbc6a25759d189aff0117678c88940cd03a31a81edbca10c4bd2ecd37470ddaa25c85c904025403d468513188d545e27f10858314d888f307a7cdfa26461b848c03cd2246783b0e792769a2c17708326d69202f836e4daae2699a21c92e622e14ec41e2682941718798775a2883bc8b99371798258e58c6e0be9a9c2d6acb386d5043eeb076981b818e529191567aded3766b714c2212046886509140e6ae74061a66c6ba68134296849b60d7ece7b1a40698c5927f9cf17750311e5abab00c1d3c1015768d81444ae5ef83223af504c75566e1d205b03ae09f174c3116313f248e1b2cdd063e0363c78dae837a0ed9c668505224883dadcb004118cfacbcae4a89375381a80f2672cb26c7aac52a3905e049386277722c3d530076e6b19f8c70047c9970cf823142009a86296494c70377bc8a38a6f89414e5ecca2a4302b951342310dcfb925df670d89abdd9ba4731900ccba76281baf99db8ce5b6b9e73c47f962e6bb888c17e558163e8d87749b22d223706013308960cfe9bb59f1755c53ee5bd348f0c0854d155da8467a6b93299154dc0664db20fde5938649a6c1771f712aa1cd9f24d0d463cc22c6500f6eb7a094ba590719368dbc5b64685e06936daf0c39eb8ad5ad312f3a74980cc9afd22c2a8cfb03be009b5c9554265078668a85854c165059188116ab527b5a13a7d739301cc8dc2439243d936a175d2623a00d9a2f0095aa7856ba733b29ed08fd6ce68ed9226b966667d48cfdba50637175507fee012299c992c9524d7358588bbe701b73cb99374609060de54c00c057e1994b8c1e10d781e283d8130fb6f24000f6e3378ab2461e549379b5458bf9cb2a70ab18a32c80605212556af271c9e00d823f133c131c804fcdba08b896868b346489258c8a23ceebc41294376ce67dc93d76c63c8a2c3d80852f6fb38d9121c9c312639b444ef3647109f4a3600c9bac4c8a65e75e3ccd984dc2f35d1dda94e20ec8ab2cc112d2463b64cc536e9681a9b1e65af0751173d356db1c8fd30e0b13a1510cad03107e108094201f7cc7146d9258082449d3be61bf64cda84bea0d4ef936c7bbcea54911c09530b8a8380b2a9e69be26c3827103d277ae0de49a628112d1fc53ec5b827916a986ad54d07ea551bdee25351fe08484d924533d47b28520dc9ba711050637869cdb94dac2f6559c83af556c1b148e3e17a5e70440504fdc1523e782e6862648b96b88413e188a0601b402d0ecaf193281e937c5f71cbb9e3e9eb1638f01fd6ed73e636178e7b26b561ba85e6e8b374b1112149dc2416309e14f21f910b78d143c336128c0ee06e146d30679474c037e151499ae7a6dc7226b08569b00f326a0bc1a46e8bb9ddc6ef8c302c3cf65f13816b132cbfd4704f8c4e9a6031ade33cfb9ef88235fc4b01a3fc479b5acd27e9a299fb2c878c2e86e7dddf05963105502b48a177f3771c78ac0d1512fdb8b1cb80e9ddd9f620677040da1982a6718db4c6716728377e3b93b051b3693f81115cb3a61bc64c86432cd0e593e657c530c95c95e6502978c0927d890a43d22c86d8669839a41cc24f87140bf4a35af439c1ef25fc82522c1bb06130559f55caa88b4798a2ecb08c03e41988b5658ef8613671647876cb32f334c76282734eb12ef9d074550331ccdeec93738a9c8a870a3e6d2484cdeac3b57e045d226fc7851c54b7451031bbc2b6b663063cdc8cc1546da78cb86f80f5a308ac340e8f811d53c4eb1096822c34e49ea21ada8d8978dbc90f23cb58e6a13463139bdf9a6a589195dcefe1f975868507115d17ce3d7e9d5a40395e9dd927f198641c11cf4f7d634be0bf316740b6a1c19d26ce24e3a4c83cdcb6303ba41f87b466d7f0e011f083b3bd6dd15450ee183d3fe32f359035e41b23d3bf9b0b5ff2e5031631cf5c799424adaace02f20d591460f8cce932319fbb4146176719af745c6455dad48c0a6343b1dfc8cbc554242fe8d8e0b7a363b813058c682070c44cc2ee2dc111849aacc36219bc3754be6653830d0b44e03e01e3c894ec107fa192405ef70d434ecb86ba2585514c3e4151b3003c575c02fe8147087996f5831c689a13e692610c0ade0c517459122ecfd2b5cd220c5da849371c08ccbccc972d9321e98e806b0875cf51aa543b1b94d802f05712c45f2ca506153b2bdeba126ef334d62e7bd7382e6a542a4b961be08ee4ec32d130b0de174c28d20481ec79e9f3598ccbef10b11a31a83c546699f700c1a50a59328e7a042fbf2418dadecf246f4999dce560d08eb229177e8b724fe3c6417d14a99ec5a047d74c1d4c98c04cd22a2b8bd4e15a01ba80cfd2bbc5d91018dbb7edb584519028f10942abf0a253366b8afe33926a5d4f50bcd8659c1c4f819f5bca377db11dc282a95ebd264a2c4ed0276ac5802c767e03ded1ac0eb6b79e807026a06e11015b00543f7b5830b2c2711ea1d09ecd1e375916268d46c417ae9cc3966022652a2014c6146b3902adc3b635557711b1ac801260402ca5fe2e0a9f04c47ac7bd8b9c8380fe1926794cda42bb162589d4c2e01877b5a9d5b6933e32bd5ad03dbbc131b6dad0c164faf2c98424b134244ca06f0bfa18d88fa5863a7928185d8ee3ec45a03ac2da10c15f95d6719d36b9e05d866c075f9e8459be00d92f700820cbf0a46f0140285d2dc320c54149935b28574c61db6aa9a1c2aada9ba0f3a1614b5af32af6dcca57dba78fe43029c372c39b48135662cd96ef196e9ebf17a95b67f106419f3eff0e33e628b694a16a1f62dcd4820ce9047691fbbe5063359fa3093c42d2d778ab25ce0751de89010d1da523f71ec3670268336bc86fa134b39cc0ce247a374f84f8a5890c01316ebbb802c18709432ee83040c93d5a40e7df9dc165d4c713bbb4f5963b61b91482e124111b00618c40db4df09b51973479433f3adc027802a7240f66c5231077322b839142299166e34e7752bac10f71dfae21f21c8d1de34f89860dd32cbbfb7a49d261c92a5318ddecceee779534c4c724b5d7945f9e7cb365ac612207a33720ae17487563a3b38c3b06aeb1dd104e2d64bb2a591ad39b3b3793905c4162d77b3bb5fa26dd0fe0dc94c1bb6309858eac0c76f51152ce3844c2313faba5cf49277bd3962a8e7469396072c6db35858d9f166450b7a998fc0d203632aeeefcb736b82621de54c11b1a0a0f588810349c62cf0244f8f338bdbee32826ba89c8cb18a60d864cdce713ac9de08f1d23bd26ec45d641e4005995949d836697154888edc6b7e6aee8467a46b9188990fd9e453f01660a72f913634da003771437ed08267de312aa9d12796fe0d1f7b60750ce5ae0d5aecdbd79398da036038a5398429877e009222643070abf26f0812e922b27fd09f9cd712709f120b86349351d50af6e63306f7c1acfe04fdc23876e9f005480eefdf2e2cf6412a4ff62a12a40c588c9d7a7e13a119dad7eb287c871fce857960dc04c0a547bcd998d2518365ddb5481a7272109204a54c6f05d52755caf8a67b83e48c4745fc76ee7b5721156f5d387a14276699ae5d1ae75da6c60fd333d63085696e4e1c57007e0ddcc6bdd3d872a982a3d079046c680521bf1bf667a1cd2390fba49270c638ca5530814d8354aa8a8d1ddb609c110488254cf89274ce666f7a2146dd2351291950478171e45b7d134bc1e7b6756952da6679611fbcdc32738e714830fc7271fe23fe85b5aa93a623a644a1e6fccab88396ac4f4f438411fcbbd10900e834c950648e58b431310f011a1f9c06b364fa095cff9513459ae6c66910f19a46faa243fc53c8c5c9ec18a335978b2f89a457fea8e0b0b778386f18c695da03004f00e593048a8531f7d66254ba2f22ed134314d7dae1c605c1daa8b61063e0b60cd84c70fd9991c58a65bb81489a5c0463fd49103c599029e13d6deca6e637262c85c66d2909c881c405c97020128e85f204617370c088712e34403a0256b3a91c0e0853d3219c2045c610b661afad76ce65aa10c14b42429a319101c50fa80250ebc0cfad35269ddb10d372a0f5b845c1890e09b2a99716d71f7140dd086b1560d823614966170b1a1922d452e8b2e5554e68053bf0fc14ae5261a3bc8a54a5a4bad59f63ca1f6283e556f4835e41c2b8e3aa9ee4fc8053a75061bf168310cc12553b61650f6ac2d8aba89996075fc907d4a325a9227a3bc221f74433fc3997e87e436806758773a33d58268e8b342ca3a6f74f02881c22c121dc1c8359d906b8a2e69b8d5dc53074d102a9c17820b9d348c027145eaaeb189efc3ba692f0a808cf2e9b5e5386adb7fad3cce22dc13a5db2c819c7ae697138f816202b10d40cebf3e036ed19bec1f268005a2e13f13689de009efc33df9af158a68633aed1e5847ceb6df00058e77c3aded0871b7f467d70f9b51e3321d51908a90611ae19a162a465d5b218bfd7ccf516429e8ec5218a239d6998c5d182525491055f30229b1cf018e6d7d9a19cf0acbdd126599c2bc7863458a0c370f6881fe60871c0539a678937e406698791530cb1164b124da1dea2c291e82b683d7881808b823d1531215796694a7b892348899800b5d471c04d68a421e59c36ee524e34e1a536f23109fef86a2c7f235317da4ecc660946905d6188853a59f52e77db13505d9641c30c3b99aa158718cdb9469ff03541b3ac868639340133d140ea3275bc84ae9040baacb5eea22437857bc9bb36cf325df15afce1811888bc42ab2377500766a2e41b847cde716163f899d40cc9b0672dbe19d1078413d1acdb87d60132da1ce54f6d0697d045c2ecb5119c853aa99e733183cf406db3541660b9c7aef89d00d5a6c33e50af547cde596e9ca101443a250991281a928e7ae710ec82579934a981fb1db563ec34c691ee4e71f2cc91efed8761d90a068e30f49106ef2b2264713089005e350c0e1d5466a12409db1cf4c2a761b3a0cf6abb3f391e0a94ef514f74c938478bbcc41972ca8066b01b255b8ee0f69e714d40d0b1438b9ecf9c921413262ca44932e922c1501af056c70813146b107d8aa9c896a664d03b8d31f437a38816a354db7485bd7b96a487c0b57dda67bf73673cc18bfdd66ebe2480dafd660baa4d998c30934f598d2617819eb1b3e664a66f9594f08c8440dfe8c630e26797f7192be542e4389c8e47863dc137c35f385825ebcc510e380220733b74d4303c9bfeacc5e409a91700c1bd598e38a33c42aea7f388f48447d6353314cfc67c5681002ca1ae8b74089995230e276354129d2d658978a490ac7863a64c57bc6f9737816ec588b35779d568c22629fe56707b4adc582e1fb0bc24c308153ba027ce1888020a3d4393a70f41e748c823e3c35c5930b70e3dc6fdba7d079eda12566d84f43990f956286355b7a69c570800094b89c6e506fd4c70405506e0693749896e62f819a5b6454996439933a2bc7a1511aeaafefc2712840b4564b664df4397cbbb621be115347e36d6adc14e2c64e8712858822d13e33a9d68cd137723e71e9e828e29285d2529d5bd1fd04d666abf4011c5c612603997d06ca0b57638846840b48ed60e18d962e1aacc29b09d264d8e08ce0e06c42b6355515dac9960f79ae5709a773fb36cd3ced49f3d311834dd3c7c99605418237a19982d849b1b8da9997827cb397791c36c60e3e1a12cdb236ffd557ccf40c31433bd5eea2f8256f5b43c8e6c328492008d63089150e583eae226b28908f5865174a7a5ec43cf8d5b7aecb6e161b6739ec3a258223de3055e2cb4ac0e38f4a4e802239ee273cdc32d02d1a4e6f97ed5986c1264a2b8868cbc0540e73c1910de205a31bd92cc128a1c212715c617b1c468a25886f4b2590ec9a0b76c734514d40ba90f09605d39cc39e61c350e86ca05d59304a45a22870c541ea40d95add480c07fb47069131d41f08e1ab7eaa002f8b98b3a992c6b282311404e4d77cb6bd3894f0ec17e938cb4fe02352b081da97d8660a30281372f212b0281a8721938be84e55685b4d1f42c5a594269b9cc092c047d9a6c9ba6a48761dfb0631b951c1de269becb33c91a6fca3c732b952167e200705bd22edcc032608cb36de065b4019e05fec882a641c04488531384312cd42a29804384e4afdc32f93848448e2c65edb0044035d3129279832500be35d15c0096306c93073e23567681f28bc4b067d267587aa57b42a20304a46c5e61f578ce3e6a6df3b84e061d73290eecc8495970439b8551c2765151056b0f615b87b48db5867573b107c67ea76f7ba04d9a8e6b51147f3eeeb9762a2dca05c7af658b4d63a34e0d117379212863f192d81784be7f19d6648c1c165b337aa0e702660a7c5548508900df4d640ce16acdf2ed8fc73b633f89781e41e2496e3114320479618c6956d2721e50447da504209e90aa82f76163b5576fc9e24091a6c0eec7f09fec93b425475467db904bb560df91259d6b6cf9d4d081acd12760f98466a8e27c3b074f75565a0366668ee05d117329f066716e2021a8185d839c9a62ca8f42020bd2ade05067cd17c434e5c405c7f06d9839b7da9649bbcec453110a577a28f5798919f41257fea80e59a7aa6f5ba0447826b9f94872302cb932d9b7e4fa96c0cd1704d1e4e6390b95ba854da4160288c78effe0c53f0419aa3c01916c4d5ee483b19d15f04a8360c304bda86cf0ffb2d6d0f0ffa9299059571c031fbb06ec450aea9aa0c9966cba392d7266c6b376098529c0c05ec05a79dc58c23d293eece401df30698203e55027d17a6583a9229983d9bb7c08207abc2bb438b3299c073ee3a7791390f9c1e0a111f30f13724bc22ff4c7906eb738dc21e72b116690d2c4b2f966446a52bfed93705d38934b615ee1218cd36fc7b73b28c896d891e4719cc5bd31df7354109c6e182b72c018369a0e4b70e31c811640a3ceea0174855897dc51453aaa2a23807687202bc51466b6978299c9d9469093a6d0cca67ebb74118c0b84bee6d9271ec27ce117fb488a3ff5b2d1180d56d2b30c95108046df05ca004c207f11a94b93d2d6eb565b839a621d01ec1c0e94e287543d82d5d2b87136930f4b17c17fe9308271ac07ba8c4d582ea4c351c21f413e2140d881ee075b6b11227ecfa58df346dc0a232bb15338cfe1263c613323dbf8cb403341c98384836f69feca35c2a8839a0aca722c07b925f462c77f22111a764d11efea684005db7b4b7adeca3ea11ab2ec3a4749f27a997f8d5843780bac59f1ecec9a77d833085c418a99c459fe323be23c47985a2cbc2c93a695bf10a999247c527138e163c7033413a01e98847387d2c12e5763bf68b882e0887abd796881ce02aeb3319b4264826c8fc8d43ab93e9914c145d435c35b44812145037b747926d09723bf54c264d0721da7e4914c7e023c19ea346a7b238319ea67bcc1b5c0c8b2c143d11449aef7263b61c6107ec26249577c564335e413bca5aef4053366d946a554cf5a5f984b0b35cd9a2514de66d452a1f09ea0731fe09d656e076d6ae6e4486d3a4986e51699db877a5b9e6d127275b5a3e15a62f13bd2544bd81d70e0edc24431a8de999a0de9b669eb29cb1861389b3b90f6ea912b74d3967631d08fc8d08706669575bd58e1a5e1fe61ce9c41743ef69b46a93bbe1304b80baee23944d01bdefbf19abcc2d257ae19ca2ad3757ac90e46cd3685351e70d1d7cf87ecdf5d66c2dd6e8bf2d630a26653de308824c38b16ed8c204855a31b979e51e37573d4e58ad1b7064028980c88528d10a81586266aeb41ad4042361924c8e60cd19db985f3339b3afa22440c3016c932c9c182e5f302abc41b6413448879ce1d418db3c00c4cbd159bbbf6d31f6106c7a9d6d0f700fda73c53042929177e1900057127cd31aca8400f81822f4bf8824d9bdde86682fd9568d98ee1a7506199f30d877209339dc9abbb11584d8f12db32cac9fbefc1055aab2e79de320b5c30cdb66304504f8d8aec6c7228766d3e2328e51abf590e0fc69da89cc2c993a93d29dedea7f5df7644815f00890cc8c88e7b47b19855ba6d36700c15c923d7fec1eadc46f8b9999f44092470f0195286adc3a0d2bf19f6ce502e8c6c3ee0e50489ac9f9ee20b00c3ff428418f7b732589017ccbcc1f08ef66aabee9d71c2ae706c1728080532370a214e15649dbd84061b244fa3d8e1807aea151711e55c466a612b295ac4a4b2df8ff73c80002510073c8a2010a58e44e52848d6805a01706711ac21b59f77e7f2914b04550cd718674c5c74b42f00a77edc5c19a18374c523f79c77b488da66e9250b83b0c154705d93e256427214317d4dacb08a2a0c59f90f0c7095d21a5c631df1140799ac733f02a05c42c463242b86082d1400c15e456202afa8244a702eca7388208fb1ca967736659a86bb63fdc26256620763306e9791f2b578582f457975027695e13e61816438d0724592e198395dc9b10f31145c8f20ebd7364192fccf214d8c7a46560e309ceda8dbe3cf9336ec37e63eb0b4d9bf44c753a9afdf45a1e31d3a4e98bf5a11a755838aaf03d0a94d8196675dfba4cd0f6f7d8f12257342c7b02a51e7626027b2e9008346eabd86588cf8455f7199b47e7f913a91db36234ef845bb28deeacc08031c39c254052493093641b36a587088ec247029d25dc1464e9383a239047c1320e5a9467eadf8965adaccd6066a71895800e95f16947c0d8a367312aaef2a667dd02fe985dc1dae0c9238419b27cf11019689625d95d82c8ed1333bd9346284c3ee766d4218335c0395cc460266a57fc7b86c57327d3c5ab87b323933c57135f3f705241546acb371c8bcedffb32f238951c2a700681c0c99c7a8353f8923d04983465b8f536c65eed1f68c801e2c74b4179ca1535238e85b4444a6872b2d4148f4718f6469925d3470fd59c52391de51cbb405786544bd0bcf8609214702d2a8ca9320f0dcabe7969c46f82582ec7c30976d992c037542e589101c3fef09ffc0c1e175296c29460402e869083c04911b8c188616e8344a9fd8ddcc470805f40efb8049ad58e3e642c42a80944d42181604110cdf2611ec002196300304dbd808cc18cbaf91900c834e62567b91784441f62899ecf47820415a84d866e2e7076f0c1b420ff188c48c7cec26ef92e6c63d42895cd418a2cc5018f04b64d212601eb9520c25179b827e63ec258a3f97d156e13686558642dcf27db084d0428292c434dd12471e280d6d700e43868c820ed4cf8f61bae89a91da6ac6dbebe21c6b206c0855cdbdb157c08473e84f7c3feccb22c291155d3b0e208320ad3b89eab66d1bbe45962a4a38224531ef11d61247660def14b76b2d0462f26fd1c0598aec3f8e0811fe47933a5a30f7d8793bd9d25fd62b2aa29cd0a936f51b71bc392c59f17411004d10a6af6bb129094455b60bd9f99e6025539381ee24db6339e7eed24c3000d6b2f4416b28199e77ca4a3f1b729e916606f51f21eb2673363cc5dd400f27801b7c90cb48fd69180f9a65ca3790b8c3e6cfa287539c941ae53505b1fbf24a0778830d4c25c7272a20673cb957f0dfe6ddf674ac95be5d0cfa57a4c127364f7aef1c08e616075eb006a8996465d65aa6df251f3b0159169f4ae75fcfb4cb922a0d39948dd84489e09010ad636f0131b26763446b7eb1ee88227ce5a23dc592c0f35189aa448675a624100caac50bd254943e444427a59d51cc49a22615e381802d06d62a19b046c29386f90096bb2d38ad0ff0f22e6fe321fb20a1c5292aca2cb4f12551320d632c5719754cc644a017a77d89ba662384c915fb56456e12840d8ae603452e93c063e0144b589362dd0158d7e603edb41130dc35aae42b5aea3844be4c6219b878c3e92ce61a5cce0b6c8f673c49136d47f3d99dad8f98b88fb54d1d78620750706afc495339b49c6fca57a65d77297e9770d99a0d1c78c1b1700d9c74c2e33cb5ef0d064e788323d45e2bd6ab08f7453e33074d829cf20e74dbb4c05a61b750bb8ce847ebf6090af5d64e3aa4da5ee405e3445fe4c8c92e35561ca83076cfba4f1ece68e9365c0f9550dcaf419b6a9d286682fa066bb37591640bc85db60fc240aaa3d87ba8fb8469c1823c9121e99bc116e0f439f30ce2eeb1523b29cb62e89cf190e98c3ab788b9815d1f10a43b3e8a0de54467cf1805dfe41303d018d07c31c41e631c663ae0032ad7162cf26c297f70cb806492a6268c7c091112808d9e495233e541c24c73a7ba076c63826b4b5a05d40470119b0fdf2ea622a46ad7dfc9a07f9bb0e81e7e113aec1d22cc2746180e8cc4ed21f0884109b9bfa117045046614f1a4332304d20657d614ff1e23e878c80c496bf917c45c4651fbf5d93ea6869f360d230954b846590381d12c03fdc2c098045435b2bf8cdd0185385b79ebb7b84b686a0418048c6758f3ca37c4f6511a03eac965eab2402e564977066a0b7d5f353e77b249cc3c1089b3983ba4fb8701af8970e91504997aa2c0c56399c218aa13f23131b89c6299908420147ef2f2e92929c81c6d0b1e688d20a0a17028d919deeb05b3d16486722709913dd9676dd4235a972e541420b9a4d64d50ca983f6437fe32011878dc2fc2bf18bc490493f3543146e2c1f267456acbcb626e03310100bf3b6691b34bc12725e070f9c8a74a17134a8f0e8c871e79deb1957132dcb10d75eaa098bf758f240c4469291d60de37ca39241f8b9ece30920bae4a0512e31cb066d17dc8b0ad04840bef2370e042f27a98c61112c037913091b7cd683a3fa206c8a34f20861af7f429f696049c6c5c73559dc7edc0960829f88985c0711375e5f92fd57a8cec459c79c711a1acc31040759120c0e56fe1745589d72be3a651976bc06637e8b85f8e5c587d0654432c52c3a4e811f5ae772a88501f54de31ab96629a2e666ca7903be45ecfa2b5263cc39bf25537c98e52c269c643e92c833e581d0024e906cb14404467634bd1829e1a7c47749a9e764b80708234bd40460ad18ea8d308057616894f626b51dab9879ccb16d07fe6f8843003bd351558ce4eb6d54084454218e39aa7100b0b9697dc27043a5062175838c59de64588c3da622b71cf08f837c8c2d0298e2af70e616d0af020206f1b9058c7d631a47752a007f032a3b99784cecac78808dc1a30da2b798a6400feeb8f15544f86160aaa2a481a1634dd04487edfc1c384899cff1a2972c7e4be813c1b435dd3c60d79120b9306d3757209c508fc0a1573a4a8e3c765a3b1aa28e047b31704b94a2b7f39a995c5417306b861d0b4c465dd26f3c4d8302059dc31e493d31dd694b83fac30d240a7068a4b30b13f8d490be510d0452a4b3cbf325a062e93bd31196a8f6d354d758ce50c3564db0dce1e4727093cd0823f83e0c8c5f0e5b166ca11440bf0266c614cf8773ee39a5cdb66d436dccb51ee203b6411bf58110ab5e7beda30c4427b42b8c3c4690361ef0df05636e199698845c6c6b1be6104ebeb2d68404bdd0836b47da8f88b52b62718ded06e80f09378723ec56730453c726669640cb15984823f059ff976e983e91367786a8071891405ac761bc1db08ea27822791da18129c13403c6082d3cb25e1122b9e0ef3a8f0cf1a06d93e9b0857cec047a92b1ce66532031e84fca4ac5b962be5e4a526548a8499aa24d202177f70f253705c6427cc6522f19a48e992ad75aa695886c5b92c58439c6d4237fb6f4409223d147a49c8accbf731eb6fe0d932644818ede8498c00aa5d5fa62004014d9e31427b108c6c744a2b6cabb49c43b5c5b3d7bd7ae81d786110846de32969aa6c0463713858e0c97f10f22adf597623a7319902d34f231e4932d8d1e335f311cd3649410d479c32c612af5ed329eae7d7b356b5cda06597f99a06998e932c4fa64fd14a75c199c49e1267190254cb47c69eb3c339aad69b867b028d88567363169fc836e76530c995d6540bc438d4a200c70085d4cc851461caa39896ab56773f1fdf90b7865807c4fd32c7fe9eee988cfdade16907aa4cbb20d1bc2d8bef464787219a0680d9b5815a5574322498eac454984509ab7eef220a7f75655861d961ffb74fece83d29f3a1d20f216d2fe05bf462a163de1a2607cfbe4d93d6c220550c2168d6e6b44949240be0e39d69dedd53df97249b7a6841a9b1641ea3ba28d6fe0f90e1c94a718c3bc8adc942f48f215d886212408f146c3ec00a20d02d06da5a3bbb48da72d6f5728bafdafcab18f88db62be27a8cbe4c10f2555109b0f53ae1ad245e1b76cf3e709e958ac18b59914868c92a2e6b1b1c1e444ff25c360832dc0dcbb5204e026aa703e51986657fe2f1c0445dc6277b3e4ccd84a769779ce004a52d5bd98f92e581581110e0d1a576288685c9084d0a9a1894a01111137893986436653c0e647e720d10bd1c0a4cb9792c195425f6142f8fbb8b98a699a1bbdb7af38b6a7c5f0ceb97075dac74c1b2541b123c12cc5252fb25d96540180f180b37b28a6a96083cc632bbd0a6db1ac504f3e028b0a563e669e01c303169ecba231066471e41cc1e86db03636d92fffc42419ba36c986c10f5f0886cfca96f21e35c661a24bf91ccace1074cb322329ab458fd65a8f946537714d8a14cc0ae3f5d95f50e42de88a359049832ffc18b98b7ba3bba94004f7f4c09d30dc35d21d38401a93d623121f951ce1545e61f3d4d6c008378fdc59d6087b38fa8e585882281ba2024246615157a5c2de411b19379874d5e2408b5b78ba25b89b9419976d450a0a4cbc0c50a30bc18a08dc9641154be99ef43e3306acc0a4d1a42949802796748f8ccada9067b4f328921f753788fc9f22f236659685460827857be7c296069aebfcb22b37c630ee899315ec32e8ae29f956394d33fc0ca722527494910228e5dfc5114fedba21d0aa85bcac48798aba8347c3a66081dd7acf4ae798b66cd8a009d82c0dca6dc3f5e398345c5838367383cd97bbcc8f7d929d708fb9a50975ac51d528d091545cf0efc0a73c5e68390788fb8e046e1277cc0526856a47284e945432e0871cde2264bd2ff9bd4a8311bb93846dc7f60e4ba8cd9a40edaa9fda9c0ccf5bb8b3a7b8dbd4df166e433fd77711020995c9e167918d7215d220e0b1f9864e05f81bae5bac940719dfbf414ea2e10a618c38a422eb2e1fe508d19da14ccf63403d29304d3928d678d31049268a5789f4cc72f51b307ea98a678b3629844824f226cdfb2c1d63eae849f8e31aa7b509db9cfe0598deb3b46f195151945c18823b6c784d8d1d4c43e66f0176aa427090167cc9136e083dbdc9b3458966ca3b4d4aeda6d2bdd3c8ba167a430e843201e74063b4c85280a40b705de8f55f837fe0d82d55bf017b646b22b08975088f52c67ec1d039e160842c86e4993533bc0a7d893c68221bdb20fb1b635df24258e445b7e0d82da42e41239930774808cffcf238f900e0ef7fd41320665f3599a7d4148476038e0a9ac0b1d54a0b364d777ccdd05ac8e75728d378db1762f5e82d895262087e9d979040e33a7917706e536b563b8e1f2515142bd3fb2604d620f1a86067aabe0c348c8c492723315ea89dccf20ea93d05fd73d83e201c5725d7a91fcd9aa48e708fa8c02cc121311e2c7a3a32c933291ffad2219a2cd8a64847b5ab858a812471197a1c82ea2247bb4e572771151061dcc0cea32bbe8469cf3171e9a0f8af08d0b06773823c78bf085cff188f1421e38fc824231f2f441b1cfe21b6f807b8158c64d3a060e67c611ea35d314a7967005443d74c33617b06987de38e599c880e8ceab37accc22341300e0e05e271703ab3c4fa4db6a65f67acf0e6256519f9283c71fe8dec6da912541137984e4251406378a41724a633855ec125f55505b750357e94be3c09d012c2b64ae072f8de770d69c69eca100d9e34cdba61e52ff6abd24ca1bc03d46978b00084b06d980bf3b0496091a2e8de2f2318f8530a2e50a1bd37d44c5590e8ab248b9212f3056bf03b437dd6259be89ce135f9cc8c8218a160f76622fa9bc85f78384d7f068a0d8de2bc926ed887cd5ec21ddb32e74162fd3fd09630ae8b2a2fe922b88309c808a16d94405b81cf26f20592c45e27fd530c3dd88f65d96e8b09a02bbfe311d120c63238c97d343d8378b196935d84e58b176b093bccf8aead2e44ac372a70b044021c5c8341c019c42e2b02b3586e414a30419fc4b216e21acb516a6f58d9aef14f4c073024b53e0e91471eed0c03d6ae480412087c9380639073ec1c2f531b9b840f48cdb3215e4b3d8468b55a744c814234810b8993a6d242bc9992f14642e6135da0084578c3b8cd506e8771f0cdbb2f50a60d91066c731302b275f918666c0a815d222cd591208f78418b6e601a8494d3039d95e859a581ea8ee0e904c32a76dca29b2d0b7e3c971f60f4877803e1bc26193341d94eae8a0f8c873ed30b25e1a3a09c35e630450121c4110b3c59e2738d3d874d25e6413ce57804ad8f44864d28598ab7e733259b81cfdb64195930c1886398264897336e7db7d895ccd0e3001b8aaa1f1e6dab7a240cbf86f397418a1eb2bd62d94a80cd22c915e862782c24fb3ddbc2ca2896473d12402992ec51dfd9813c271b79300823ddb63ab6c2d466d034133045872ec374473da17ca970d8a416144736ed9308c84cd3a40259559e742363589a9a830b3d8d1264e030e349b646b00febf7338e2e20cc3edb0c9b0a35f0a401d441954b3600b994f1040634c668b5a46dcf051349cd91a07531b819724c16a202f18c86231461a80c457a2765b28bbc277a7984ecaf349d9ba5bf10f345ab6ec9a72f570043cab5088976d6394096d482dce750b429d7cc08adcbc8472ef24af01718003e6db670a842a57c3fc8ba6789c625b76154090f5a39309b1576cdc9a61d749ad8c2607502709ce66aa311e82c3e40a22492ffea42f871484c28c6f84b06b2750e1f23635997ea10fc0265b3504e3463c6578d9203cc3f20459dd2d588688b922fe65757c343cd5a32e0a601f8dfeac09344de15820f036fc3c48d8ef315d921ee4c67cb101888fbb47afe8bd718fcc7e69a01a2c02366797894828f6ce3b417a0fac23e66c7b9acb56162217f987f0059a7370989ed3f346e98f24cab0e3b53b25c8be8e1b21bbe23c74fb71df383a0e461af193d44366e11ebd330265c9b2f29fbb0cb1a5ae22a4ac454610e2194fa02bc45c37859b8442b6a18a6490dcd07781200da0ce4f51bdd9cf2e8f761e5542b5f5e6d018909fa288f9a570ddb20d3f29bfb48f45d15653b304e3c28c711648c628fc9e498919cd65a706f10df9a56b339b870f3ae8fff3868482efd9a509f01589c586ed78608f705f192116f5240cf145710a76198a2cdd13dc98ff15437a69ffec04326fecdd63e0f1739d036c95200d130cc88a6ce79110adf8e70b76a5fc4564726fb791aacc36c81a633d2a92b175755ddc10af1aabc11aee04cf52b1af2c7b7cf8661ef891a0e717b5ddb84da9ea0cddb479837226e0795df76e0298063cad04619665b9c8185280b71bb189492e1f73a341f828c236111827c55b695ba1dd0a57407f1f19bad3e9b37b43b45758330119be9c95a22002da01eaa66d4d25e1b0be6d3e4bb9035e645209a98441d063c5315348a17cc026668651f15e28c8fb6fc42268fcd81c9deca227147f217e6a95a5d930bd209a9cd9324d4942d8b230d91734c6324029dad5be97285aee4894be1a8e5009b9e5997310f1fdbec326d3d872c5ad9b1c02ea11b122ff615e926434a94c21b848fcd80539b2019b401c9bb06908528d91f20a134318a2294b9a8d861477aa5c58d22eddb466c06fff45ab19dcc6510264c43d808c944c2a1b98aecbcb51b89b0b5004c001b9c185cb620025934ea3d6e6a7260245728f357b48f2c922a94967d96db2748313c05ca64c24772abb8d7623a075fd24cecb60aa31ce54f16ef9063df63c65b711951bd85c766839132a5fc6450b58c4d0fe27893b9fa9968388b22d2029b32671874d2ef320a5cc05142dd0a920f59031518871da1074cc106567b51f1d00caf91761d929f64ca53e117c0bc686a0a7349f2268ae3206c820ac7ccf05978ce987d638037d9ecd44ab39e11dcc216076fbe01f862dd330714cf94e14f16b58d2c8d1a789afa4d32ad9fbb02a5a26ce1e300b8fa46c534c5316cc411985d97b8ccc07085e89b2dba265d1300768db5b98655a5743d5e31d09b6cf8c668216abbd97acfca7f91b05dc52017f9d524430eb2d53c26006e5fa723d5a994ff025d089a68baa48e18380c8b469d3b2030874dd8325d836d45e057729b7004245e24249f05a441c25e1bb22ec6382755310b58b68ca887499164c23f5177de6c097f40d952fe80845341b80ddc272e884f2899cc803738908d1823576c8c81859c5e5c9ace60df57822603890945be019139214b37963981484b5875a246e89fe20a3b27191a4dc8d28e53b21c88163b1627c9abe54230c6b9c67d02940781aaccc21411d48304fce47b327992019ec03175d869d812d12d93b0bdaa6a2382d8c7148e823248bde684fbc403b3c68a21c26b8dd84cf87bb39011216810037c50054de82d63c09c99f133203a8cdf592efc423d92a4e53da93894c40c8e642b713c181c0df262d1b1fc0058277aba00e407f4f1c519f1c4ed921903ac40e4b0228dbfba83fc14b24b4b7a2ec3a231d0b28e0bb71cd9267c168f0295560c32e7cf5f9200a008f366799004e12173e939308d22471e57c87ea7468224f1aaadbc5067110b9cf26d54e4a9811de6a331504c9843c0f0a628071f17a250c3f00f9ef18239637068e55367cab1caf9ee3371821d70125033a2a51bd77c01aeb9a23c69c07289568ca45c6d11a2150ba7a5b72a81ddf4ccb664b9228e4ff00c8dbbd8810f1744b88efe4cc93783fcf714ca85ee13c5584eecf7820225219436c12893c3d4f36fc00128f531b6ba3ba4d22cffc337258a52996b051339ac4e9dcb0c709a869b8d3932c9ea2aeb31d385c556fdb6c8712eaad43c351e3cc0f1795bd22fd0a3ecc3e541a8c5e91139e9bc3d8607c97b920b92c77c03401b0c232ff97058324f826f3368384cba16889621c8f882bc35ef69329c604e45cbb0888c69e6985e88353240321a7a2a86c064c11aa14c5a525a14f4146ece1a567db91a74023b02aac48198f09b3e40e0bcc1947c40d000f511f0f600decae7567d3ccdc200217757655a0808da92109d5453226b31f0cb8073423750bda2e50de770495648222740497a4c150edc3943f921944ec4646384e357321c9eff0d81e71b44bb8c447df136e191b2c2ede300598dae658733b6d542528019684f9c6cdca25a10e356d9a3493fb8424806bdfb568fa74430a3d09f9ce86134e71534fdfb350828c115fd2731b845a6cee150d1a60440be334c7f89cc1f03dcd908c88ce0173aa48e3084222704f8d849bb0121b205211f9e3a99580e807d91e71b32aa6e5b048e390daec862fb801d9a0943e798f1eb40ca63c18a32fc81803a3a66484f3203116bf98b60a8f0e8d8170468564c8bd6d35162478b9cc7d7642baabd9810724aa62d7a2b4e290682df2cf062b211b8d0430ef5a96199115085ac2e19ca94016ed33433619464ca2184fd38807aa0182384dfb350b889b2f62e6c8663054232146aa792f81a8a645069cba05933cc3718526194dda320fe1b0267726550f00e31a66ed1d013d19421d06141f8b4ad237a9204fc40a4998b68ee451c428424bbcb2e120348b09781e219e31925d830455e7b420aceec230e1bc9745dad7cdf8206abeafe5d9f0cc1ef09e35ca05f626615e08d06ff1da92591b10fe0488185e03094db343b3d4162a442b2011715937e03a97ccc5e62e6ab829911bd6e8202df7051c5466849f20e3ce64dd54348808e70281293b34f349c6ebbdbcca12534e87e9a887bc63841f8228fc01742cea088269f23a8f888b8538b209eb0b206ceaeb037b82096b26b17c5ca01ff42c79882c64087546b8a6081e02b7b7acfcba2c9b006ccdf5ea53863c81a421237c48e8380fdc33ed318cdce48045517c553845d39edd09aafa21ae4b966d84063ae782d31f01812e96a0ea67c927696bd24825c503398e41d2c8934207ede004dbe22b6518e79507e63ab5cd530491e7a8d197ed80dc798efe2b70e089911887a38740ba605eb0c066f322b406d72c6b18524aee403a2f00ded56cef5415de3f6440a6d498569df1930bf5f7e89f840439d59d8d9c7ba569168cc714389198e5a4ba2329a29ddbd657f01040d54782a0613214ce1082bcd1a4082af80147314e5862487448193872a636680885fb3cc14602d68866a2f1eb2ac148201a04c5f76ec0bb43089b007ae471b3961245c281b3fbe93851cbb8250db604220e28461a31005acc528908db61682d1023cefdf931619379fa985e421eb6c5f21ae06e213b66c2de97c159c3ca11d4fa8784db02c4916ee70878ccf126d1940efae29432962d2350112236a99c3e684640b92155d924718bd6b081e64714320691ffd33e10110640c922ca942eecc1c18c79809feaeb21ed3983c4cda87e8f1537085f1ed029143206899330d8bd1766136a3b4337c6023a332d54b0b723a2248ddc44f6260b18e5e4581631891a89bf0792b160cc95e078f01801203d8b76196407e18f7fc2b1c5e8df4071543d9384433a3464f507ffa3201bbf4c0ba05a98b291e844f53272849a1579834c816df42e87351259d30560d360861fd36d74647982bcca6e31308cd01c15c78bbb0c00a61c91216c8b24690c220991c0a1254d918075d08c83bd2284ba644a2c643d814ac1f64c43aad1022c5b102b9c926c66e352cac301ae14e5cb2d817dedaf031909c7eb93c289a92461d6630de034883e2335260ef165804694dba98ec70b660996f224fab9a6b65b2e283a80d290b8628d5048326b8ee40e00d7a6d54fbde01e45b2082c18210eabd0c095371f923473a740db3d60a2b61cd919f8abe4690fb8b3b0d4db1a6e9b249882642881414450630c3755070246db5709df8cec6b9a899822cd144537ea8448a10ed57398a54ec1f83521995a6508431f5d00eb262907f1be9d942e873e7571cecb421ff06315c00c6312816e38a61ad7789eba98e7cf7e9b359d1226a251af08624691c01d118209e167538360fdad470bb9e48a66cc73625f034061516a1db8d6ec59646986ddd09cc136487d9c35ef1ee8bb5b47d9d36390df69e076d0c9f10a3016cc3e1d02c82468f278ab0f820e68500b381c83d20b39199298659537b15d74a7faf318e9d58ea7aec958f2252449a6b1971c504879d06932ac9eb2676ab4299803c9d61902280469225c200789e938481360d5aafbe54ff0a8824cf03a5b90385e0224a68b076d6fca01869143ae1403b439e2744a0e6ec7294a5c74814037c1cf92f8a453d932fa842a669935c8a506741ba8c4a0eaa13a21895a6f7a464d80022105f149c1404124e06f99dce825eb35016a2b3ca09952af31e14075e6f02b8c3a1e14f239439f616532751e00cc98d22001c6544a0fa0f2f6aa0ba2c1a23a098550732161d334493d2463a071df9366d45858bd4063d34cac904bc03a614e9ac6dca5455b8180ccb2cb8b7407e8fc03316650344a2ea752d18aa5f95a6f2c7d9cef4cc557af9a8063f7816fbc584d952a92ea5051c47ce07a51fd8ee77eee119850adaca41bdf0891f7ed47f1d7178a4cfecac97019b990201a62126ef5fb11547aecf727804a9f0fd9d8c22c53fcf5d26366591fa5fe27d1051bfaad549f7667ca300ca861ae23665043273da63a201e604e7c717019b5db09c13b98d86609e522b8b4b7213ab5113fad7f25028c8dc1827203ef122cd44ec1461fd820c1460ba9b91dca14c84a7564ff10c6106dacd95a7010fc405b9fd215e042ab18c66fd8238538d3d3cd5549578a0203ebae11874d2be27470967dbc342f9f037077e6df071c17b94ba10e6f9d3279628a1b525d3dfa0cc3868b2bde805ab8e2f33c9dc608d8539c5786507294e993fb1000550f7a9b95672ef1bb3e54bff13d37e71bb2063a601bad4406a6b617b0ece37dd611e011cd263936109a9667b62265ee04cc8ad330598031785a83044a8bdd0df060a10149cc01a27da1c8e3847a862fe18c60edb70131b1c56e8769d92433821e6ada1da29a81181cc61104ebcb0f208d245d9e205fb169e0f74d7ab10a28bd786510bed2640bf54388b10539979360f09645604b5677dcb817099f0317901d00a291b2b8c3986029e84548b4ae0e322499ad59af13e209f8cdb6605572d88de14c8932c18bb6655a73e8314d168f8aec1dde831de55b23d89a62ce6a77f97487a0d0f12712f80014a32a8ab4ad7c5e33c8f282aea520153fc0e186b0b22d485eb4c2397d09c90cf4ab7b24bfd2403965bc124aec9e3131d84cf35e23c25b819dcd567c847a6f6ec106baff3009df62f63b681515bd14f2f5801c75bdfcc589feadd8445e0f68b95f46592929ab64c17ed2ee85ff9ba2437b570e0960c1c7a42b8e4205e3daa9e0a4c82c5ae4473488485b14115b4c6100f777437cdc6a34b2d3158cde70646330d890cbb9ab60e98e32e338c4db74009a5f1632a651f28c3907dabb34cbeb33d1be02ef3fc0b21ab4b486089ea6d198b5072def7ad4d89670bc3b9cf0ce46134a2bc02c76c3b76e1f0bc07d0423408bd194341533b7cc9806c2226592c41dd4e8fff17d9d5d99d975c0e9a62c7724f8181802b2740a3b411e61a12d285d51ca5045107dd84d6f22208b180a2c0363c3a524dbbc3c303de3e8c58c0c6891cca8cb0435a39991533f41b9bd1e3d4c11f0c3208780c79e0f2fedfa7b72bc17c4184eb57001afc1f8ec9baa4b28dd8c3a2418771ed876fce086eecc604b6600982ba45a8e4359a5e420423366076b186c5ae9244d170a933527210a9330626a2e473899830b23b29fe2b84d3050d7a1264764cb1acfe03bfc99a251c312e755a9f5314f5765b233039626e37096c240683dea3090c47ce69daedd743ef0a8ef7017480ba89f12753700878d5b431988f00850b3e07b536579a601976c961ee0229b6d9e37ad17f0c9f574fae619a3ee6cc6f6f03be02ab1e6dafa5fdde32c085a0989ae75c56904153805025ca7610d1b9ae697fcc0ec34cff24f543b68944d44550e1d39b07305319b3894af236eb9270d1b30c3e39c059175811017f7fa80db93e6f39f5cf24965293007e057574d7f91861cd3dbb9918d248474e74beebd2764152b2415aec54fd3c98316e94df31c24ffb2259d76b6c9ff74c71145f4c2f2dc166f3a5688038768c9f4d28e718248640ddc2d49221734aeedcea6d49252c02a83b9313e3a87853d85af868057a320e1b4a9fa783f0b5608ca4625f306d517aa6f91e0deaac40b524ed3ae554833d3e303ede80c4175bba0fa34d22f21df8e9436643019bb8ed2ccb3663d519b1803b2601054609a46c99cc41a625df202bc6e0ccefb03cc28f13c7bee1e3f0ccb6e784526c1d9aadb26d958b92e2ca77c68230c37008318a8cdd462545e9a0c96547569423288c6b8345a3994153cb24937802d4ee49723581e2c8e922edd09ac8fa344b95bc4c3654f1d5c4b58f084b3663e802082f7225124e89c683e3b33c6e2669be20af20e0644c6e1a33dda2a80511fe46d93fd90f008e0ca67c11e33706f985334e88b14219605939acfaca488b97daf488e03de06fd263dc79253dcbccfa0c2df772419b10af29f402f1ab04f016991209c8dc77453c4922d49ce1e57b3884bb2669197fdd02cc2a56c866e0669f1e6d1ae435c71bf52ba4d31400324aa6df4425d6a439f7141bc0b9cb20eeb3780281b6b9f62623593729c680493d009e29d82527268b136b4ad4cf980aa350ec85e146433f5559a329732042679b4c7b821e2903ed770ee23203c136b56f10c921a3d791cd4b0d00633787de8e1887a08d61618c8226d194a6df6c14831588b367ed214baaa024e19721d300d8745f012dfcccfca8b633ef4d6ddd610468f5b06fb624770b400a52c1240f470abcec8b96641c144c20f488d23caf03ae192640917a35bbb088ed02f6
private def rightMask : ℕ := 0x80000000000000000000000000040020000020000000000800000a000200000000084002000800220000000000000000000000000000000000004000000000000004000000000000000200100000000000000000000000000000000001000000000001000000000000000010000000000000000000000000000080080040000000000000000000000000000000000800001001000400600000000000000044080000002000040000010024000100004024000000000000000000000000000004800000000400800000000000000018000100000000000000040000008000001000000000000000c00000000004000000000000020800000210000000018080000000800000800000100020000000000000000000000000000200400000040000000000020002000000000000000000000000000000000000004000000000008000000000000000000000000800001000400000000000100010000000000000000000000000000c0008000000000000000000000000000004000000000000008000200002000000000000080000020003000000000000000800400084200000000000010000000000006000000001000000008000000000000008200000000010080000000000020000000000002000000000008002000000000000000000000010200080010000080000000800000000041008002001000000000000000000001040000000000000000000800008000000000000000090000040000000000000004000000000000000000000008008004000800001004000000000000000000000008000000008000000000000000000000000000080800000000000000190000000808000000000000020000000000000000010000000200000801200001000000002000000008040200000000000000000480000000000000000000000000100000004200000000000000000000000000000100000008080020100000000000000000000040000480008008000000000000000000000000000000000000000000000000000000000000800000000001a000020000002000000000000000403000000400001040000000000000000000000000000000000800040000000800000000000000000080000000000000000000000420000000000000000000920000002000000000000000000000000000000000200420000000200080002000000000100000004000202000000000000040000000000001000000000000000000000000000000000000000001000020040000000000000001080008000100000000000000000000000000000000000500020800008000004004000010000000000004000000000000000000001000000000000000040000000000000000200000000000000000000004800000001000002200000080000400000000000806001000000800000000000000000000000000100400200000000000000100001000000000400100000000000000000000400000002000000000000200000220000000000000000000000000000000000000000002000030000000008000002000020000000000080000100000000000000000000000000000000040000000008000000000000000000000c0000000082000008200000000000000000000280008000000004000000000000000000000000040000000100000000c000000000000000000000004080100000000000000000008000200004800000000000040000000000000000000000000020000000000000000000008000002004000000000000000200000000000200000000001000200004000000000000010000000000002000000000000000000000080000000000400020002800000000000000200000000000014000000010000400000000000080000000000000000000a200010000080000000400040208000020000040000000004100008000000000400000000020000000000000000008000001000100800000001400000000000000020800000000010000000000000000000000000000000000000000000000002000000000000000008002000000000000008008010000000000000000000000000400000800000000000000000100000000000022300000000000020020000000004010000000000000004000000000000000400000080000040000000000000000400000000000000000000040000000000080000000000040000200001028000000000000000000000000080000010000080000000000080000000000000000000000010000000000000008000000000040004000000000400000040000040080010020000000000000000000800000000000800000000000004000000100200000000000080000040000008000004080000000000000008000040000000000000000010000100000000000008000800000200000040000000000000080000600000000000100008000800000000000080000000000010000000000010000000000000001000000800000100000000020000000000000000000001000000000000000002000000000000800000200000004000000000000000000000000002000020802000000800000000000000001000000020000000000000020200024000000000000000000100000000000100000000000008000000000008000000000200000000020000000000000000000001000000000008000006004100200200000000000000000001280000000000000000000000000000000000102000000000018200008100000000000080400010000000480000000000000000000000010000000000000000020008800000020000000000004000000000000000400000200000008800004000020000200000000000000000002000104c00020000010040000000000100000100001000010001100000000000090008000000000004040000000200000000000000000000000000000000040040000008000400000000000002080000000800000000020000000000000000000000040000800000010000000000001000000000800000000000000010040000000000000000400400000000000000000000000020000000040000000000000020200000001001000000008008080800000004000000000000000000000200000000000100000000002000004000000204010000800000800000100080000000000000000100804000000000000020000000000000000000000000000000000000004000110010000000000410000000000000000000000000000004000400000000000000000000000000000000000000002000000081000000000000020000000000000000008020000000800000000000040000000000000120000000000020000022000000000000004000100000000404002000000000000000000000800000005020800010000000000000002000000000000008000000000009000000000000800004020000000000000600040000000000028000004000000200000000000000000000000100000000000000000000000000000000000000100000008000000802200000000000000000000002000000000000000000000001000840000000000048020000044000000000000000000000000000040006000000200800000000800000000000000050010200001000000000000000000000000000000020000000000000000200000000002000000000000000000008000000100000000000200000106000000000800400000000000080200100000800040020000000000000000000000040000000000000000004000200000000000000008000000000042002010000000000000c00000080000000000000000200000000000000400000000001400000000000000000000000000000100000000000000000000000000800020100000000000021000000000000000000000000200020000000000000000001000400000000000000200000000000000000000000000a0400001000000000000000000000000000000000000000000000020800000000008000200000000040002000000000020000008000002000101082000000010000000000000000000000300000000000000000000000000020000000000002000080400040000000000000000000000000000000004000000000000000000000000002000000000000000000008000004000000000000042000000001000024000000000000000001800000000000000000000000000c00000000000000000000000000000000000000000480000000000000000000000000000000000000008000000400400000000080000000000000011000000003001001000200840000040800060000000401000000400000200000000000000000480000000000000080100000000000000000000100000000000000c000002000804800200004000000008000000800020800000000000000010000000020000000000000000000004400000000000000000000000000000000002000000020000000080002008000000020008000000040011000100000010010000000004000100000800000200000000000080000000000220000200000040000000000000000800000000004010000000000000000008000000010000000040000000000000000000000400040000000000000000000000000000100000000000000048000000000000000000000200000000000000000080010000000000000000800000000000000000000000000001000000000000000000000000000000000000020020000000000000000240000000000004004088000000000000000002008000000000000010000000000000000000000000000000000000000000000001000000000000000000000002000000000088000000288000000000000001100000088000000000000000000000000000000000000002000000000000000800004000000000000000000000008400000000000000000000000000400000000000080000000000000000000000000000000000000200000000000000000010000000000010000000000000000000040010001000000000000800000010000140000200000000000000000001000000000000000000000100008000200000000000001000000000000000000008800000010200000000200000000000000000000000000004000002000000000000080040000000000040000000000000000008080000000000002008000040810000100000000100000000000020000000000001000000000000080082000000000100400000000000000000000020000800000000000880000010000000140000000000000000000000000020000800000000000000000000020000000000000020000000200000000440000000200020008000000000800004000000004000000000000000000000800000000004000400002000200000000001000004000000008100000020000000000000000000000400000080000000001000000000000000000000000000000000040000000000008000020000200000402000000000001004208000020020000040000000000000000000000000004000001400100000000440000000000000008008003000000000004000000000040000000000000000400000000000000108100000200000008000000004000000000000008000000000000000008000000020000400000000000000000000800000000020005800000000000000000000000020000010000000040400000000000000800000000000802100000000000400000000040000002000080000000000000800000080000000000010008020013020000000400200000800000004000000000000000001000000000004000000000000040000000000040000000010200008008000000100000000000000000000000200000000020000020000000000000000000000000801000000000000000020000000000000000000000000000000000000000200800000004000000000040000008000000002005000100000000000000040000000000000008000000800000000000000000002000000010200402000000000000000000008000000000000400020008000000800800004000100010000000000003000080000000000000000020000000000000000000000900000000100000001001000000000000000084000020000180040000080001000010000008000000000000000004000080000002000000000000000000000000010001000000000000000000108000000000018003000c000000000000000200040000000300000000000000040000000000000000000401000000044000000000000000000100004000000000000040000000040000000100010000100030000000000000000000000000000000000000100201100400000000800000000220000000000000000000000040000000000000000000000000000000002000000001200500000200020040000000000080400001000010000000000000000000000010000000000100000080000000420000200004000400000020000400000000020000000000004000000400000000001008000000020000000200000000010400000000000040000000000000000000000000000000000000000800000004000000004000000000000008000000000000000000000000002000200002000000000000040000800210c00210000400008040000008000000000080001000000000000000000000000000000000000000008000000001000000000200000000000000000000004000002000000000200000040000080000000000000004000000000000000000000000000000000000000100040024000000000088000000000c00200000000000002000000000000000000000000080000000000000000000002000000000000000000000000000000000100010084040010080000000000000000000200800000000000080000000000000000000000080000000000000000000018400600800000202000000000000400000000000200200000004820000010000000000020000000000402001000000000000000000000000000080000000000000100000120000010014000000000000000000000000000108000000000000000000000000000800200004000000000003000000000000000040080080000000000000000000810400000000000000000000020820000100000000000000000000080000200100000000000000000000004000000000000020000000000002000000000000023000040040040000000000001010000000400000000000000000000000000002002000000000000000104000000200000001400000802000000000100400420000100000008200140001000000000010000080000000000000004000000000000000000408040020000000100000000000002000000000000400800000000000000008004a000008000000000000000000000000000000000000000000000080000000000000001000000800000000000000401000000004000400200000000000000000100000001000000000800000000000000000000000800002000000000000000000000000400000000000000000000020080000800000000040000008800000000000000000200000000000000000000400000010000000008000000100000000000000000000400000000000000000000020021002000080004001800000000010000000000020000010000000080000008000000020000204004000010000000000000000000000000000000000200000000010000000000000001000000100000100000000000000000000000000000000000008100000000000800000000000000000000000002000000800040000200000000001000000000000000020000004000020000000001000000000000000000020008000800000000000010000000000000100020000000800140000800000000000000000000200000000880000000000000010040000000080000000000000000001000000000000001000000000000000000000000000000200000000000000000040000020080800800000000000000000000000001000000040080008000000000000011100080000000000000002000000000200000000420000000800000020000000000000000000000000000140408000800040080000000000020010000c000040400000000000002000000000000000800000400000000000000020000000800002000000040000008000000000001010080000000100000000000012000000c00004000000080000010000000001000000000000004000100000000000000010000002000000800000a0000010080000000040008001010000000120000800000006800000000000000040000000000100100000000000020004000000000000000800000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000200000000010002000000000000000000008400000009010000002000000000020010000000004000100000100000000000000808000004000000010008000000000040082000000000000000000000000000100000200002000000000000100000400000000000044000000000100000000000800000108000010000000010000800000000000040000012000000000100108000000000000080000000404100000000001000000000020200000000a00000800000000000018004002000000000000000000010000000000000040060002000048000000041000000000000000000000000000000000000000000000000000000080000000000000004000001001000000210000000022000000004002001000000000020000000000000100080400800000000000200204000000800000008000000000000c0400001000000001000000000000000000000040000040800000000000000080040000000020080100000000004000000000000000000024000000000000001000080000000000000000000000000000008000000000000000040001010000080000000020000002000000000000000000080000002000000000000000000040000000000000000000000000000000000100100010000000000000000000000000000800000000000000000000000008008000000800000001200800400000000000802000000000000000480800002000000000000010000040200000000000020000000010208000000000000000000000001800080000000000000000000010000000000000820000020280000000004000040000000000000020000000800400000800048000000000000000004000140000000000001000000220000400000000000200000000000001008000000102000000140000001000020800000000000000801000000000000040000200000000080000000000200000000001000000000000000010000100000000000000000000510000000000800000000000000000000480000000000000000010020000000000004000000000000000000100040000000000080000000080000000010000800000000000000004000000000400000000000000000800000000000020800001001000000000040000000020002000000000000000010080000100000000000000000000004030040010000100000000000000040080000000200000080000000000000040000000000000000000000000000000200100044000000000001100000000200080000000080000010000000000004021000404000201000400000000020000001000000000000004000000800000000400000090000002000800000020000000000000002000008000000008100001000001000000000200004903400000000000000000040000000100000000000000000000080000040000000000000400000000000000000000000000000480000000000000000000000000000000000000000100000000000000000000100000000000020000004200000400000002000000009400000008000080000000000000000200000000000000000000000000000000000000000000000084000000000000000000000000000000000000040001000000008000000040000004804002000002000000010040000000001040000000200040801004000000200880020040000000080000000400800000000040002400000000800401000000000000200000808000020000000000001000810080000000010000000000000000000200000000000000000000000000000000000000000000000001000000020000004800000000000400000000000000008000000000000000000040000000000150000000000000000004000000000000000040000020000800000000000028001000000000000000001020000000000000000004400000080000000000010000000200010000000800000100000000000042000000000000000000010000000000000000000010004c20000008400000000000000000000000000000000000000200000000000000000000000000010000000001000004000000c0000800000000000400000000280002200000002000000000000000000000000000000000000000400000000000000000000400000000000004000002040400000000020200000000000000800000000000108000100008000000000000000000000000000000000000000000040000000000004000088000200008000000000000000000000000000000000000000004000000000000000000000000000004000200000000000000000100050000410000000020000000000000000a000000000000000100000000000008000000000004000400000000400000024000000000000000200000000400000000000020000000000000600000000000100000000020004000000000000000000000000000000000000008000000000000000000000010000008000000000000000000002000c20000000000000200000008000082000002000208200000000200000000000000080020800000000000000020000000000000000040000200000000000020000000040000000100000000200000000000400000080404000000000040000000000000100400000800000000100000000000002000004000000008000088000001000000000082000000004000000000001000000000000000000040000040000000000000100000000008000000400000000820400000000000000002400000100000000000000000000000000000001000000000000004000000000000000800000000000000080000000000010000000000000000040000000000100000000000020080040200000000010800000000000000000008010000001000000000000001000000000200080000020000000000010000000001000000000000800420000010000001000000040000000000001040000020008000000000000000002000000000000800080040000084000004000000000000200900000000000000000000000080000000000000000000000000000000000000000000000000104001020000000000101000000408000000004000000220000000000000000101800000000000000000000000000000000006000200200840000000000008128008000040000000100000000000900000000800000020000000004000400000000000100000000000100200000000000000000000000080000402000000000888000440000000000000000040000004000000000000000000000000240400008400000000000000000400000000400000000000000400800000000000000000200000100000000001000000000000000101000000400000000000080000000000000000020000000000020008000400000000000000000008200000002000000004000000000000000001001000040000e00000000000000000000000000000800000000040000002000020800000002000000008004000410400000000000000000000000000000000000000000000000000000000000002000000000000002000000008002000000008000000000004200000000008008100000004000000000000000000200000000000000004000000002012800000000200100800000040000080004100010000000400000020000000202000000000000000000000480000000000000001000000000002000000000000101000040004000800000000000000001000000000000048400000000000000000200000000000000000000000000000000000000200000400000000a00000400000000000200000000000002000000004002000000200000000000000000000002008008840000000000000000000000000000000000000200000004000000000000000000800000000000000000000000140000000001000000040080000000000000000001000000000000410000100000000000000000020000000000000000000000010000000000080000000000001000000000000000000010000000000000002000080000380000000020000000000000000000004002040000000000004000000000000000000000000000000400000000011000000000000000000001000000000000000002001000000000000001000000100080000400000000000000000002080008000000800000001000000000000000008000000000000000100001000000000000000000200800000000000000000040000009000000000000000080000000000000020000000000000000001000000000000000000000000004000000000000000000084000200000000000002000004000040000000000000004000000009000000000000000800804000400000000040000000800000000000000000000000000000000000000008000000080000000000000000000002020000000000000010000000004000040000000010001000000002000000000000000000000000000000000003000000800000001104000000000020000000000000008000000000001000080000100404000040000000800080800000000400400000000440000002200000800000001100040001000000008000800002000020100008000000000000000088000000000000000000000400002000000000000c1000800000001000000000000008000000020400000040000000000000002000000400000000000000000000000000000008041000100000000000000000000080000000000000000000080008000000000000000000001000000000202000002000000040000000000000000000000000001000000020800001000000000100080000004000000000400000000000000100000060000020000000000000000000000048000000002000000000000400000000000000002100008000200800000000000000000000820000040000001040000000000000000080200000000000010000000000081000000004000000000000000100000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000400000020120180000000000400020000000000000000000020008001000000000000000000000100000000000100000000000040020010000000000000000000000000200000202020004001000000000010000000000000000000800000002000000000000400000000080000000400000000002000000000000000000000000080000080000100048a00000000400008000000000000000014000040000000000004000040000000000000000000008000000000088100000000000020001000000004000000000000000000400200000000001008000000000000000002000010000000080000000000006100040000000000000000002000200000000042000010100000800000800800000000100800000000000000200000004000000000000000008000000000040000000000040000000000000000400080000000000000000000000000000000400000000000104000000000000000040000000002000000000000000000000000000000000000000040000800100000040000000000000000000000000000080000000000080100000001000000004000000000020010000000000001004000000000000110000800000000004900000000040000000000400000000000040008000000040000000000008000000000000000000000004000400000000000000001010200000000000000000000000000000000000040000000000010000008000000000800000000001000000000010000000000001000200000000000000000000200000000030000000000000000000002200000000000000800000100100000000800000000012000080000000000008000000000000000000000004080000000000000000040000000000000000000000000000000000100000000000000001000000000000000000000800004080000000000020000004000000000000000000040400000000000000000080000000000000001800000000000000000000002000000000000400040004048000000000000020000000000000010000000000008000000010000000101000000000000000020040000000000004009210200000000000000000000000002000808010000000000000900000000004200000000000000800000800000000000000000000080000000000000000000000000000000004000000008004010400000000000000000008440000000000000000000000000000000008000200000000000000081002004000000800000000080000010000000000000000000000000000000000100000000000000004801000400000000400002000000400000000000000000008000100000020000000000000040000000000008000000000000400000000400000800000000000000000000000040000000000000000401000000002800080000000000000000000000000000000080000200000000000000000000000000000200100000000000140000800020000000001004800000200000000000000080000000008000000000000010004000000000480000000000000002000300100000000000000000000000000000000000003000000080000000000000000000040000000000000000400080000000000020120000002022000a00000000000000000000001000401000000401000800020000000000000900000200010000000000000000000000000000000000000000000000000020000000120000000000000000000800000100000000010010000000020000801400000200000800000000900000004001000000000000000800000000000000000000002000021101000000000040000000000008000000000001004000000000040000001009040010000000000000940000000880000000000400800020000002004000000000000010000000002002000000000000008000000400000000000000004030000000000000a00100400200800000000400000200800000000001000002000040000000000000100000000000000080000000000080000100000000000000001000000000000100000000000000000000000000000002000400000000002001008000000000000800080000080002000000000000000000000000000000000400000004000000000000000400000000000000000000000010002000000000040000400000000000800001000000000200100000800000108000200000000000040000000000000000000000000000024000000000000020000000000000000880000000000000000000004010000000000000040002000000008008000000008005000200000800000000000004000000000000020000000000004000000000000000000000010800004000000000000000000000000000000000000001000000000014002100000000000001000000001000000400001000000000000004100800002000001000000000000000000420000000000000000000000200020000000000040008040000000000000400000040200100008000000000000000000000000000000200000000000002400000000000200000000080000000100000000002000000000010000001000001040080800200000000000000800000000000210000000000000005044000000000000020000000000000000001801000200020000000000000000000000000000000804400020000000000000000002000004000000000001000000000400000000000000020000000008020000000000000000020000000008000100000010100000000000000001000000000040000080000400000000800000000000000001000000002800000000000000001040000000000000000000000001000800c0000000000080000a0004000000210000000000000000000000000000000000000000000000000802000000000900040000100040804020002000000000000620000000100000a00000000000000000000040000100010008000000000000000000000000000000000000000800000000400000000000001000000000000000a0000000000000202000c000000000000000000014000000140000000800000000000000040000001800000000000000000000000060000000000000080110000000810000000000000000000000000000000000000100008400000000000000000000000000000000000000000000001400000090000000000000000000000000000000000000005000100000800000000000802000000010000410000010800005008000000c00000000000002100880000000001800080000000000000000000000400000000000000000000000041000000000000000000000000000008104000000000000000000000020000000000000000000000000800030000010002040001004020080000000200000000000020000000008000000000200000000002000200004400808001820000001000000000000020000100000004400a0040000000000008000020000000000000000100000002100000000000010000000002000000000004000000000000010000000182000000000000000000000000000000000000000000000000000000000000000000000020002000000000400000000000000000000004000000000000000000000000000000000000044002040800000000001000000000000004000000000000000000404000003080040000100048018000000008000400000000000000000000010000000480000000000000000000000100000010001000000000000000001000000000000200000810000000000020008000000100000000000000000000000008000800000000101000000000800000200000100001000202000020400000000020000000800008000000002000000000000400200000000000004000000000000a00000000000080000000020000000004000000000000000000000000000028000000810001000000000020000000000000000000000000000000022000000000000000000000000100000000000000000000000040001000080000000800000001000200000010000000000000000000000000000000000000000002000000000010020000000800000000400000000000004001000000000010000000000000000000000100000000000c0000000010000000003000000004000000100000000000000000004004000000000008000001000000000010000000000000001000000000000000080800104000000000000c0000100000010000000200000002080200000080000000000000000000000001000000000620002000420000000200800004088000000000008000000400000000000000000040104000000000400100000000000000000000000000000000000000020000040000080080001000050010000004000000000000000000000000000080002000020000020000000000010000048000000000001000000000000000000000000040000000004000400000000000000000014000020000004000000020000000000000000000000002008000000840000002100040000000000420000000000000000000000000000000001000004000000000000000000000000000000000000000002000040000000000000010000000000040000110000000000000000800000000000000020000000000104000000000000010000000000000000000002000000000001000020004000008010800002000100080000000000000040000000040000000000004008000001200000000000000060000020000001000400000000000040000000001000000408000000000000020c00300000020000000002000000000008000001004002000d0000001000000000020240100800000000000080000000000000000088000000400000000000000404000000000000000800000002000000000000000000000000000400000200020000000000400000000000000000000000601008010000000000000048000000000000000000000008040000880200000000000004400000000000008000000000000000000420080000000000080000000004010000000000000000100008080000000000000000000000000000000000000002000100000000000000000000000000000000000800000005000040000400040000000000000000000100040000000000000200000000000000000000000200000000000000024000000000000000000000000040000000080001000000000000000000000000000080000000000040020000000084000000002000008040000010000000000000004000000000000000010000400042008000000000208000020000000020002000000104000000100000000004000000000000000000002000000000020000004000000000000100000000080000002040800000000000c0000082000000000100000001000000040000020010000000000010000020000000080000000000100210000008010000000000000000008800000000000020080000000004010000000000000000000420000000010000010090100000001000000000040000101000000000000000000001000000110000004000000020000000000000000001000000001000000000004000000010000010000200000000000000000000000000000300000000800040000000000000040000008000000000000180100002000000040000000000000000000000000000800040000000000000001000000000000040000000050000004000000000008005000001000000000000000000000000081054000000440000200400200000100040100000000000000000000040000000040000006010000908000000000000400021000000080001000000010020000000000000080020000000010000001000000000000000000000000080000002000400040001000000000000000020000000008000400000002000100000010040000000000000002000008000000008000000000000000000000000000000002100000080000050000000008000000000000000001000000000200000000000000000000000000000001000000080000800010000020000000000000000008000008000000001002004800000000000004000000000000000000100000000000000008008000000240000100000000800000000000000000000000000000000004000000200000000001000000000000000088004000000000000010000000000000000000000000000000001000040000080000400000060010008000000300000000100000100800000000001000000000008000040110000000000000000000000000100000008002000000010000000000000001020000000000800080000000800000000001000000100a00008000820000042080000000010000000000000000800000000000000080010004000400020000000202000000000040000000000120000000000000000000000800041002080000000081000000010006000000000000000010000000000002040000000001000000000000000000000000000000020000000000000000000000000000200000000008000600000100000000080000000000008000000020000000000008000000001020000000080000000000000000020002000000000000000400000000000000000008000c000000000000000008020000000001000000000000000800010000000000000000000000080010000a000000020000004000000100010400000000000000060040200080000000000050000000004010000000000000000000400000000000204000001010000001008080000000000000000000000000000000200000000000000000000000000081000000040000000080010010200000000000000000000000010000000000000000000000000000000000000000000120460200000080000000200000400000000000000040001220002000000000102000000400000000000400020000024000000000010808000040000040000000000008000800000000000000000000800000020400000000000000200000004000000000000024000000000000001000000000000000000000200000008000001000004800000400000000001010000010000000001000000000000200400000000000000000201000000010000000002000800000000000002010000000000402000001000000820100000000400411000000000c40000000000021000000000000008000000000000000000000000040000001000000000000000000000000000000000050000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000200002000000000000400004000200000000000000000000000000000000000002000000001000100000000000000000000000240000240008000004000000000004400000000000104000000080000000c00000000000000000000000210400001000000000000000000000000001900000080000000000000400000000000000000100000042100000000000000000000000000000200000000220000000100000000004040000040000000000000000000000000000000000000000000000304000000000000100000100040000400000000000000000080008000201000001000000000000000008000200800000000000004000008000000000000000000000000000000000000000000000800010000000000000000000200008000300000000400002080000000000000000000100200000000080000020000000000010000200000008000000020024000000000000000000000000000000000000000000000000004008c0800000000900000200000000000000000000000020000000000000400000000000000000000000000100000080000000000000000000000000000000200000000000010020000080000800000000000000000000000000000001000000000000000000000000000000002000000200000000004000400000000000001000000040000000000000000000000000400000010404200000000100000000000480000000010000000a000000002000000000000000000000000000000040000000000000008000000000080000000000000000000000000000400000000000000000000008000000000010060000480000000000220010040000000004001000000000000000000000000100000022808000000000000200000000000000000000000000000000000000001000000000000004008000000000800002000000000008008000000000000008000004100000000000000200000001040000000200000000000000000000001000000000000000000001000000000000000000000000000020020001000000008400000000000020001020000000090000000000000000100441000000000000000000000000400800000000400000000080004020000010000001000000040020000000000000020004004000240001000000002100002400200021a000000000000000000000000008004000000000004000000000000840200000020400000000000001000000800080008100008000000000000000000004000008000000000020000000000080040000000400000000000004040000000002000000400004000000008000004020800040000000004000400000400000000080000000000000040000800000000000000000000001000000000000000000000000820000800080000002000000000000000000000008000004000000400000000000000000400000000000000000000200000020000001000008000004004000000002000c0000002000020000080000000000000000000000008200000000000000000008000000000004000000000000000000100000000000011000000000100000401000000001000480000040000000000000000000000000400000000100000800100080000000010001008080000010000800000208000400000000000000000000000001000000000080000001000000008000000800000000000000030004000800001000000000400800002100080002008000000000c0000200000100020000000000000000000008000000000000020000000000004000000000080000000000000000000000000000000000001200000008000000000000000000000000000000100000000008000000000000000000000000400000000000000000000000010000000000000000000000000000000000000040000000000000200000200000040080000800000000000000080000080000000002080000000004002000001000000000000000000000000100080000002000000000000000000000000000000000000220000000000000080000020000108008000000000080000008000000000000000000000004004000000000000000008000000084000040000000000000000000000000000000040002000000000020000400000010000000000000000000000020000000400000000010000004000000000000000000000000000000000000000000000080000000000000000000808000040000000002000000000011000000400000000000080000000000000000000200000000000000000000000000200000000000200000000008300000040000000000100000000000000000000000000002a0100002000000001000000000000020000000000000000000000000000400000000000000000100000048000000000000400000000000000000000000000000000020000040000000000000000000000800000000000000400000000010000000000000048000000000000000000002004000000000000000000000000000080000000000000000002002000040000000020000020010000000000000020000000000000000400000000000000000000008000000002000000000008000020800020000020020000000000000000008000000000000001000000400400008000040040100000000020001080002003000000100000000012000000002002004000000240000000000000050000000000000000000000002000000000100000000000000000000000000080200000002000000208001020000000000000000040000000000000004080000000000000000840000000005000000000020000000000000000000040000800000000002000000000000001000080000000000000200000000040001000000000000040000000000000000000800000000008000008000000010000000000000000000000004000000008000000004000000000000010000000000002000000800000000000000000010000000000000000000000000000000000200000000400000000040000000000000080001000000000000000200000000000000000000008000000000000000100000000000001000000000000000002000000201000000200040100000000000000000910000000000020000001010000000010000000000000000000000000010000000000000806000800000080000000000000000800000000004100000800000000000100000000000000000100000000000000000000000000000002000000000000208000000001000000000000000000000000400000000000000800000004000002080000002000010000002000004000000000000000000000000044000000000000000000100020000800000000001000000000000000500004080204000040010000000a000000000000000000084000010000000000000000000000000080000000000010100000000002000000000000000010000000000000010000400000000000000000000000000000000000000000000200000000000000a0000004000100000000000000000000000000000000000000000000000000000000000001000018008000000000040000000010000000000000000000000000000004000000200000100040000010008000000000404000200000000000000000000000008100000000000800100000000404008180000000000000000080000000000000000004010008000000000000020000000000000000000200000040001000000000020000002000000000000001000000000000002000000000100000010400000000000000000004000008000000000000000080000400000101001000000000000000000200000000000000000100040000000800200000000000004000000000000000009200000100000000000000000000000000010000000000040008000000020800000000000000000000000000300808000000012400000002000040000000000000000008000000000000000000000000000010000080000004000000200000000100200040000002000040040000080000000000000000010000000000000000010000000c080000100004000400000000000000000000001000000000000002001001100000000000000000000000000000000000000008400200020000000000000000000000800000000000000000000000000000400000000000000000400010000001000004000000000100000000000000000000000000000011000000800004000200100400008008000000000000000000080200002000000000400000000000040000800000000000000000000000800000000000000000000200000000000004000000040000001000000100000000000000020000004000000000000000400120000084100000000000021000002000008000000000000001002000000000020000010000000080000000000000040000000004000200002200000200000802000080000000000000000000000000000000020000020000064000108000000000000000000000001000008000000000000000000000000000000000001400001000800000000000000080000000000000000000000000000000000100000000008000000000040000000000000000400040040080008000000000000000008022800001000000000010000000000000000008000000000000000004000000000000050000000000402000000000000000000c00000010000000000000000180000080000001000000000000000100000000000000000000000000002000000000810000000000000000200000000001000000010000000000400020001000000000401000000008000000000200002000100000010008011000000000000200000000000000040000000102408000000000000000000000000000000000040002000480060001000400000000020000002000001000000000000000000000000000000000d00000000800000200000000000000000000000000000080000000100000000400000000040000000000005000080000080000000002050000004000000200000000000000000000200000000000008200000800000000000000000000000410000004040000040000000204000000420000010000001000002000000200000000000080000000000000000900082000000000000000000000000000000000002000020000000000000000000000000000000001000000004000400000200000000000000000000000000000002800000000100100000020000000000000000000200000000010000000000000000400040000040000000000000000000008000000040801000000000000000000002000000030000000000000000000000002000100000000004000000000040000000000000000000000400000000000080000000400020000000000000000000000000002000080000000000000000100400000002000000100000000000200020000000000000000000000000000000000000000000000000000001000000220000000000000000000000400050000000400240000000040020000000000000000000000000000200100000000002000000000000000400100000100000000000000000000000000000004000000000000004000000000000100004000000000000000840000000000200000020000080000001000000400400000000040000000000000024010020000000000000210000000001000200000080040800000000000000000000000001002000400000001040000200000020000800000010400000000000000000201200080004000000000800000280004100000002000000020000008000102000000000000400000000080080000001000000000404000204000000000000000000000000000040008000000000000000000000000000000000000000000040000000000400000000000000000000010000000000000000004000000000000c000000000000000000000010000000000010000004000000000004000000000000000000000200000000000000000400800000000000800000000006000000000000400100016000080000000000000051080000000000000000000001100040404000400001a000800000000800000000200808400400004010000000100008000000000000000000000000001000001900000000000002000000000240000000000001000000000002000000000001000000100000000000044000000000041000000000000000005080000019008000000020400040000020000000000000000000000000000200400000004000804000000000000002000000004000000240000000010001000000800080000000048000008000081000000008000008000120010000000000001000010000001000000000080000000020000000000000000402000000000000000001000000100000000000000100000000000010000020800000000000000000000000000001000000000100000000000004000000400000020000000000000000008000000800000000000000000000000000034000020004080000000000000004000000000000000000004000000000000000000400000000000000000100000000000200000000000000000000000000000001000000000000000000060000000000042001000014000000000000000000000000000000100000000000001000000000000000c0040000000020000000040000000000080800000404000000000800000000000000008000022001000010000400080000000001001000000000000800000004000000020000012000100040002000004000000000000000000000002000000000000000200000000000100000000000000000000004008020000400000008110002010000000000000001000000000000000000000000000000000000000000810000000000000000000000020c000000020000000100000084400008000000000100000004000000000000000000000000480040000800000000000000200000000000000000000000000000000000000000001001000080000000000000008000000000800000000000000000200100000000000000000000020000100200000000000000000000000001000000000020000000080000100080000000000000000000201000000020000000800000000000000000000040100000000000000000000000000000000400000000800000020008000000400002000000000001000000000004002000002000000400900000400000000000020000002000000000000010000000004000000000000200008100000000c000010008001004000000000000000000000000000000000000000000800000500020000000000024c0000000000200100000000004000000000000002001000000000008000020000000000002000000010000000002000000000000000000000000100000000000000000080820000004000080000008000008000010028000000000008000000020000000000000000000000000000000100100000000040000002000000400000000000000000000000080000000208000000000001810000000400000001000000100020000002000000000002000000008100000000100000000000020000c00010000000800020000000000000000410000000000000200000000010000000022000000202000000000000000040000002400102020000000000000400000000000040000000000000040080000402001000000000404004000000000001800000008000000000080400000000001000008000800000000000000000000004000010000000010000000000002000000000000100004000000000001200042000000000080000000000000000000000016000000201000000000000008000008000000000000044008002000204000000000000000000020000000000000002100000000080400000040000000000c00010000000000000000004000008000000000000002000000008000000000000000080000000000000000000008000000000008000000000090000000220000000000220000000000000040201000000000002000000000000a04000000000000420000000208000040000000000000000000000010000000000000100000000000100400000400000400000001000080008018000000004000000000000000008000000000080008000000400040800000000000010000000000040000000400000000800000128000000000010000000004000001000000020000000000200082000080000400408040280000000080040000200000000000000000000100200000004000000000200000000400200000000000000000000000001000000000000000040002002000010000000000010000000000020000000000000100208000000000000000000000004000000000001000000000000000000000080010000000000000000000000800000000000000000052000000080000000002000000042000800000000000000000000004000000040000000000000000000010000000000000000400000000000000000000000008000010000000000100000000000008000000000000000000000000800004a100000000000000100000200000000002400000100000200002000000400000000000000000000000000000002000000000200000000000000000000001000001000000000000000000000008000200000002000000000000000000000004000000000000000040010000080000000000000000000001808000000000000400040000020000000000000880000000000010000400800000000001000000000000200000000000200000000000200000100000000020000000000002000000020120000000800004000000000000000000000000000000000002000000000000080000008000000000000080102000804000000000000100010000010000040000000800800000000000000000000000000080400000000000000000100020002000000000000000000002c00000800000080000000000020000004000408000000800000000000000000080400000000000000000000000000000050040000800001000000000090400000004010081000000000000000000080000000000000100000000080000008004000020000000200000000000000400080000000080000000000420000000000000080000020000000000000100001000000000000000010004000000000000000000000400000000000002000000000000040000000000000000000801000000000000000000000000000000008000100000000200000100000200001040010400200800000040000000000000000000000000000000004000000000000000000000040004000000002002000000002000000200000000040000004100000000000000000000200000058200000000000012800000000006000000080000000001000000000100000000000000000000002000000000000000000000014000000000000000004000008000010000000400000000100800000000000000000000209000000000200000000000000000000000400000000000001000000000800200000001002002800000000400000000400000000008000008000010000000000000080000000000000000000000000100000200000000000000000080000000000000000000000300000000000800000000000000000000000200001060000000000010080000000000000000000000000000000000000000000002000000000000000000020004010000000008000000002000002000041000000000010004000000000000820000020800000000000000000002000001000000000000000000000000000000000000000000000000004000080000000000000000400000004100000000000000000000000000200000000000000000000000108000000000000000000004000000000000000000000000000000000013000800000000000000000000200000000000000008000000000000000008000000000000000001000000000000000200000000000000000000000000081000000220000400000000000000000000001040002001000200400000000488050004000000000000000000000a0008000000000000080040000000000000010000060000010000000000000000000000000000800000010000000002000000008000800000004000000000000000000000000800000002000000000000000000004020000000000000000000088000000000000000000020000000080000100000000000020000224040000000000000000000090000000000200000480000000080080000002200000000000000000000000000000200000000200000000000400000000000000000008000000010004000001000004000000004000000400000000000000000100000000008240000000000000000000500000000000000000000004000000000000000000000810000000000040000000000000000000820180001000000000000000000000000000002000000000000000000000000000400000000400000020000000000000000000000000080000000000000001800000001000000000000000000000040000042000002000000100080000000100000400000001000000000000000000000008000400040010000000000000000200000000000000000000000000000000000000000000000000100000040000000010000008000000002002000000000000202000000000000100004000002000000000000010000800020000200000000802000020008400000001000008000000000180000000000000000008004000400000000000000000000000000000020000000000000000000000000000000040048004000000000000000020000000100004000000000000000000000000080000000000000000000000000000000040401000280000020000000000000000000080400000000000400000000004004000000000001000000000000000000000000002000000000100000004000400000010000000000000000010800000000000000000000001000000002000000000000000001000840000000000004000800010000040000000000200040000028008000000008000000000000000000000000000000000000000000000000000080008020000004000000000000000200400000000030000000000020200000400000000000000000000000000080001000000000000000800000000000000028800000000000000000000000020000200000000000040002080000000000800000000000000000000010000000000000000000000000100030800080000000000000000000020000800000000040000000000080000002000000210000000000040000022008010000000000000000000000000000008000000000008000000000004000000000000010000000200002000000000000080000000400000000002000000000000000000000000000000000000008008000000000000000000000000000000020000000000000208000480400000002000000000000000000000100000400000000000010001c00002040000000000200040000002008000000000040000000000000000000100000000000040000000000000000000000000000400000000000000000000000000000000000000001008000000000000000000000200301000080040000000000000010000000000000000000000000000000000000000000000006020400000000000040000000000000008000000040000000000000000000000000000000004000000000000000004000100000000002000000000000000000000080000000000000000000010000000000000000000010040000000020002000000020000000000080100000088000000010000000000000008000000000000000000000000000000000080000000000000000000008000000000000002000000000202000000000000000000000000000000000080000000802000000000000000020000000100000000000080000c0100000000800000000000000000000000000400000000000000000000000000001000000000000200400000000000000020000000002000010000000000180000080000800010004000040000000000000800c1000000000300000000000000000000000001000040001000000080000001020000000000000000004800000000000000080000800000000000000000000000000008000008000000000000000000000008000008000000000000000000004804000000000000000000008000400080000000002000000000000040200002000000000000000000000004000100000000000010000800000000800000000000000000400000000080000000000000000000000000000000000000000000000080000000400000000000001200000000000040000000000000000800004400000000000000008000000000000000000100000000000000010080020000000020000000000000001c01000000000004000000000001000000000010000000000000000000040000000002000800000000000000000000000020000000000000000000000008000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000004000001000000000000000000000000000400000000000000000000000000040020000000000000400000010000000000100000201000000000001080000000202000000000000020000000000020000000000000000000000080000000000040000000000002000000010010040000000040008000000800000000008000004100000410440000001000000000400000000080002040000000000800000000200000001000000000000000010000000000000800000000000040000000110000000000000200000000004000000000000000020000000000001002020400000000080000008000000000000000000000080000000000040450000000040010000000100000800000000000000000000000010001400000000000000004000000000000000000000000000000000000000080020000400008004000000800220000000420000100000000009000000000000000000000880200000000000000000140000000000000000000000010008000000010000000800004000000000000000000080200000001000000000000000000000000010400040400000040000002000000000000020010000010002000040000000010800000000000000000000004000000000000000010004000000000000000008080000000000020000002000040000000000000001000000000000000000000000000000040406000000200000011100000040000000000000000001002004000000000000040000008000000002000000800000084000000000100000000000000000000000400000100000000000000000000000000000000000000000002000000010004000080000000000410100000000400020000000000100000000000000100000000001000000004000000080000000000008000000020000000040000000200000041000000000080008000000000040000010000004020000140840000000008000c0000000000040000000000000400000000040000000000000080000000001020010008080000000000200000040000020800000008400100000000000001000090000000000000000000000100000202000000040000000000000008c0020000040000000080000000040000000000820000600000000000040000000000101008002080300200000001000000000000100080000100000000000200400000000000000000800000000300000000000020000000080000000000000200000800800000000000000000001002080000c800000000004000000000000008000201000000000000000000000000000000000000000000000000200050200000000c00000000000000000000000000000002000080000100000020000000400000000100080000000100000002000000000008800001000000000000080000000000000000000080000000080000000000000080000000000000400000000200000000400050000010000001000000000000000000000000120108200000800000000800000000000000000000000000040101000000000000000000000000000000000000000000000000000a0000000000000000020000000000800000000000000000000002000020000000000010000000000400800000002000000004000000000401100000000000080000000000000400200100004000000000400008000000000120000000000000000000000400000000000000000400000000800200000000000010000000080000000000000000000000400000000020040000400600100000020000000000400000004000000000000000000000001000000000000000000002031000000000000200000000800200000008000000001810802000000000000008030000000000000100000200000000000000088000800200000002000000080008000000000000800000840000000000000000000000000000000000000000000000000000000000001100000010000004000000002000000000000000000000000000010000000000000800000000000000010001000000000000000000800104000420000000000000000080a80800000400000000000000000000020000000400000002000000000100000030008100400000000000080000000000000000400400000000000000000001100000801010000004000000000800000000008000000000200200080000000000018000000000000000100000000000002000020100001000008000400000000000080010000000000004000000000c020000008001000080000000000000000000001000100000000800000000840000000000000000000000000800020002208800000000800040000000000000a00000000000000000000028000200000040008000000000000000000000000000001000000000001000000000000000000000001400000010000000400000000400000000000008000000000202040040000000000000000000000000000000000000000000000000000040000000008000000000000000000080100001008000000000000000000000404000010000400000000100000000808000000010000004000000000000800008000002000000008080000000000080000000000001200000000000000000000000000000000004000000108000000200110000000000004000000000100000000000000200000000020108000020000000001000000080001000000000000004000100000000000000000100000100020000000000020000400000c00400000000008200000808000000000100020020240000000c08008000020000000200000000000000000000000000000000000000004000000100010000000000000000000000000000000000000000000000000000000000000000000001008000400000008010000000000000040000000000000000040000000000000000000400000080000100200000000000001020008000000000200000000000000800000000000000000002000008000000000000000000001000000001020200000000000000000000100000000000000000000000000100100000000040410000000a0400000000000040000000000000000000000004000000000400000040000000001000000000000000800000000000000001002000000010004000002000000000001000000000000040000000400000000000080000008024000000101000000002000000100080100001000000000020000000080000060000000000000000000000006008000000000020001000080000000000000000000000000000000011000000000020000000000202000000000000000000000200010000006000000000000080000000000000000000000010000000000080081000000000000000000800000021100000000200000000200200000000002000100000800000000400004002010000000000000000000000000000000000000200000000000000200000000840000000400000004000000000000000008401000000000000000000080000010000000200008000800000100000000000000000010000000000000000000000040480880010020000000800000010000000100000000000000000000000001800000000002000000080000000000004000810000200000100000000000000008000000000000000000080000000000000000002180000000008080200000000004040100000000000000000008001200000000000000000800000000100000000000000000301000001000000000000000000000000000000400000000000010000008040000000001000800080000000000000000000000000000200000000000000000001000000000000000000200000002000000000000410000000000000000000800004008000000000400200000000000000000000000000000400820000000800000000000000000000000000000810008000000000000000000020000000020000020100000000000804000000000000000002000400020000000000400040000020000000208000400000000000000800000000000000000002000020000000010000000002001001100000000010c000000000040000000040000004008002000000000000000800000000000000000020000010000000080080000000014000000080001000800000000800000000000000000000000000000000008000000000000000080200000008000000000200000000000000000000100000006000000001000000000000000200000000080420800000008000080000000000000a01000000000202200000000000400008000000000004120000000804000004000000200000000000000000000000000000000000000000040000001000000008080001000800000100040000000000000000084000000000000000020000000000010000000000000800000000000001000000010000000000000010000400000000000408000000000000002000000004180000000000400000000000000000000002000000000020000000008000400000010000000000000000000000400800000000000004004001000800000000080040000004000000200000004000000000000000010000000000000004000000000000000000000000004000000000000000000001000200800000000000040040000000000000001000000002080120000000400100000000000000000000400400000000800000000c0000010000200002000008000020000000000000000000000000000000000000080000000800000000000000000000010000040000000000000000040000200000800000080000100000100400000000120000000000000000440000000001000000000000200000000100000000000000000800000002000000000000020000000000020000000000000000000008000000000100004000000020000040c004002000000000000000000010008000000000020000000000001080000000000010000000000000001400000000000000000000200000000000000000040000000000000000001000000000000000010000000000000000000020000040000000020000000000000000000000000000000004000002000012000000880000100000000000000000004000000004802400004000002008000000000001000000000000002000000000000000000408000000000000801000000000c00000020000000100000000000000200000000000044800000000000100000000000004000000000000000000000000000200000000000000000000000000000001000100005000000000200000000000000000000014200001000000080000000000800000000000100000000008000400000000000000000000000004004000000000040000000004000000000000000000000040000000400040000000000000000048400000000000000000000000000000000000020000000000800000000400400000020080000820000040000020100001000000000000002400000000000000000000001004010000400000000002000000020000000000000010040400080000040000000020800800200000041000000010000000000400000000000000030000000020001200000000000100000000200000000000000000000000000080000100010080800000000000000000008000000004000000000300000000000010000020100000004040000000000000000000000040200000000000000400400000000002010000000000040000000000000200010000000040080000010000000000000000000000300000020000200002000000008000000000040000000000000008002200000000000000000000000000000080040000000100000000010200000000000004000000000000000000000000000000000000000000010000010000000000030400000000000010110000000000400000002000000000400000001000001000000000010000400001000004000000000200000020000800000c00000000200000000000000000000001000000000000000000580000000000200802000000000008800000000480001010080000000000000000000000000000040000000041000014400080000000000000000200010000000010000000000000800000000000000000000000800000000004000010000000008002000000080000000000000080000200000000000000000080000000000000000000000000000000000100000000000000000000000000000000010000010000000000000088100000000000000000000000000000000000000000000001000000061240010800000000000000000000000000000000000010000800000000000002000000000000400000000080010000000000000000400000000000000003400000020000000010000000000000400000000000000000000000000040000000000000000000020004020000000000000000000000000030002000000000000000000000000000000001002000000000002000002000000000000000080000010000000200000000000400000080000000000000008080000000000000000000000100000000001000000000000000000000000000080000008200200000000000000008006800000000010112100000000002000000000000000000000000008000400000400000000000400000000000000000000000002000000000060000040080040000000000000002002101000028010200008000000000100000080010000000000000000082000010000000040000002000000000000001800000000000000000000000000000000000000008000100010000000000000000000000000000001008001000000000804010000001000000000020010000000000000000004002000000000004000040000000000000000028000000080000000000020000000000000000000400000000820000000000000100000208000000000000000001000000000000000180000000200011000800000000000080040020000200000800008000000000000000000020000820000400000000000000020000002000000010008c0000000000000020000000000000000000100000000002000000000002000000000000001000040800000000000000000000000000000000000000000400010000000000000000000060020000000000000000000000040000000000000000000000401000000000040000010000000000004000000000800010000000000000000000002000000000000002000000000000000000000420002000000000200000020000000000000000000c20000100004800009020080000000000000002084080000000000000000020000008040080000000000000000000000000000000000000000000000001000000000001040004000000010000000000000000000002010000000000000000000000000000000100000000020000000000000008000010000004000000000000080000000000000000c0000000000000000000020000000000002000010000000002210038000800002000000000000000000000000001000000020000000002800000000000000000000108000000000000000000000200000000000120000000000004002000000000004000000000000010000010042000040000800000000100040000000000000000001000000000000000000000000000040000000000000000000001000800100000000002040000000000000000004100000000000000000000000000000000000000000000000000000000400020020000000080000000000000000020000008000000000000000000000100004000000000004040000200000000040000000000300002800000400000000000020000000000001000000000000042000000000000000000200000050000000000020000001008000000000000000000200020000000800000000000000000000000005000101000200010000000000002000000000028100000004040000000000800000000000000040000000000000000000100200000000000020000200000000000100000100000040010000000020080000000024000000100000000000000000280000000002200020040000000000000004000000000000000000010000000000000000000010000200200000000001000000000000000000040000000000010020000000000000000000000000000000000000200000000000400001000000080000002080008000000000008000100000080000000022000000000000000000000000000000000000008008000008000000000000000000000108000000008000000100000000000080000100000000000000000000000000000000000000180420040000000000000000000000000000000a0008000000000020000000000200010000000000000000000090000000000000000000000000008800000000000000000000000000000000000000004000000000000000000008000000000020008000800000000000800000000000000000000100080000000000000020000024000000800000001000000000000001000000000000000000004000000000000000000000000040000000000000000008000000000000000000001000000800004000000000020000000000000000200010210020000004080000000000000010000000000000044000000080020202000000000000000000000000000080000000000000000000000000000000080000000000000020000000000000000000000000000000004000008000800080000000000010000800000000000002000000080100000000000004000000402100000000000200200008001000000000000000422000000000020000000000000000008000000000000000800000001020880000000000000000c00000002000000000000000000000000000000000000000008400100080000000000000000000000000000000400120000000001000000000000000000400000000000002000100000000000000000000000010000000230000080000008000000000000000808000000000002002080000002100000000002000400000000000000000000000000000000000080440000004001000002000000800200000000a0800000000108000400000010000100000000000000000000000004000000000000000000004000000000100000002000000000000100104004000000000000040020000000100080000020000000040000000000000000000020000000000000000000000200000000000000000000000800000010000000000000000000000c400000000000000080000000000000000000000000400010000000000002900000000000000000000000104000000000000000000001000100008000000000000000000000000000000000000002010020800000000000040080000000000011000000000400000000800040000004000000000000000000008000008002000020000000000002000000000000000800080000000000000000000000000000000000000400200200000000040010000000020000800000000000000000000000000000000000000000000200002000040000000000000000000000000000000000000000100000000105000800002400000000000000040000004000800000000000000000000000002300000000000000000000000500000000000000000000040000042000000000200000000000000000000400000000000000000000008000000000100000000000010080400000000000000000010000000000000000002000000000000000000000100002040000300000000000000000000000010000000084000000000000010000000000000082000080000000240010204000000000000000040080002000020000000004000110000002001000000000000018008000000000000000200004000000000000004080100000000800000000040000000010000000000000000000000000000000000000000000201000000000010000008000000000000800400000000022000000000000400000000a000000000000000022004000000800200000000a00002000000000000000000008000004000400000000002000000000420000000000001004440000000200008008000004000000000000020000000000010002000400000000000000002000001000000000000000800000006080000000000010000000000000000000200000010040040000006000008000000000000000000000008000000000010000000300000000400000020000001000000000000000000008000000000000000004000001000c000020000000002000200000000002020010000000020000004000000000000000000000008000000100000000000000000004000000000005000000000000000000000000010000000002000200000040000000000000010000000000000000000000000000000000810000000000000000200000000000000000000000000080002000000000000000000000000200000021000000200000000000000000009000000000000000000000000110000000000000004000080000000000000000008000000000000000000000001000004000000000004000030000000002000208000008008010000000000100000000000000000000000000100000000000008000000800100001010000004000080408000000000000042200000000000000000800000002810003000020000000000000000000000000004000000002000000000000000000000000004000002002000000004000000000000000000048000000400000000000400000800000000000040000000000000000000000000000000000000000000020000001000000000000000020000010000080000001000080000000000000000010000000010010000401000000080000010000000000001000000000000000000000004000000000020000000000800000000000000100004000000000000000000000000834400200000000000000100000000000020400000000100000000000000000001000000000000400000000000000000000000000000000000200800000000000040000000200000004801000000400000000005000020000000000000000000000000000208800000000000000000004000000010000000020021000240004010000020000000001100000000100000000000410000000000020000000000000080000000000018000080480000000000080a00040c0000000000000000000000000003000000014000000001000010000000010002000000000005000000000000000000000000100002000000000008000012000000000000000000082010000000000820000000000000000000000000000204000002000000000020000000000001000100000000080000000080000000003200000000000104000000010000c1080000000016000001000000010000040000000000400000000000000000000000100000800000000000004004000000040000000000000000000000000000000000000000840a020080200000000080000000400000000000000000000006000000000800000000000004000000010080002002000000000000000000080400000000200800000000000800002000000000000044000800002040100000400040000000000000005000000000800000000000000000000800000000000000000000000000000002000408080000000001004020000000200040001000200000000000020000000004000000000480000100000000000000000000080000004000080000000010000000000420002000009000000000000000000000000808420000008000004004000020000004000004000000000008000000800040000006840000001000000000000000004100400000400a000000001040000041000000000000000000000800400100080000000000000000000000000000000000000000000200000000000004000000000000000000080000020008000000040000000000000410000000001080000000000200000000000800000000000000020000000010000800000000000080000820000000000000000020000000000800008000000000000020020000800004000000800400000080000000000000000000840040040002000020002000000004000004000000000000000000001000800000000000000002000000004000000000000080080004800000004000000000000000040200000002000000000000000041004080000401c0040000000000000000000002000000000200000000800000000004000000000000000400001900000000000000200000000000000000000000000001000000000000000000000000000000000000002000000000000001000000080000000000020000400800000000000002000000000000800000000200004000000000000000000000000000002000004001000005000000000000010000000000010000000019000000000000100000000000000200000000000000000000100000000200120000000000000000000000000000080000000004840000000000400000000000000000000000001000020000000000020000000000000002200000800000000000000108000000000000000000800000100020400000000000000000000000020008000040000004000000400000000000000000000000000000000000000000080000000000000000000000000000000000002000000800020000200010000001000000000000000200000004002020000000008020080000400000000000000000100000001000000002004000000000000000200000000000404000000001001000020000000000000004200000002000000001200040000000000000000004005004004000000020000002000000000000000000000000000000000000000000002000000000000000000800000000020810000020000000000000000200100100000000800000040000000008200000000000004040000008000000000000008000000040000000000000100000000000008000000000000000000022000000000000800000000000020000000800000000002000100000100000000000040000000a00000000080000000000000000000000104004000000000000000000000408000000000000000010000000400400000822000000000000000000000000000000000000000020820110000000000000000000000000000003040000000000060810001100000086000000000000000000000000000000000004000000000000000000010000000000080080000000000000000400000000000800002000080400000000020004000400000000000000000000040000200002080008000010001000000000000000000440000000000000000000000000000000000010000000000040000000000000000000208000000000000000000000000000200000000002000000000200000200000000001000000000000000000008004004000000200000000000000100000020000010000000000000000200000000000000080000000000000000000040000800000000000000000000000000000000000000000000021000000102000000000000000000000000000400000000000080000000000010000000000020000000180000200010000000000000004000000100002000000000100800020200000000000002200000000400000000200000000000020000000000200010200002080000004000000000800000000800000040000000000000000000008000000000100000000000000000000000008000000000001100004000000008000000000000000000001000080020000000000001a00002000000202001000000000400000000010000004000000000000004000000000000000000000000000000000000000008010200000010000800000008800000000000000000000010001084000402000000000000008010000000000000000000000000002000000000801000000040000004000000000000801000000000010000000000000000000000000000000100008000000010000010000000200008002004008000000010000100000020000000000020000014012000100000000000000000000004100000000000000001000401000000004800000800000000000000000040000000400000000004000000001000000000002000000000020000000400000080000000200000008000000002000004000000000000000002000000900004012000000000000000000000000200000a0000000000100040000000002000000000000000000000000000000800100000000000000000004000000000004010000000800000000000009800000010000000000000100000000000004000000000000010020000004200000000000010000000000800040000000000400000020022080000000000000000000000000000280000802000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000040000000008200000000000040000000200000000000000000000000080000000002000808000000020004000000020000000001000000000000000000800000004000002000000010000001000002000000080002002000000040000000000000000000000001000000100000000000000000040000001000000000000000004002020000000800000000000810000000000000000000000000100030008010000000000000048000000000008000002000000080400000000000000000000000000000800000000040000000000000000014000000000000020000000000000000000000000000008000000000000000050000010000000200000000000000040000000800000000000000004000200000104020000000000010001000010000000000000004000000000400a00000000200000100000000000000000000000000000000020000000000000400000200100000400030000040000000020000000000000000080000000000121020000000000200000420000000000001800000100000000400000000000000000000000840000000000040080000000000000010010400000010000000000000001000000000000100000000000000000000000200010000000000001000000000040000000001000000000000000010000000000000000002600000000000400000000008000000000000000000000080000008008000000004000000000000000000000000040000000000022000010000002000001200080000000040000040000004800000000001004000000000004000000000001000000000040080008100000100000400000000004000000000000000400000080000000000000000000000000000000200004000000000000000000010000001000000000000000000000000000000804000000004000000000021401000000200000000000800000000040000008000800000000400002000000800000000010010000000000000000000002000000000000000080004004000000000400000100100000200000000000000000000004000012000001100000040000000000000000001000004000000000000020002100000000100040000000000000000000000000020004400802001000400080000000000100040000000000000008000002822010000000000008000000000001000000000100000000200020000000000200000000400000000000080020000000000000200048000000000010000000000000000000000000000000000060000000000008000000000001000000008000080000000000848000001000000008000010000000200000000000200000000000080004204000048000000400080024000100002000000000000080000000000040000020000800000000000804000200000010000008000000000000002000000000000000000000200004080000008409800000c00020000000000004000008000000000000000000000000000000000000000000000402000000400000000804000080000040000000200000000000000000000000000000000000000008000000000000200080000000000000000001020004000080000000000000000000000020800000000000800000400000800000000000000040000000000004410004010000000000000000000000000000000000002008000000008008000000000000000000000000000000000000080000010000000000002008000001000008000000000000008000000008000000000000000000200004000000400000080080000008001000080400000200000104000100000800104409422000000000080000020000000000000000240000001000060000000100000200040000000000080008004000000000000800000000000800000000010000000000000000001000080000000000020008800400000000020000000200000400000000000000000000000000000000000800000000088000040000000000000000020000810000000200000010040800000080000000022000000000000400000800000004c0000800000000000000000001000400010000000000000000000000000000000000020000100800000000000000040000002000900004400000000040002200000000000000000000000000004000000000000000008000010000000000040000000000000000000000000000000080000000000000020000000000000000002010000000000000000000000000000010000000000004000000000000000000000240000000000080000000000400000040004000000020000000040002014000000100000000000000080002000008000000110000000000000000000000000000000004000000000000000060000000000200200400000804000000100000000000800000000000000100000000000000040400000000000000000000000000014000000000100000000000000000100000000000020080000000000200008002000004000000000000100000000000000000000000000000000000010000001000000000000000000000100000000000010400000800000000000000a000200000000000810000000000200000000000020000000000000000400000000000001001000000004000000100000000000100000000000200000010000000000000000800200000000480040000008000000020800004002000800002000000000000002000014200000000000000000000000000000000000000040100200000480000000800000000000200001200002000000100400000000000000000010000000080002000010000000010000000000000000000001000000100080000020000000000000000000000000000000000308000000000100000000004100000000000000000000000000000001200004000100000000002000301010000000008000048000000000000400000000000000040000800000000000000008000401020100000000000000000010000000000000000080000080080003000000000000108000000000000102000000000000000000040000000000000100000000000021000000000002010000000040020008000000000000800000400000000000000000000000000000000000004000a084004000000800000200000180000000008020200000000c00400010000000010000008000082200001000060000000080000000200000000000000800000040200100000000000000005000000000800000000006000000000000020020000c000000800000000000108000000000002000481000000040200800000000800800000000000200000000000200000000000000800000040000000000080000002000000000000000100000400000000488000000000180000000000000000000008000000000000000010001000010000008000000000000000000000000010000000000000000000000040000060220400080000000000000000000000000000200000000000000000040000000000000000010020000000010000000000000000000004000280000000000000000000000000000040080080800000000002000004001808000000000080000880001010000000000000080100000000200000200400000000004000040000008200000000000023000000000004000000000000000000000200000000000000000000000100000000000000080000000000000000000000000000008000000600008000001000000000804400010000000000002000000000000080000040000800000000000000000000800104000000000110040000000042000000000008000c000000000102000000000000000008200000000002150020020000400001000840000000000000008000000000000000000200a00040000004000020200004010000100040000000000000000000000000000010000000000000000000000000000000080000040000001000080000002000000000000008001000010000000000080000000000000080000100000000400001000000000008000000000000820000000400004000010000000080000000000004000000400001000000100010000000000001000000200800000000000000002000080000000020000000000400200000000008000000000000002000000400000020000000020020000000000400400000000000900000000010000000000000000000000000000000000000000000000000000000040000000000020000600000000000002000000010100020000001000000240000000080200100000000000000000000040000000000008000000000200000400000100048020000000000000000000000000004000000000000010000000000002000000000002000000000000220000000000a00080000010000000000000000020000000000000000804040400000104000440200000000000000000000200000000000004000020008008000000080000000000010000002000000000040200801000000000004000010000080010800008000202000400000001200000000000000000000000001120100002008000018000040000000000000000000000d00000000000000000000000000000000300000000000000001000000000008000000000000000008000000000000000000000000000000000040000080040000000000000000000000000000000000000000004000000030000000000000000200000000000000000000000000000000002104080000000000200000000020004000000008000000000000000000000000000000000000000000000000000000400000440080000000000000000000000080100000200008000000000000002002008000001000000000800000060000000000000400402200000000000000000000010000110000000000020000000000000001000000000200000400000000000100081002100000000400000000000000000000020000100000000000000001100000000200000080004008000000000000408000000000000000000000000000000000000000000000200008000000000000220000000000000080020000000200000000000000020000000000000000002000000000400400000010000040000000000000000000000000080000000008200000000000020000200000000000200000000004000000000000400000000000200000008000004020010040000000000000040040010020000000000002000000000000000100000000000400c0000000000000020000000000040000000004000820000000000000000010004000000000000000000000000000000000000040040000000000000000000000000000000200008004000000000480000000000000001010080000000000000000000000000100000000000008000000000200000000001000100000200000000200000000000010000001000000082001100000000200000000000000000000000010002000000000000800000000040000000000042000401000040000000000000000000000000020000000000000000000000000004000000000000000000000000000801008000000000810000000100000000004008000000000000000100400000000200000000820000000000800008008000400000000100000020000000000000000000000080021000000000000002001040400000200000040000020000000000000000000000400000000800000000000048100004000000400000000000000000000220000400080004800000000000100010000000000001000000002000000000020100000000000000200000800000008000800000000000000000000000000000000000000000020010000000000000000000000000000101000000000000000000c00000000008080000002000400000000000000000000800000000000000000001000800044000001000000000000200000000000500008000020000000000010200000000000008400089000000000000000012200000000000800300000010000000000000800000000102000000000000100000000008000000800000004000000800000000001000080202080184000000000820a00000000004040004000000000008000000000008020000000000008001000000104000000000000000004000000000808000010000000020000000002000080008000002080000000000000000000000000000000000000000000000000000000000000410000000000000000000000020000200000100000100000001000000000000200000208000000000000080000000800000200000000000000020402044001000000000000000200008000008000100000001000000400000000000080020000000200000000000000020040000003000000244002020000081000000000000000000000000000000000000000004000000400000000000000000400000000080000000000001000200000251002004000404000000000000400000010200000400000000000002000060000000000020000100000000000000004000000000400000100000000000000000000002000000000400240400000000000200000000010100800000180000100000c0000000020000000000000000200000000000000000000000000000000000400000000002041000000000000000000000000000000000000400000010040000000000000000000000000000000004000000000000080000000000000000000100000000000000000000000000000400000000004000000000000001001000010000001000440420080000004000000000100000020200000000000002002000000012000800000000600000000000000000000010000000000200000000800000000100000000000000002881020000000000000000000000000000000010000030000402004000000000000000000400001002000000000000000000000000200002000000000800008201000100001000000000000000000000000000100000020000010000100002002001000c0000000008008000002000000000200808000400000006100040000000000000000220000003000000000000010002000800000001000000100000040000010006002000000000000000100000000000000000000000200000000004000000000000000000000002000100008000000000000000102000000000800000840000000000000000000020000000402000004000000000000000000180880000000000000220000000000000000000000000000001000008000004000000000000000000000400000000000000000008000002000000000200000000000000800000000000400083000090400000000000000000100000000000000000000000000020000000200000000000000000000c0041000000000000000000000000400000000000000004000000400000000000200080008000000000000082000000000000000020000000200010000000000001000000000000000080000000000000000000008000008000000008000020000900080004000000000080000000000200000010000000002000000200000000000000000000000000000000020001000000000000000000000000000000040000000001000000000200000800000000000000000000000002400000000004000008000000000004000000000010000000200200010000000000001000000800202000000000001001000000000000000000010000000000000004000080000200000010000000000000000000008000800000000000200000100000000000000000100000000000000000000000000000000000000000000040000000008000000000000000000000000000000200000400000400000000000000000000000000544400801000000000000000000000400000000004020000008000000000000000000000002000000200000000000000000080100400000000008048000000000840000800000002008102080000000000000000001000000000000000004010000000002000000000000001000000004000000008000030000000000000200008000000000000000000000400008000000000000000004000218000000110004000100100202000040014000000000000000000005800080000000000000000010000000400000040000000000001000000000800000000000000008002000100000000080000000001000002000140000000000000000000010000000800000010000000000000000000000000000004000000008000000100000000000020000000000000000000000000100000000000000000000000002000000000200080000000080000100001010000000000000002000000000100000400020008001000000000000000000000000000008000080000020001000002000000000000000020010008000000000000000400000000000800200000000002000000000000400000000000000000000000000020202000000000000000800000000000000440000000800000000000000000000000020000800000000000000400020102000000004000010000014000020000104000000020400000000000000000000800000000000042000000000000009000001000001000000001010800000040000400000000000000000000001000400000000000000000000000040000000000000000000000000000010000000000000000000000000a0c03600000800000000000000000000000004000000000000000000040000000100100000008002000000000000000000100000000000010000004004000000000400000080000000000000002020001001000800000000000000000000000004000000101000000220000000000000100000800000000000800000000800000000000000004000800000002010000000000000040000000000000000000000400000800001000000000000000000800000000000000000000000800000000000000000004000000000000000000000080000000000004000000000100400000000000000000000000000000000000000000000000000000000000004000000010000000000000000000000000000000001000000000000000020000400400000000000000000000000000000000000000400010000000000000200900000800200000400000002000000000000000000000040000008400000000000000000008000000000000000400000080000000000002000000000400000200000000000020000000020100000000000000000002400008000000020000000080000000040000000200000000000000000000000000000000000400080000000400012000000480300000000000900000000000000000002000001001000000000000000000080000040000000000000800000000000000000105000000000000000000000000000000000000000000000004000200000000000000000040002010000201400000000040000000000000001000020000000000000000000000030000000000000100000008000000900000000000000000000000020000000000000000000000000000010000000000000000000080200000004042000010000000020000000000010004000000800200000100000000400040010000000000000001000000010000000000000000000008010200000020000000008000000000000000880000000000080000000000000000000000000000008000000000080000000000000004000000000000000000000010000020000000000000000000000400000000040080000000000000000000000000200200100000024040000000000000000200000420000000000000000000000000000020020000000000000000200004000000000000000000000000080000000080000010000100000000000808000000000000000000000000002000200000000000000000000000000000000000020200000000500000010000c020000000000000400000000400000000000000000000000400000010000000000000000000100800004000000000001000000002000000000800800000000000000000000410080000010008008000000000000000200000000000000000000880000000081800001000000000000200000000100000002000000000000000004000800000000000042000000000000400000000000000040000000000000001000000000200000000001000200000000400000000200000000000000000000001000000000000000010000000008000000000000800000000000000000000200000000002001000000000000000000000000000000000000000000000000000001000000000000000000000002000000000040000002000000000020001000100000000800000000000000000000000000008000000000000000000000200000000000000000000000000000000000040000000100000000000000000800000001000000000000000000000000000100000000000000000000000000000000000000000000000008000000000000080000000810000000000800000004000000000100000000000000000000000000000040800000000008000040000200000100000000000000000400000080000001000000000000000000010000000000100020a00000000000000001010000400000000828000000000004000400000000000000000010000001000000000000001000000000002100000000000008001001000001000000000404000000000000000000000000000000008000820010040000000000200100080000000000000000000000000800000000000000000000000080000000000005008000000000000000000004000a10000004010000000000000000002000000410000000100080000000000000000000200000000000000002000000000000400a000400000020000000000000000000000000000000000000801000000400000000000000000000000400000008000000000800800000004000300000004000000000080000090000000000200000080400000000002008000000000004000a080000000000000080060000001004840000200000080000000000000000000000000000001100000000800000080088000240000100000000000000800000000040000000000000000000000000000080000000000008204050001000000000000000008000040020000000000001400000020000000000000000000000040080000200000100000000008000000000000001000010000000000020000010008000000000000000200000000080420000200000000000000010000002040000001001000000000000000000000000008200800010600000000000000000002000000000000000000000008000020008000200000000400000800001200000100000008104000000000000900020080000000000000000000000000002000000002000000000040000000040004100010000180000000000022000c000000000002000000000040200000000000000000040000000044000000010000000000000000000000000400000000000000000000001200004000040000100004000000000008008000000200001000000000000000110000000000000000000000000000000000000200000000004000001000000000000000000000000000200000000000800020000000000000000000000020000000100000000000000840000000000000000000000000400000000102000040800000080000000000000000000000100000100084000000000001000000100000000010000000020000000020002000000102000008000002000040000000000000000000000000000000020410100000100000000000000008000000000000008000000000000004000000000000010000000008003010040000000000041000000000000000000000000008000000010000000100000000000000000000000004000000000000000000000400000000000000004080000000000400000020000000001080008000000000000000001000000400000000000000000000000100000000000000000000000140100080800000000200000000000000000100000000000000000000000000000080000001040000100000000000000000000000000000000000100000000000000400000000001000000000000000000004000000000000000000000400000000010000000400000020000000001000020000000000000800000000000000000000000000800000000800000000008000000400000000000000000000000000000080000080000000000000400000000000000000000000000000002030080400000000000408000000000000000000000400000000000000000000010004000000000000008000000000000000000000000000000020000010100000008008080000000000000008241000000000000000000002000000000000003000000001000000000000010010000000800000000000000000000002040000000000000000000100000000000000000000101401000000000200048000000100000000000000000000000000000000020000000200009000000000001000000000000000010000000008000000000000000000040000040104000100000004002000000000400400100000000000000000000000000000000400000000000080000000200000000001000040001000000120000420200000800000000c0000000000010000000400000000000040000008008002000000000002000080000000000000000800000000000000080040004000000000000200000210200008000000000002000000000000000002000000000000001040010010000080000404000000000000001000000002000000000000000000000002040000000800000008000004004000010000000000000000040000000000810000001004000000000002000000000000000040000000000000400000100000000000400000000000000010400400000000000000000001002004000000000000040000000000010000000010000020000000000000000000080000000000000004404000004800000000000040000000000000000000000000080020000010008000001020201001000040000000001000000000002000000000040c4000000000000000000000000020000000010000000100000800000000400000000000000004080000004000000000200100000000420000008800011000000000000200000080000000000000000000000000000000000800000020000000000000000001000000000000000000200000000000000000000000000000000000000000000000000000000000100010000000000040000080008000000040000800000000008008000000008000002000000000000000000000000400000200000000401000000080000404000000000000000000040040000000000000001000000000000100000000000000090000000001000200000000000000000000004000000000000000040000000000000000000000081000000000200000400000000200000000040010000000004000008804000000080000200000102000000000000000440000048000000000000000000008000000000008000400020000000000022000000000000000000000000000000000010000000000000400000100804000000000400000000000280000000000000000000002200080000000000800000005000100000000010000000220000000004000000000100000000000010000000000000000200000000000001001040000000000000000000000000000000000000000000000010000810000050001000008000000000000202080000000042000000000804200000000000000010000001000000000000000000001000000000000000000000002200020100002a0001000000000000000020000000002000000000000400000000000020000000100000080000008000000000000000000400000000100000000002040080000000000004000000000000000000002000001004000000000000020000010000000000000000008000000000080010000000002000000000004000000000000000000000800000200000000080000000000400240080008000020000000000000000000000000000000404000000000000000000000001005000000000000a08000200000000000200000000000000000000000000000000000000040002000009000400000000000000000000000000000000000000002000000000000000000000000000000000000000000000000801000000000000010000001000000000000004020000000000000008010000008000200000800800000000000000000008000000080000000000000000000000000000010200000400000200000000000000000000000440000000000000000000000200000000000000000000040002000002000004200100000020000000810000000000000000000002000040000030000000000000180002000000000000000000000000000000000004000000000000000000000000000040004000100000000000000000004000000000000000000100000000000000001000010200000400000080001000000000000000000408101000000000000080000000000000181000000400000000000000000000000008000000400000000000002000000010000000000000100000000000000000002000040040000008000100000000000000000204c001080000000000000000000400000008000000000000000000000000000000000000000010002000008001000000001000000000801000000000000000000000000000080000000000000004000000000000000001000080400000208000008000610000000000000051000800010000000000004020000000028000000001000000000000000000000020004002000000008000000001000000044000000000001002000200080010000004000000000000080102000000000008010102000000000000040500000000040000000000000000000000000001000000000000800050000000000000000204140000000080000000000000000000000000001400000400000000000000000000000000000000000000001002020000000000100000000000000000000000600000000002080002010008000000000004000000000000000200000000020000000000000000000000000000000000000000000000008000000000000008020000000100000000002000000400000202100020000000100000000001000000800000100080000000020020000000000000000200002000804000000000000000000002000000000280120000000000000000000006008004000010040000200000000200008000000004000000000000002000000000000000000800000000000000000000000020020000400000020000204000000200030000000008000200000000080001000000000004c00000000204000000000002000000000000000000002000080000000000018000040000000000000000000000000004002000100040000000000004100000000000020000000000000800000000000000400000041000000000000000000620000400000000000001000000000081000000000000000000000000000000000000002000000000000000000000000000000000001000020000002000000400000200006000000800000000000000040000000000000000080004000000040000000200008000000020000000000000000200020000020000000000000010000000000020000000000000000000000000000000000001000000000020000400004000000000000000400000000000000001000080000000000000200000000800000000000000000020010000000000000000000010000000000000002000000000040000000000200000080800500000000000000000801000000808010100000000000110000000002400000002002000000000002000000800000000201141080010200000000200000000004048000000000003000000000000000000000000000400000001000000400000000000000000008000008005001000002800002000000000004020000000800004000000000400200010000001000000000008000000040000200001000000000000000000000000008000010001040001008000000800000011000000000000000200000000000000001004004000020000000000002000000000000620000000000000000000000000000000000000800000010014000000000000000100000010000000000001000000000000008001000000000000000000200400000500000000000000000010200000000010001800800000000000000000000010000008000004000000000000000000000000000000020000000000000000000400000000000002004000010000400000000420000000008000000000000000002000000000000000000020000000000200000000001002082000000000000010000004400000000000000000000000000000000000040000000001000000020000800100000080048000000000004a000000008000000000008000000000000040030000000000000000000000000800800000000000000000000000000008200020000800000100000000020408000000000000001000000408000000000000000000800000020000000000000000010000000000000000204000000100000000000140000000001000000800000002000008000000000000044000000002002080000000000001040000000000010000000000000000000000000000400001000000000000102000000080000000000000000000800000040000000000400000004000000000000000000000020200020000004100000400000000000000200000000000000000000000000000000000008a00000800001040000000000200000400000080000000000400040000020000000000000000200000000010000000000400000000000000c040000000000801040000104000000020080000000000000000000000084000000000180000000000000000000008000000000000000000040000140080000000000000008000000000084000000000000002000000080000000020000000000000080000040010000800000000200000000000000000080000000000000000000000000000000000000000000000000800000004000004000000400000000001000000000020000000000000080000001000400000000000800000000000200000000000002000000000080210400400000002400000000000000000000000200000000000010000000000100000000000020000200000000000000400000000000000000011000004000000000000000000000000000000000000200000000002000000000000000000000000000000200001000000040010040000004000001000000000001000000400000000020000000020000000440000800040000000000000000214000000002000000000000000000000040002004000080000000200000000000000000000004000000800000200001000000000020000000000002000000002000004020000000000008002000001001000000000008000400000000000082802000001000000000000000001000002000010000000001000000080000000000000020000000000000000000600000200100000200000020000000200000800000000000000000000000000004080000000001000000040000000000000002000002000000000000020200000400008001000000100000000000001000000100000000408000000000000010000000002001200010000000000000400000000100800000000000000000000000000000000000000000000000010000000010000000000800000000004000020800008000000000008000040000000000000000000000020001000000000000810010000000020000000000000000000004000080000000000400000000000000004008000000000000000004100000040000004000000001000002000000000000000000000000000000000000000010000000000000000000300000000008000000090200000000010000000000000000000000000000000000000000000000000000000004000000000000000000000000004000000020000800020000080100000000004200000000000200000000100000000000040000000000000000000000000000000000020000000000000100000000000000000880200000040000000100000010000080000000040000000000408000000010000000000001100000010000000008000000000002000020000000200000001000000000000000000004000000c0000000000008000000000102008000000000040010000000000000080001000008004000000000000000000000000840000100800000000000000800000021000002000004080000c00000021000000000000000000000000000000000220000002000000100000000000000000000000002000000800000000000000000000100008000000000000000000000000000000000400100100001040000100000000000000408000000000000000000008040008000080000002000000010000040000000000000000000000000100004000000000000010000000000002000000000008000000000000800400000100200800000000000800000000000020000000000001000000400000000000080200000000000000080000000000000000000000008000000000000000000000001000000002000000000000000400000000406100000200200002000800100000004000000000000000001000000000000000800000000000000000000000c000000001000000402020000008000000800800004000000000000010000040100010000002000204000000000000000000000400008000000004000004010000008000000000400000000000000004000000000000000002000000000000000000000000000000800001000000000080000000400000000088000004000000200100001000040000000200000000400000000000000000000000000000000000000000000000000000000000000000000000200002000000001000000000040000000000001000000000000100000000000000010000000000000108000020040000000000001000400000000000000000000001000000064001420000000010000000000000000000000004000000000000004404000002000000000000000000082000000000000200400002000000240000000000000000000000088040000000000000000000000000000080000010800000000000000000010000000000000000200140000000200000020004004040802020080200060000000400100000000000800020000100001102000000000000000000004000000000400000000800040000000010000000000000000000000000000000000000000080001000404020000800000000000000400040004001001000008000000000000000004000000001000000000000040000000080100000080000000000000000000000000000080000000000000000000000000020001000000001200000000000401000204000000800000400001000000080000001000000000000080000000000000000000000000000808000000010000000602000000080000002000002000005000001400002000100000200180000002000000000812000000000000000080000000000040001000000000000000020000000100000000020400000000000000000001000200000010000040000080004000000000000000000000100000002000000000000000000800000008024000000000042000008000000000000000000000010800000000008000800000000010000000000000001000000000200000008000000000000000000000000000000020000000008000000000008020000000000000000000000000000808000000000081001000000000000000000100000000200000000000000200000000040004800004400000002000000004200400000000040000220000001000000000000000000400000000000040000000000008000000000080000002040000800000000020000000000000200000040000000000000000001400000000001100000000000000000000000000000000000000000020040000000000000000000000000000000000000000000000000002000000000004000000080000880000000000410800000000000400000800000000000000040000000000000010000081000000080800200100000100000000000000000000000000000000000000002000008000020200000000200000000000100400000000000100000000000000000000000000000000000800000000901800000008000000000040040000000000008008c00000000000400000000000000000040000000000000020000000000020000000000000000000408000001085000004000020040000000000000000000001000000000004000000000000410000200000002000000000000000000040000000000080204000100000000000000000008000000000400000202000000000000000000000000000000000100000000002000002000040000000400000000000040000000800001000000800000000000000000000000000000000100000002002000000800000000000000000000000001001008000084000000020010000000040000000000000000000803002000000a0000000100004000010100000000020000000000000000000000000000000000000000000000000000000000088080000201000000800000000090000000000000000000000000000000000000000000008000000000000000000000000000010000000000000000000800000000000000200800400800040400000202000000000000000000000080400000000000000000000000000000000000000004000000200200010001000000200020000000000200000000000080000010400000000000010000002000001012400000000000100000000000000000040200000000900100008001000001000000000000000000000001080084100414000000000000000000000080800000000000010000080000000001000000001040001002000000000001000000040004200000000000000000000000000000000000000800000000000000000008020000000000000201000000000000040000000004000000010000001800000000000000000000000000002000000020000404000000000000000000000800200000000000000000000080000000000000004100080081000000000000000040000002002400000000000020000200000010020000000008000000000000000a008400000000000000000000000040000800000000000000000000000100000000000000000000000000000000000202000040000020000000000000000000000000200004100008000000000000020010000000000080000000040000020000a400240080000000000002000100400000040000009000000000100000000000000400000000000080200000000880020000000200400040000800004110040000000080088800000000000000000000000800000004000000080000000002000000000000000000000010000000000088000040000000c00020880000000000000800000000000040008204000000000000000040000000010010000000001010001000001000001020040000040000000000048000000200000000000100800800080000002000000000000c000400000000001000a00400000004004000040000c000000000000000000001000000000041000000000000004000020000000c040000000004000880200000000000000000000000040000000040000000000000000000a002008000100040000000001000000000000000020000000048040000000080000000000000000201020000000000000000000020000000000004000000000008000200000008002100000000000000401000000000000000000000000010000000001000000010008000008000000000010000000000000000000000000001000000000000000000000220000000000000000000820000001000000000000100000000000102900000000201000000000000020400000000000000000000000000000000000000000000000000000100000000800000000000000000000800100008000001000000000000200000820000200100000000000400000000000000000086000020000000020000000000000090000000000000040080002008000400000800000080000200000900040080000000000100000200008120010000000000000000000000000000100200000000000100000000000000000000820000000000000000008020000020000000008000000200000000000000000000000002000000000000200010000000100400000000000000000000200100000000002800000000000000000400000200000000000000020000000000000000004000000000000000000000000002000000000000000000000001000000000000000200000000104000000000000000000000000001000000000000000000044000480000000000000000002000000002000000800000000000000204000000000000000000000020000000000000040000000000000000000000000000000200000000000000000000000000001001002000900000000040000000000800000000000000000000000000200002000000000000020000c000000800000000000200000000000000000008020000400000800000000010000000000001000004200c000008020408000000000000000000000080000000000000020000000000000000100020801200000014000020000000006000000008000000008000000000400000008000400000000000001000000800000000000000004040000200000204000000000000000000000100000000080001000000000000100000000020000000000200090000100000200020000000000000000000000000000000000000000000000800080100000000020011400040000004080400000000000000000040000000040000000000180200000000020000000800000081400000000200000000008002000000000000000000800000220000000000000000000000001200000000000040000000000000100000000000025000000000000000000000001800000000002000000400200000200000000040000400000012000800000000200180000001040110000000100000000202200000000800000000100000000400000000000000000000000010000000000004000090000600000000000100081002001001000004000000000000400000000000a000000400008000000000408000000208800c0100000000000000000000000000000000410000000400000000000041100000000220300080000000220000000000000004500000000000000000400000008000000000800800000000000000000000000000080002000040008000000000010000000000004000000400000000200040000000000000100000c0000042000600000000000000000000200000000000000000000000000000000000001008000080000000108000000000000000000000000000000000000000000000001000010000100200100800000020000000040000102000000000008000800000010000006000000000000400000000040000200600000010000000000080004000001800800400000000000000800000000000120000010000080020000000000000001080000000000000000001000000000000000000000000000008000000000000000000000002080000000000004000000800000000000008100008000020000000000000080040000100048000000004000001000000000020800000000000000080000000080000008000000208000801000040000000004000000400181000000000000000000000000080000001000080040080000000028000040002000000000000020000000004200200010100000004081000000020000000080040280000000008000000000002000000000000000008a000004400002000180000000000000800000000000000080000000000240000000000000000000200000000000000000008000000010000002000000000a00040004000000000010000000000001000000000400000000000000000020000000000000080000000002010000000040000000000000020000000000000000000000000000000000040000000000000000008000400020000100000000000010000004000000000000020000800404010040000000200000000002000002000000040000000800000004002000000102800008000000000001000000000000020002200000000000000400000080000000000000000000000000000020000000800000000000000000000200000200000000000008000000000000000002002000000400000100000000400020000000000004800001000000000000084000000000000002000800000400000000000000000800000000000000001800000008001000000000002808400020000018000000400020008000000003000400000000410008000000000000004000000000040000000000200004010000000000403002000000000000100000000000000400000000004000400400020000000200000000000010040000000000020800000000000060000000080800000000004000000080000400010000400400208004001000000000000200000402000000000200000001008000000000000000000040800000088000400000000000000000200400200000000002000000400000000010000000000800000000040028000000000000000400000000000080000000000000000000400000000080040000010000000000000100000000200000000000000000000001000000000004000010000000000000010008000000000000000000000000000000000000001040000010040000400000000000000000000000000000000050000000004000000200000080000000000000000000010000008010c00000100001000000101000020000000100004000010000000800000000008100000000080120000000000000010100040008000000000000000400020c00000000000000000000020000000000000000000880000000602000000000408000004000000000000000200000000100040008000000000100000808028022000040800000008004000011001020000000000800084000000000010000000200000000000000000001000400000200000002000000000000088040000000001000000000020000010010000000000000000000000a000000000000000000020200000000000000400000004000000000104000010000408020000000000000000000000000000000000e004000000100000400000000008000000000004000020120000008120000000000000000000004000000000082000000000000000000220100000000022400000000044000000000020000000000000000000000000002000000000000000000000400040000000000000000000020000042000000000000000000000000000000000000000400000200000000000000000000000000000020000000000400000000000000000810000004000000000000080001080000000000000000100000000000000400000000020003000000040000000000000000000000000000000000000000800000000000400000000000000000000000000010100000000000000000000000040020000000000000202000000000000000000000000000002000020000000000000000000000800000000001002000000004000000000800020001000000000000000000000400000004800000004080100000000080000000000050000000002000000000004000010080020000800000800000000000000004000000000200800000000000000008000008000400000800000000180000000002000000000200004000100000000020000004000004000080000000000040000800000000000000020000000000000000000001020000000080400200000000c4000000000000810000200021010000000000000000000000000000000000000000801010080000010400000000000040000000400008000080000d0000000020000010001000000000000000400020000000000001000010000600000000000100000000000000000400000800004000000240000000000200001000000000010008000008000000000000000000020040000001000880000020000010000000002000000000400001000008000000000000000000000000000200000080000000000010000000040000000010000000000000000800000000000000008020000000888000004000000000000000000000080000820400000000000100000000000000000000000000000000000000080040000008000000000000840000808000008100000000000000020040000018000000000100000000008000000000000000000808080020008000000000000000000400100000000000000001000000005000000000000010040000000002000100000000000001000000000000000000000000010080200200400000000000000000000040000000000000000000100000000000000000000000000008008000080010000004001800000000000000000000000002000000014480000c00000010000088000002800020000002400001000404100000000001000000000000120000000000004000000200208000000180800000020000300200000080000000003200200010000000040000800000000000000000000000420400000100000000000000000400000000009020000200400000000100000000000000000004000800081000000810008000080000000000000100020000000002000000000000040100000000030000002000000000010000000080000000080000000000004800000000008000000010008002040000200000004000000002008000004000000000000400800000008000100000000000010000200008000880000400000000440002600000000100000000000102000100100401000080800000000000000000000000000800880000000000000000000800004000020000000000000000000000010020010008040040000084000000000000000001000000000100000000020000020000000000400000000200000000000000010000100000000000000040000000040008000400020002100048000800000020800000410000048000000019080000040000800400000000800000002020000000104004010000000080010000000000002000000000000000000000000000800c000000000800000000000000001048090000000000008000000200020000010000000000000000000000000000000000100000000010102100000000040000000000000a000000080100081000000000000000050002000000000140000000000008000000140000000000000001000000000002000000000000000000000000000000000118000000110100000000000010000000000000000000000000000000000000000000000000000020000000400000000000000000000280000000000000000000000000100000000000000000000800000004000800000000040000000100100000000000040010000000000000000100000000000000000080000000000080004000000000000040101000020000000000000000000040002008000020000000002008400000000000000000000000000000200000000000800000000000000000800000000080000000000000000000002000000000000000002040000000080000000000010000000020000000000000000000000000000000000000000400200000000000000400000000000000000000000000000800002040000000000000000004010000000020000000200000000200000802000000000200000001008800000000004400200000000100000005000000000000240000000002080000100200000000001000000040000000000000000002000000000002000000002200200000000000000000004000000800100080001000020000000000000040000000000000000009000480000000000000020080000000000000240010a20000000000040000000000000400000010000000000000000000a000000200800004000200000000000000000000002000080000000080000000020000000000000000000004000000002000000100000008000000080000000000040000008000000001000000020000000000000000000000000000000000001000000000000000200000000000000002000000000020000000000000000000000000000000080000000010000080000000004000200100000000080080000000000000000000000000280000000000000000000004000000000000000000000080000001000000000000000000008800000000000000000000000080800400000000000004000000800040000000000000200000808040c000000103000000040000004400000000005020000000000000010000000001000000000000080000000000000000000000000000000000001000000000000000400000001020000000000000000000000004000000000000000040000000000000900000000000000001000200200000000000000000000000000000000004010000000004000000000000000000000000004000000000020000000000000100000000000000000000000000000000001000000000000000000000000000000000000000000000080000000000000000000000040000001010004008000000081000000000000000000000000080000000004000001000000001000000000000200000000000200000000011000400000000000010800801000000000020200000800000000000000a00000000000000008000000000800000000000000000000100000000000000080000000000004010200000000000000200000001000800000000100000000000000000000000000000000000000000030000001400200000020000000000000204000000000000000000000000900000400000000000000000000000200000000000004000020000000000002000040000002000000400000000000000000000100018080000000000040000080000008000001000000004000000000000001004000000200000000000000000000000000000100140000000000000000400000000000000000000040100000000000000002000000000000000800040020400000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000011000000000000000000040044000000000004000000100000000000000000010000000000000000000001000010000c00000040400000000000000040800000000000000000000000000000000020000040010000000000000000080100000000408000000024020000080000000010000000000004008000000000001000040000002000000000000008020002000001000000008000000000000a0000820010005000000000000000004004040000000100210000000000000004002000000000002000000000100000000c00020000000000000c00000000000040000000000000000000000000000000000480002000201000000000000804000000100100000800000002000040000000000000000000000000400000000000000000010040840200000000000020010000400000000008000000000000000010400000000000000000000000000000000000040000000082000000000200000100080000000000000000010000000000000000800000000800000000040000008030000100000000000000000000000000000000000000000000000000000000800000000000000000000000000c000220000000000a00200000000080000400000000000000000000400000000410000801001014000000000000000000000000000080000000000000000000004000000000000040000000040000002000000000000000000000000100100000800000080000000000000000000002000002000200000001000800000000000114000000000000200000428000000000220500000002000000000000000000002000100000080600000040000000840000000000100000000000080000040060000000400000000002000800100000000000020000080000020100800000000000000000200400200000402000000000000000010000400000410000000200000000004000000000000800040000000000002000000800600000000000000220000080000000002028004000000040180000000200000000004400000000000000000800080000100800000000000000000000080000008000000020400024001000000000000040010000020000220000000010002000000000200000000000100000410040000010000000000500000000001000000000000004000000000400208000400000000000000000000000000000000000040002000000000801000008021000000000000000000000011000000000002000100000000200000000000018000000000000000000000000000000000000040800000000000003000000000000000000040000000008000001002004000080200000000000200000000000000000000002000020200000000000000000200000000000000000000000001000001000100000000002000000c100000000400200000004000000040020000040004004000804000000000000000004000010000000000400000000000012100800010000008000000000001100000000000002000000000000000000010000000800000000000000200000000000000000000000000000000000000000000004000000000000000000000000020400000200006000010000200100000000000810000000000088002000000010000000000008002200000800002001040000000000001000000000000000008000000000040010000000000000000040000000000000000000000000000000000000000000080000002000000000000000000020000020024084000000008404400000000000042000000000000000000024000000000000000000040000000000010000000004000000021800000010800000000000000000000000000c0000000000000000000000000098000000000000000001010000000000000000000000000400000000000000008000000000000000004000000020000000400040000000000040000000000000000000000000400000008100020000000000020008000020001000000000001000000000080000000040000000000020000000000200000040000000000000000084004800408080001000000000000000000000000000011080000040002010000004200000000000000000008800002410000001000000000000048430000000000020000000008004000001000008000420004000000400021800002000100000800004000000000000000000000000400000000000000001000000000000800000000400100000008000000010000000000000000000000000000000000000000000002000000100000220000000040000000001000000000000000400000000000010008000000000000000000800000000000000000000000000000000000a000000000000000000000000000000000000000000020040006080020000400000000080000000000010000000000021000040000000000040000000000000000000000000000400002000002000000000204000000010008000000100000000000000001090001100008000000000040000000000080000000020000000000000000010200000080000820000040000008000000000000080000000000000800000000020000200010001000000002028000000040000800800000004000000008000200000000000000080000201000000080000000000002000000020000088120000000001080000000000000000000400000000021080000000800000000000080020800000000000000000804000000084000082000000000000000100000000000100000000000102000000000000108000000000001000000000000000010100300020001002000000020000000000000000004000000000000100000008240000000000000000000002000400000000000000000200000000000000008000000000000100000000000000000040000100000100000000008400000000008000002000800000900000020000000000000080000000002810000000000200000000000020000000000000000000120000800000800800000000001800000000000004000210000401001000100000000000010000000100000000000000000200400000000000000004011000000000000000000000000014000001000000000000000020000000002000000000008000000000029000100000000000010000000000000400002000090200000800000a00008004004000000000000000000000000000000000000000000000000000010020000000000200000000000000000000080802000000200000060600000000000000000010000000000000040040000010004000000000000800000000000000020000000002002000000008000042000100000001008000000000001800000000002200000000000000000004000000000000000000000000008000000000000000000000200002000008004000000000000000000000000000100000000000000000000000000000000000180000000000020000000400000000000000000080001000080004000000000000000000000000004004000008000000000000018000200000000000020200000000000000000000000000100008000008000000800000000000001000000000000000000040000000400000040000090000000002000000008000000000000000000004000000000000002000000000000000400000400001000200000000000000004000000000100000100010100000080000000000404200000000000000000000000000000000000200000008000000840000000000000000000004000040000002000000004004000004000000000000000000000000000020000000040000000880000000000200000040000200000000000200004000080000000000008000000000000080000000000000000000800001002000004000002000000000208000000000000000000008004200010080102000001000000000000088001000000000000000000000000000020010000000040008210000200000000080000000000000100000000008008000000000000000800000000000000200000004040002024000010004000000000000040004000000000000000008800001000008000200000890000008100002000000000002000000000000010000800000040000000000000000000040000008000400002000000000000000000000800200004004040020000002000000000001000020000000005000000020008a00000000000000000080800400000000020080000000400000200000000800000000000004000000000000000000000000000400200081000200000000000200000400000001008000004042010000000000000000000000000004000000000000000000000000000000080020000000000000200000000000000000000000000000000100040080000020000000000002000000010000000000000000000000004000000040200800020000002000000000000000000000000002080000000000400000000000010001400000200080004010000000000800080400000000000000080204000040000000000010000000000000800040000000000000110000800000020000000000000000000000000000000002000000002000000200000000010000000000000040000200000000000000000000000000000000100400000001000000000000000080020100000010000002000000200000000000080000080000004000400000000000000000000000000001001000000200000800000040000000008000000000000000000000100000200000000000100000000000006000000080010000000000000000004000000010001080100000800200000000000000000000480000000000000000010000000000000400000004000020000002000000040000200002008100000000000000000000000000000202000000040200000000000000006100000000000080000000000000000000000020000000000800088000009000010100000000000002000000000040180000000002200000040c40000080000000000000000000000000000000000400000100000000000604000400000000800000000000000000000020002080000100000100000000000000000000000000000000000000000000000080010000000040000000000200100010000000000000000000000800000000000020000000000002000000000000000000000000000020000000000000040000200800000000000000000040000000000000004200100000000000000000000000000000000300002001000000000000000001000000000000002000000000000000010002000000000800001000000020010000000000080340000000000000000001020000000000000008000001000000040001004000004000000000004000000010000000001000000002040000100800020000008000000000000000000000000000008000000800000000000000000000000000010000000002000000004200080000100000000008000000000000000020000410000000000000000000008000000000000000000000000000200000000080000000000002802000000000400000000000000000000000000000000000000000000000010000000000002000000000000000000000000000004000000000000000000040000000000002000000000000040000000000000000000000000000000000000000020000000000000200001000000000000000040009100000000000000000000000000000000000000000000000080200000200001000080000000010200000000c0000000008000000000000000000000000000500000000000000000100000880000000000002000000000400000200000001000010000000000000080000000000000002000000001000000080000000020010000000000000000000000301000000000080000000000000100000000020000080081000000000000000000000000080000000400000000100000000040004000000004900400000100000000000000000000000000000800000040000000040000001004000800000800000100000008000000408840028000001008020000000a4004000000000000000000000000010004000000000000000008020000000000002000000040040000000000000a000000200080000010000000000000200010000000000000000000002000000000040000000040000208600200000000000200000000000080480000020040004100100000000000000200000000000000000000002000000000080000000000000000000004000004000400000000800500000000040010200000000000000000041100000008001040000010008000000000000040100000000820000000c010000000004010080000000000040800000000080000000000000001011081000001008000000000801020004020000004000000000080000000000002000000000008840002080000000000008000000001000000000000000000100300000000800000001000000000000000000000000000000000001880000000000000200000800000040000802000000220000480080000000000000a00000000100000000014000100200001010040000000000000000000000000000020040000000000000000000018820000a0000002000001004000404000000000800000000010010000000000000000010000000000000000000000000000000000400400000000000080000000080000000000000000000000080000000000000000000000080000000000000000000000000000000080000000001000000000000000000000002000000000000020000002000000000004000000080000000800800000000000004000000000000000000020100000000000100802000000028000000000000000000000400000010000000000000000280000000000000010000000000000200010000000000000000000000000000000040000000200000000080000000042000000000000000002000000000000000400000000000000000000000000000000000000040000000000000000000080c00000000000040004000010000000000000000000000008000000004000000000000000000040200000080000100004000080000000000000000000240010000000000000000000000000000000840800000000000000000000000844000000000040000000000000000040000000000002000000000000000000000200000000000000000004000800000000040000020000080000000020000000040000000000004000000008000000000000000000480102000000000000000004000000000000000020000000000000020000040000000000800000400001000020000000000008000000000000000000000000020000800001000040008000800000000000000000000008008000000001000800000000000000000000200000000100000000000000000000000000100000000040024000000000000000000000000100000000000001000080008010000000002000000000001000400040000000000000000008000800100000000000000000010000000000002008000010000000400000000000400000000080100000080000000001000100000000000000000080000000000000000000000000480000000000000000000000000010000000000000000000020020000000000008000000000000000000000000000000002000000000001001000000001000000800000000000000000000008000000000000000000020202000000000000000000000000000000000000000000000000000000000000000000000000100000001000000000040000000004000000000000000000000000060200000000400000000000100000400001000040000110000000000100000000000080000010000000080000000000000000000000000004000000000000000000000000000000800000000400000000000000200000000000000000000020000000100000000000000000000000000000000000000200000000000010000010000002000000000000000100000800000000010000000000000000000000002000000004000000010001000000000000000020008000000000008000004000000000000000080000000000010800000000000001040000000800000000004000000000200000280000001000800800000000000008000800000000000800008000000000010004000000000008000440000000800000000000000000000002000000000000000000000000000010410000000000000000000400020000008000000000001000000008004000000000000200000010001001000000000000000000000000000000020400000000000000000000000000000040020000000000000000000800000800000100000000040000000040000000202000010004000000000020000000200000000000800000000000080080000000000004100000008020000000000400200010000000000000800000000000802000042000000008000400000011000400000000000002010000400020000000000000000000000000000000000000000000000000000000000000000200000180000000000000000800000000000008000000000000000000400000400000100000000000000000000400010000000000000000000100000000000000080000400000000020000000000000000000040000001000008000000000000400000000000000000000000040000000002020000202211000000000811000000000000000010000000000000080012000008001000000040000000001400020000000800000000000000000000010400000000000000000000000000000000200400008000000000080040001100000020400000000000000000010000000000040002000000000000200000001000000001808000000000000000000000000000400000000200000000000000000000000000040000000000800000080000000000000002000000000000010000000000000100000008400000000000000000000a004000001000000400000000000000000000000000000001010000000000008000000000000000000000000002000000000004000000000010800000000004000000000000000000000000000000000000000010100000080000000000000000100000c0000000000000000000000080000000000000001002000010000000000000000000000000a8000c000800000000000000002100000000210000000000200000000000000200000000000000000008000000000000800002400000000040000204000900010000000002000000000008040000000000000000000030000000010020002400000000010000000000000000020009002000000000002a0000000000000000000400000080000000002000000100000040000000000000000000000000000000008000002000000000008000400000000000000820000000000608001400000000000000000040000000000004021000000000000200000000600080000080000800000000000100001000800040000210100000000000010400004000010080000008000000000000000008000000002800080a80000080002000010000000000000000000000002000000021000000000000004000200000200800020000000000000000000c00000008000040000001800000000000000004100110001000000000000000000042020000000000000000000000001000000000000000000000c800000800000000000000000000000100000000200000000004004000008010000040000010000000000000000000020200000000000000000000080010008004040000020020000200000000000000000000000000000000100400000000000800004000000000000200000000408000020000000000000000000000004000000000000000000000000001000000000010000000000000000000000002000000000000200000000080000020000000000000000000020000008000000203100800000000000800002800008000000000400000000000000003000000000200000000000000000000000000000800000400000000010c000001000080001000000000000000000000000000000000000000000000000000000010000000002000001200040000000000000020000000000000000100100000000000000000000000000800000000000000000001000004000000000000040000000020000002000000000000000000200200006000000000000000000000000000000000000000000000000900000000000000000002400000000000020049000000000000020000400000000010001000000040020200000081200000000000000040100000000000000000000020000000008000020000000000004000000000000000000000040000000000080100000000000000000040000000000000000100000080000009200081000000000000200000000000020000000000848000000000000028010000040000000008000000000000000010000090080400000000000000000020004000400024080000010000010500000000008000002000000000000000000400000000000008000200000000000400400200010000000000000000408000000100000000000000000020000000000000000100004004000080000000000000000000000000000800000020000080000000000004000000000000800004000000000000800000000000000000000000000000000000000000000000000000400000000000000000000000000080000000902000000400000000000000000000000000802000000000008000000100100024040000000080000000000000000000000000008002000008000040000000800000000000000000000000001000200000001c840000000000000000001000000000010000000000000101400000000000000010002000800000000000000000000041000200000800002000000002000002200100400040000040080000110000000000000040000000008002000000040820000004000040000000000000000000001000000000400040000010000000000000001000000000010000000000000000000000800000000000200000000000001000000000000110000000021002080000400000001000000000000000000300000000000000000008000000000080000000000010000000100000000000000000000000400000020002000020000000000000000000000000001000800100004000000002000000002000408000000000000000000000800000001010000000000000800000000000010000000000000000000000000001000000008000800200000000000000000000000000000080000010000000010000400000000020002000000000000000000009000000000402000000100000000010000000000000000000800000400000000000000002000000000000000006400000000000000040000000000000000002800040000400000000000004000000000000200000000000000000001000000201000200000000000050040080000002000000200000000000000000000000000000000000000000b00000200000800000020000004000000580020000000200000000089000000402002000001000008000000000000000000000000000000000000402000000000000000000000000100000000000000000000000000000200000160000200812000000000100000004000000020000000000000000000000002000000000100000000000000000000004000006004200440000800000200200080020001000000000c00000000800000000001000000000000000000050000800800000010000000200000000000002000010000000000000000000000000000000000000040000000010000000000060000000800000000000000010020000000000080020000088040021400000000080000002000000000000000000000000000004004000000000000010800000000003000000000000200000000800002000000040000008000020000011000000000100000000000000001000000000004004000004000080000000000000000000000200000010000020000000002000005000000088408100000041000100000004000011000000000000000000400000000040002000000000000000004800800000000000080002000000080000000000004000000000080000000000001000400000800000080000100001000000000010100002000000000000000400000000000000000000044000000001000000000000000020004400004000000000000400000010200082004001000000000000040100000000001000004000000000010100000000000400400000000002082002000a00000000003000000000008000000000000000005000000000100000000000000000000010000000000000000000000200000010000000000002000000000200000000040010200002004010000000000000001100000000000000000000000002040000000000000000000000000000000000240000000000100000008000000001000000005000000000000020000000040080000001000000000000000000000000000000000400000000000040000000080000000000000000000000108000004080000080000000018000000200000000000100000000000010000000040004002000000000000004000040002000000000000000000000000000004001800800000000024100000000080a1000010808000000080040000002000100000008000100000080006000000000000000000000000000000100004000000000000000000281000000080000004000000000020800200000000000000001000000000000004020000000040100000000001000000200088000010004000001000800000000000018000000010000004000000000000080040000000000000100000000400200000041000000000000000000000080000208000000c00000000000000000000000004000000000000000000008000000200000000000000000000000000000000000000200

def H1 : Prop := ∀ i<524288, leftMask.testBit i =
  R87SeedPartition.branch 97860926 false 755499007 3 lowWeights highWeights (754974720+i)
def H2 : Prop := ∀ i<524288, rightMask.testBit i =
  R87SeedPartition.branch 97860926 true 755499007 3 lowWeights highWeights (754974720+i)

section Proof
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro lower upper i inside
  change (leftMask ||| rightMask).testBit i =
    R87RankSplit.branch 755499007 3 lowWeights highWeights (754974720+i)
  rw [R87SeedPartition.split 97860926 _ _ _ _ _ (by omega),
    Nat.testBit_lor, lower i inside, upper i inside]
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
